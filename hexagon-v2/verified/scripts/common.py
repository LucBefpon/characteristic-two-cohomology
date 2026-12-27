"""Shared checks for the serialized Lean 4.36 verification. Python 3.11+, POSIX."""
import argparse
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
ROOTS = set('CharTwo Frontier Extension ExtensionA204 Extension2C Cohomology AstraSprint Rev59 LeviCheck PhaseTwo Expanded'.split())

def require(ok, msg):
    if not ok:
        raise SystemExit(f'FAIL {msg}')

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def hashes(paths):
    return ''.join(f'{sha(p)}  {p.as_posix()}\n' for p in sorted(paths))

def project_files():
    return [*Path('src').rglob('*.lean'), *map(Path,[
        'lean-toolchain','lake-manifest.json','lakefile.toml','provenance/layers.tsv',
        'provenance/public-v1.0.1.sha256','provenance/manuscript.sha256','audit/direct-imports.txt'])]

def check_seal():
    files=project_files()
    require(all(p.is_file() and not p.is_symlink() for p in files),'source missing or symlink')
    require(not any(p.is_symlink() or (p.is_file() and p.suffix!='.lean')
                    for p in Path('src').rglob('*')), 'unexpected source tree entry')
    require(hashes(files)==Path('PROJECT.sha256').read_text(),'project files or configuration changed')
    require(Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.36.0','toolchain pin')
    for line in Path('provenance/public-v1.0.1.sha256').read_text().splitlines():
        dg,n=line.split('  ',1)
        require(sha(Path('src')/n)==dg,f'baseline source {n}')
    seen=set()
    for line in Path('provenance/layers.tsv').read_text().splitlines()[1:]:
        dg,layer,n=line.split('\t')
        require(n not in seen and sha(n)==dg,'source layer '+n)
        seen.add(n)
    require(seen | {'src/Expanded.lean'} == {p.as_posix() for p in Path('src').rglob('*.lean')},
            'incomplete source inventory')

def strip_comments(source):
    # Nested Lean block comments, line comments and quoted strings. The kernel
    # and per-constant axiom audit are the authoritative tests.
    out=[]
    start=depth=0
    string=False
    for hit in re.finditer(r'/ -|- /|--|\n|\\.|"'.replace(' ',''), source):
        if hit.start()<start:
            continue
        k=hit.group()
        if depth:
            if k=='/-':
                depth+=1
            elif k=='-/':
                depth-=1
            if not depth:
                out.append(' ')
                start=hit.end()
        elif string:
            if k=='"':
                string=False
                start=hit.end()
        elif k in ('/-','--','"'):
            out.append(source[start:hit.start()])
            if k=='--':
                end=source.find('\n',hit.end())
                start=len(source) if end<0 else end
            elif k=='/-':
                depth=1
            else:
                string=True
    require(not depth and not string,'unclosed block or string in source scan')
    return ''.join(out)+source[start:]

def graph():
    files={'.'.join(p.relative_to('src').with_suffix('').parts): p for p in sorted(Path('src').rglob('*.lean'))}
    require({m.split('.')[0] for m in files}==ROOTS,'unexpected project namespaces')
    modules={}
    external=set()
    forbidden=re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|run_tac|'
                         r'run_cmd|trustLevel|skipKernelTC|opaque|partial|elab)\b|#eval|#exit')
    for m,p in files.items():
        code=strip_comments(p.read_text())
        require(not forbidden.search(code),f'hygiene check {p} {forbidden.search(code)}')
        imports=re.findall(r'^import ([\w.]+)[ \t]*$',code,re.M)
        require(len(imports)==len(re.findall(r'^\s*(?:(?:public|meta|private)\s+)?import\b',code,re.M)),f'import syntax {m}')
        external.update(d for d in imports if d not in files)
        modules[m]=[d for d in imports if d in files]
    require(sorted(external)==Path('audit/direct-imports.txt').read_text().splitlines()
            and all(d.startswith('Mathlib.') for d in external), 'external import list')
    order=[]
    done=set()
    active=set()
    def visit(m):
        require(m not in active, 'cycle at '+m)
        if m in done:
            return
        active.add(m)
        for d in modules[m]:
            visit(d)
        active.remove(m)
        done.add(m)
        order.append(m)
    visit('Expanded')
    require(done==files.keys(),f'not reached by Expanded {files.keys()-done}')
    return [(m,files[m]) for m in order]

def arguments(description):
    parser=argparse.ArgumentParser(description=description)
    parser.add_argument('--toolchain',type=Path,help='directory containing bin/lean and bin/leanchecker')
    parser.add_argument('--deps',help='colon-separated external dependency roots only (default: pinned Lake packages)')
    parser.add_argument('--out',type=Path,default=Path('.verification/run'),help='run directory, must be new for a rebuild')
    return parser.parse_args()

def setup(args):
    os.chdir(ROOT)
    manifest=json.loads(Path('lake-manifest.json').read_text())
    require([p['rev'] for p in manifest['packages'] if p['name']=='mathlib']==[MATHLIB],'Mathlib pin')
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','ELAN_'))}
    env.update(LEAN_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    tool=(args.toolchain or Path(subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip())).resolve()
    env['PATH']=str(tool/'bin')+os.pathsep+env['PATH']
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    require('version 4.36.0,' in version and TOOLCHAIN in version,version)
    for item in ['lean','leanchecker']:
        require(shutil.which(item,path=env['PATH'])==str(tool/'bin'/item),'bad tool '+item)
    if args.deps:
        deps=[Path(p).resolve() for p in args.deps.split(os.pathsep) if p]
        mode='external dependency cache'
    else:
        deps=[]
        for pkg in manifest['packages']:
            d=Path(manifest['packagesDir'])/pkg['name']
            rev=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
            require(rev==pkg['rev'],f"wrong revision for {pkg['name']}")
            lib=d/'.lake/build/lib/lean'
            if lib.is_dir():
                deps.append(lib.resolve())
        mode='Lake dependency directories at manifest revisions'
    require(deps and all(d.is_dir() for d in deps),'missing dependency directory')
    for d in deps+[tool/'lib/lean']:
        require(all(not (d/r).exists() and not (d/(r+'.olean')).exists() for r in ROOTS),
                'project modules forbidden on external search path')
    for name in Path('audit/direct-imports.txt').read_text().splitlines():
        f=Path(*name.split('.')).with_suffix('.olean')
        require(sum((d/f).exists() for d in deps)==1,'missing or shadowed '+name)
    out=args.out.resolve()
    require(not out.is_relative_to(ROOT/'src') and not any(out.is_relative_to(d) for d in deps+[tool]),
            'unsafe build location')
    env['LEAN_PATH']=os.pathsep.join(str(d) for d in [out/'lib',*deps])
    info={'lean':version,'python':sys.version.split()[0],'dependencies':mode,
          'mathlib_pin':MATHLIB,'project_sha256':sha('PROJECT.sha256'),
          'tools':{f:sha(tool/'bin'/f) for f in ('lean','leanchecker')},
          'LEAN_NUM_THREADS':1,'search_order':['new output directory','external dependencies','toolchain']}
    return out,env,info

@contextmanager
def serialized():
    d=ROOT/'.verification'
    d.mkdir(exist_ok=True)
    with (d/'compiler.lock').open('a') as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield
