"""Validate source membership, dependency closures and the exact objects used for replay."""
import csv
import json
import os
from pathlib import Path
import re
import shlex
import shutil
from common import (ROOT, ROOTS, check_seal, graph, hashes, require, sha, strip_comments)

EXTRA_ROOTS={'Manuscript','Verification'}
FLAGS=['-j1','-DwarningAsError=true']
NO_PROOF_SHORTCUTS=re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|'
                              r'extern|run_tac|run_cmd|trustLevel|skipKernelTC|opaque|(?<!\.)partial|elab|'
                              r'macro|macro_rules|initialize|syntax|import_all)\b|#eval|#exit')

def imports(src):
    code=strip_comments(src.read_text())
    found=re.findall(r'^import ([\w.]+)[ \t]*$',code,re.M)
    require(len(found)==len(re.findall(r'^\s*(?:(?:public|meta|private)\s+)?import\b',code,re.M)),
            f'unsupported import syntax in {src}')
    return found

def sources(directory):
    return {'.'.join(f.relative_to(directory).with_suffix('').parts):f
            for f in sorted(Path(directory).rglob('*.lean'))}

def check_clients():
    base=Path('client')
    require(base.is_dir() and not base.is_symlink(),'client sources missing')
    files=sorted(p for p in base.rglob('*') if p.is_file())
    require(not any(p.is_symlink() for p in base.rglob('*')) and
            all(p.suffix=='.lean' for p in files),'unexpected client entry')
    require(hashes(files)==Path('CLIENT.sha256').read_text(),'client source seal')
    require((base/'Verification.lean').exists() and (base/'Manuscript.lean').exists(),'client roots')

def script_inputs():
    return [*Path('audit').glob('*'),*Path('scripts').glob('*.py'),Path('verify.sh'),
            Path('CLIENT.sha256'),Path('PROJECT.sha256'),Path('review/clauses.tsv'),Path('review/numbered.tsv'),
            Path('review/additional.tsv'),
            *Path('provenance').glob('*')]

def check_controls():
    inputs=script_inputs()
    require(all(p.is_file() and not p.is_symlink() for p in inputs),'audit control file')
    require(hashes(inputs)==Path('CHECKS.sha256').read_text(),'verification scripts or audit input changed')

def client_plan(base):
    clients=sources('client')
    files=dict(base)
    require(not set(files).intersection(clients),'client and project modules overlap')
    files.update(clients)
    external=set((ROOT/'provenance/library-order.txt').read_text().splitlines())
    for m,src in clients.items():
        require(m in EXTRA_ROOTS or re.fullmatch(r'PhaseTwo\.Manuscript[\w]+',m),'invalid client module '+m)
        bad=NO_PROOF_SHORTCUTS.search(strip_comments(src.read_text()))
        require(not bad,f'hygiene check {src} {bad}')
    imps={m:imports(p) for m,p in files.items()}
    missing={i for xs in imps.values() for i in xs if i not in files and i not in external}
    require(not missing,'unexpected client dependencies '+str(missing))
    def visit(root):
        order=[]
        done=set()
        active=set()
        def go(m):
            if m not in files or m in done:
                return
            require(m not in active,'cycle at '+m)
            active.add(m)
            for dep in imps[m]:
                go(dep)
            active.remove(m)
            done.add(m)
            order.append(m)
        go(root)
        return order
    all_order=visit('Verification')
    main=visit('Manuscript')
    require(files.keys()==set(all_order),'incomplete Verification '+str(files.keys()-set(all_order)))
    require('Expanded' not in main and all('PhaseTwo.Manuscript'+s in main for s in ('AB','C','D','Levi')),
            'the main statements must be separately importable')
    return [(m,files[m]) for m in all_order if m in clients],imps,main

def path_for(m):
    return Path(*m.split('.')).with_suffix('.olean')

def cmd(m,p,out):
    base=p.parts[0]
    return ['lean',*FLAGS,'-R'+base,'-o',os.path.relpath(out/'lib'/path_for(m),ROOT),p.as_posix()]

def record(out,env,info):
    ev=out/'evidence'
    require((out/'local-search-path.txt').read_text()==env['LEAN_PATH']+'\n','changed search path')
    saved=json.loads((ev/'environment.json').read_text())
    require(all(saved[k]==v for k,v in info.items()),'build and replay environment mismatch')
    require(saved['initial_objects']==0,'build did not start empty')
    require((ev/'build-scripts.sha256').read_text()==hashes([Path('scripts/common.py'),Path('scripts/rebuild.py')]),
            'build drivers changed')
    require((ev/'build.log').read_text().startswith('PASS clean build '),'missing successful build')
    return ev

def check_build(out,stem,entries):
    log=out/'evidence'/(stem+'.tsv')
    with log.open(newline='') as f:
        table=list(csv.DictReader(f,delimiter='\t'))
    require(len(table)==len(entries),f'incomplete table {stem}')
    for i,((m,p),row) in enumerate(zip(entries,table),1):
        f=out/'lib'/path_for(m)
        require(row['module']==m and row['ordinal']==str(i) and row['exit']=='0'
                and f.is_file() and not f.is_symlink() and sha(f)==row['object_sha256'],
                f'{stem} status/order/object mismatch at {m}')
        require(shlex.split(row['command'])==cmd(m,p,out),f'{stem} command mismatch at {m}')

def check_paths(out,env,expected):
    paths=[Path(s) for s in env['LEAN_PATH'].split(os.pathsep)]
    require(paths.pop(0)==out/'lib','object directory must come first')
    tc=Path(shutil.which('lean',path=env['PATH'])).parent.parent/'lib/lean'
    paths.append(tc)
    for d in paths:
        for r in ROOTS|EXTRA_ROOTS:
            require(not (d/r).exists() and not (d/(r+'.olean')).exists(),f'foreign project root {r}')
    require(all(not p.is_symlink() for p in (out/'lib').rglob('*')),'symlink in compiled outputs')
    require({p.relative_to(out/'lib') for p in (out/'lib').rglob('*') if p.is_file()}==
            {path_for(m) for m in expected},'unexpected files in the object directory')
    return paths

def fingerprint(mods,search):
    # Trace imported modules including Lean, Init and Std, not just Mathlib.
    result={}
    for m in sorted(mods):
        require(m and '/' not in m and '..' not in m and not m.startswith('.'),'bad module path')
        rel=path_for(m)
        roots=[p for p in search if (p/rel).is_file()]
        require(len(roots)==1,'unresolved or shadowed import '+m)
        root=roots[0]
        label='toolchain' if root==search[-1] else 'external'
        for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
            f=root/rel.with_suffix(suffix)
            if f.is_file():
                result[label+'/'+f.relative_to(root).as_posix()]=sha(f)
    return ''.join(f'{dg}  {n}\n' for n,dg in sorted(result.items()))

def validate(out,env,info,*,complete=True):
    check_seal()
    check_clients()
    base=graph()
    order,imps,main=client_plan(base)
    ev=record(out,env,info)
    check_build(out,'build',base)
    require((ev/'modules.txt').read_text().splitlines()==[m for m,p in base],'module inventory mismatch')
    if complete:
        check_build(out,'client',order)
        drivers=[Path('scripts')/p for p in ['common.py','client.py','layout.py']]
        require(hashes(drivers)==(ev/'client-scripts.sha256').read_text(),'client build drivers changed')
        metadata=json.loads((ev/'client-environment.json').read_text())
        expected={**info,'initial_client_objects':0,'modules':len(order),'flags':[*FLAGS,'-Rclient'],
                  'client_sha256':sha('CLIENT.sha256')}
        require(all(metadata[k]==v for k,v in expected.items()),'client environment changed')
        require((ev/'client.log').read_text().startswith('PASS clean client build '),'missing client build')
        require((ev/'client.sha256').read_text()==Path('CLIENT.sha256').read_text(),'wrong client seal')
        require((ev/'all-modules.txt').read_text().splitlines()==[m for m,p in base+order], 'all modules')
        require((ev/'main-modules.txt').read_text().splitlines()==main,'main statement closure')
    search=check_paths(out,env,imps if complete else dict(base))
    return ev,order,imps,main,search
