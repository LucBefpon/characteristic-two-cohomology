#!/usr/bin/env python3
"""Rebuild the exact external source closure and compare all five output kinds.

The new library directory can also serve as --deps for the project verification.
The source locations and Git checkouts are read-only inputs. This program never
uses the project's objects, a Lake build or a prebuilt Mathlib cache.
"""
import argparse
import contextlib
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import time
from common import ROOT, TOOLCHAIN, check_seal, require, serialized, sha
from record import timestamp, tree_hashes

FLAGS=['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3',
       '-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false']
KINDS=['.olean','.olean.server','.olean.private','.ir','.ir.sig']

def manifest(path):
    rows={}
    for line in path.read_text().splitlines():
        dg,name=line.split('  ',1)
        require(name not in rows and len(dg)==64,'bad digest entry '+name)
        rows[name]=dg
    return rows

def units():
    names=Path('provenance/library-order.txt').read_text().splitlines()
    paths={}
    for f,dg in manifest(Path('provenance/external-sources.sha256')).items():
        pkg,src=f.split('/',1)
        require(src.endswith('.lean') and not Path(src).is_absolute() and '..' not in Path(src).parts,src)
        mod=src[:-5].replace('/','.')
        require(mod not in paths,'duplicate module '+mod)
        paths[mod]=(pkg,src,dg)
    require(len(names)==len(paths)==3886 and set(names)==paths.keys(),'bad library order')
    return [(m,*paths[m]) for m in names]

def command(pkg,src):
    return ['lean','-j2',*(FLAGS if pkg=='mathlib' else []),'-o','LIB/'+src[:-5]+'.olean',src]

def verify_sources(plan,dirs):
    lock=json.loads(Path('lake-manifest.json').read_text())
    for p in lock['packages']:
        d=dirs[p['name']]
        rev=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
        require(rev==p['rev'],'wrong revision '+p['name'])
    for _,pkg,src,dg in plan:
        f=dirs[pkg]/src
        require(f.is_file() and not f.is_symlink() and sha(f)==dg,'wrong source '+pkg+'/'+src)

@contextlib.contextmanager
def slot(lock):
    if lock is None:
        yield
    else:
        with lock.open('a') as f:
            fcntl.flock(f,fcntl.LOCK_EX)
            yield

def rebuild(args):
    os.chdir(ROOT)
    check_seal()
    plan=units()
    src=args.mathlib.resolve()
    packages=(args.packages or src/'.lake/packages').resolve()
    dirs={p['name']:packages/p['name'] for p in json.loads(Path('lake-manifest.json').read_text())['packages']}
    dirs['mathlib']=src
    verify_sources(plan,dirs)
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','ELAN_'))}
    tool=(args.toolchain or Path(subprocess.check_output(['lean','--print-prefix'],text=True,env=env).strip())).resolve()
    out=args.out.resolve()
    require(not out.exists() and all(not out.is_relative_to(p) for p in [src,packages,tool,ROOT/'src',ROOT/'client']),
            'need a new output location away from the source and toolchain')
    lib=out/'lib'
    ev=out/'evidence'
    env.update(LEAN_PATH=os.pathsep.join(map(str,[lib,tool/'lib/lean'])),LEAN_NUM_THREADS='2',
               PATH=str(tool/'bin')+os.pathsep+env['PATH'],PYTHONDONTWRITEBYTECODE='1')
    with slot(args.lock):
        version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    require(TOOLCHAIN in version and 'version 4.36.0,' in version,'wrong compiler')
    expected=manifest(Path('provenance/external-binaries.sha256'))
    require(len(expected)==len(plan)*len(KINDS),'incomplete reference binaries')
    out.mkdir(parents=True)
    require(shutil.disk_usage(out).free>7*1024**3,'less than 7 GiB free at startup')
    lib.mkdir()
    ev.mkdir()
    info=dict(lean=version,compiler=sha(tool/'bin/lean'),driver=sha(Path('scripts/library.py')),
              started=timestamp(),modules=len(plan),initial_objects=0,LEAN_NUM_THREADS=2,
              search_order=['empty output directory','toolchain'])
    actual={}
    start=time.monotonic()
    with (ev/'build.tsv').open('x',buffering=1) as table, gzip.open(ev/'outputs.log.gz','xb') as log:
        print('ordinal\tmodule\tpackage\tseconds\texit\toutput_sha256\tcommand',file=table)
        for n,(m,pkg,f,dg) in enumerate(plan,1):
            cmd=command(pkg,f)
            obj=lib/(f[:-5]+'.olean')
            obj.parent.mkdir(exist_ok=True,parents=True)
            require(not obj.exists() and sha(dirs[pkg]/f)==dg,'material changed '+m)
            if n%100==1:
                require(shutil.disk_usage(out).free>5*1024**3,'less than 5 GiB free')
            with slot(args.lock):
                t=time.monotonic()
                res=subprocess.run([*cmd[:-2],str(obj),f],env=env,cwd=dirs[pkg],
                                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                elapsed=time.monotonic()-t
            print(n,m,pkg,f'{elapsed:.3f}',res.returncode,hashlib.sha256(res.stdout).hexdigest(),
                  shlex.join(cmd),sep='\t',file=table)
            if res.stdout:
                log.write((f'\n$ {pkg} '+shlex.join(cmd)+'\n').encode()+res.stdout)
            require(res.returncode==0,f'{m} failed {res.stdout[-2500:]!r}')
            for suffix in KINDS:
                rel=f[:-5]+suffix
                actual[rel]=sha(lib/rel)
            if n<=3 or n%25==0 or n==len(plan):
                print(f'{n}/{len(plan)} {m}. Binary differences',
                      sum(d!=expected[k] for k,d in actual.items()),flush=True)
    require(set(expected)==set(actual)=={p.relative_to(lib).as_posix() for p in lib.rglob('*') if p.is_file()},
            'unexpected library outputs')
    require(all(sha(lib/f)==v for f,v in actual.items()),'outputs changed')
    verify_sources(plan,dirs)
    check_seal()
    require(sha(tool/'bin/lean')==info['compiler'] and sha(Path('scripts/library.py'))==info['driver'],
            'compiler or driver changed')
    (ev/'binaries.sha256').write_text(''.join(f'{d}  {p}\n' for p,d in sorted(actual.items())))
    info.update(finished=timestamp(),elapsed=round(time.monotonic()-start,3),files=len(actual),
                different=sum(d!=expected[k] for k,d in actual.items()))
    (ev/'environment.json').write_text(json.dumps(info,indent=2,sort_keys=True)+'\n')
    (ev/'FILES.sha256').write_text(tree_hashes(ev))
    print('PASS complete external rebuild',info,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',type=Path,required=True,help='pinned Mathlib source checkout')
    parser.add_argument('--packages',type=Path,help='other pinned checkouts (default: MATHLIB/.lake/packages)')
    parser.add_argument('--toolchain',type=Path)
    parser.add_argument('--out',type=Path,required=True,help='new output directory, relative to the package')
    parser.add_argument('--lock',type=Path,help='optional shared compiler lock')
    with serialized():
        rebuild(parser.parse_args())
