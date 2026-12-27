#!/usr/bin/env python3
"""Compile the complete project in an empty output tree without any existing project cache."""
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import time
from common import (ROOT, arguments, check_seal, graph, hashes, require, serialized, setup, sha)

def main():
    args=arguments(__doc__)
    out,env,info=setup(args)
    with serialized():
        check_seal()
        order=graph()
        require(not out.exists(), 'choose a new --out directory (previous runs are never removed)')
        out.mkdir(parents=True)
        lib=out/'lib'
        lib.mkdir()
        require(not list(lib.iterdir()), 'nonempty object directory')
        evidence=out/'evidence'
        evidence.mkdir()
        guard=[Path('scripts/common.py'),Path('scripts/rebuild.py')]
        scripts=hashes(guard)
        (evidence/'build-scripts.sha256').write_text(scripts)
        info.update(started_utc=datetime.datetime.now(datetime.UTC).isoformat(),
                    initial_objects=0, modules=len(order),
                    flags=['-j1','-DwarningAsError=true','-Rsrc'])
        (evidence/'environment.json').write_text(json.dumps(info,indent=2,sort_keys=True)+'\n')
        (evidence/'modules.txt').write_text(''.join(m+'\n' for m,p in order))
        (evidence/'hygiene.log').write_text(f'PASS {len(order)} source files. Project seal, import closure, external path isolation and forbidden-token scan checked.\n')
        (out/'local-search-path.txt').write_text(env['LEAN_PATH']+'\n')
        print(f"{info['lean']}\nClean build of {len(order)} modules, one process and one Lean thread, {info['dependencies']}.",flush=True)
        start=time.monotonic()
        with (evidence/'build.tsv').open('w',buffering=1) as log, gzip.open(out/'compiler.log.gz','wb',compresslevel=5) as raw:
            print('ordinal\tmodule\tseconds\texit\tobject_sha256\toutput_sha256\tcommand',file=log)
            for i,(m,p) in enumerate(order,1):
                if i%25==1:
                    require(shutil.disk_usage(out).free>2*1024**3,'less than 2 GiB free')
                rel=p.relative_to('src').with_suffix('.olean')
                obj=lib/rel
                obj.parent.mkdir(exist_ok=True,parents=True)
                require(not obj.exists(),f'object present before clean compilation {m}')
                cmd=['lean',*info['flags'],'-o',os.path.relpath(obj,ROOT),str(p)]
                t=time.monotonic()
                run=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                elapsed=time.monotonic()-t
                if run.stdout:
                    raw.write(f'\n$ {shlex.join(cmd)}\n'.encode()+run.stdout)
                d=sha(obj) if obj.exists() else '-'
                print(i,m,f'{elapsed:.3f}',run.returncode,d,hashlib.sha256(run.stdout).hexdigest(),
                      shlex.join(cmd),sep='\t',file=log)
                if run.returncode or d=='-':
                    (out/'error.log').write_bytes(run.stdout)
                    print(run.stdout[-2400:].decode(errors='replace'),flush=True)
                    raise SystemExit(f'FAIL {m} at {i}/{len(order)}')
                if i==1 or i%25==0 or i==len(order):
                    print(f'[{time.monotonic()-start:.1f}s] {i}/{len(order)} {m}',flush=True)
        require(len(list(lib.rglob('*.olean')))==len(order),'wrong number of objects')
        check_seal()
        require(hashes(guard)==scripts,'build scripts changed during compilation')
        result=f'PASS clean build {len(order)}/{len(order)}, all exits zero. Source seal rechecked. Elapsed {time.monotonic()-start:.1f} s.\n'
        (evidence/'build.log').write_text(result)
        print(result,flush=True)

if __name__=='__main__':
    main()
