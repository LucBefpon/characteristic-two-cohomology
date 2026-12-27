#!/usr/bin/env python3
"""Add the manuscript comparison and supporting proofs with no prior objects for any of them."""
from datetime import UTC, datetime
from pathlib import Path
import gzip
import json
import hashlib
import shlex
import shutil
import subprocess
import time
from common import arguments,hashes,require,serialized,setup,sha
from layout import FLAGS,cmd,path_for,validate

def main():
    args=arguments(__doc__)
    out,env,info=setup(args)
    with serialized():
        ev,order,imps,main,_=validate(out,env,info,complete=False)
        require(not (ev/'client.tsv').exists(),'previous client run found')
        require(shutil.disk_usage(out).free>2*1024**3,'less than 2 GiB free')
        drivers=[Path('scripts')/p for p in ['common.py','client.py','layout.py']]
        (ev/'client-scripts.sha256').write_text(hashes(drivers))
        metadata={**info,'initial_client_objects':0,'modules':len(order),'flags':[*FLAGS,'-Rclient'],
                  'client_sha256':sha('CLIENT.sha256'),'started_utc':datetime.now(UTC).isoformat()}
        (ev/'client-environment.json').write_text(json.dumps(metadata,indent=2,sort_keys=True)+'\n')
        shutil.copyfile('CLIENT.sha256',ev/'client.sha256')
        (ev/'all-modules.txt').write_text((ev/'modules.txt').read_text()+''.join(m+'\n' for m,p in order))
        (ev/'main-modules.txt').write_text(''.join(m+'\n' for m in main))
        print(f'Building {len(order)} further modules, one compiler. Combined closure {len(imps)}.',flush=True)
        start=time.monotonic()
        with (ev/'client.tsv').open('x',buffering=1) as table,gzip.open(out/'clients.log.gz','xb') as raw:
            print('ordinal\tmodule\tseconds\texit\tobject_sha256\toutput_sha256\tcommand',file=table)
            for i,(m,p) in enumerate(order,1):
                obj=out/'lib'/path_for(m)
                obj.parent.mkdir(exist_ok=True,parents=True)
                require(not obj.exists(),'existing client object '+m)
                call=cmd(m,p,out)
                t=time.monotonic()
                proc=subprocess.run(call,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                elapsed=time.monotonic()-t
                line=shlex.join(call)
                if proc.stdout:
                    raw.write(('\n$ '+line+'\n').encode()+proc.stdout)
                digest=sha(obj) if obj.exists() else '-'
                print(i,m,f'{elapsed:.3f}',proc.returncode,digest,hashlib.sha256(proc.stdout).hexdigest(),
                      line,sep='\t',file=table)
                if proc.returncode or digest=='-':
                    print(proc.stdout.decode(errors='replace')[-3200:],flush=True)
                    raise SystemExit('FAIL clean client '+m)
                print(f'{i}/{len(order)} {m} {elapsed:.1f} s',flush=True)
        msg=f'PASS clean client build {len(order)}/{len(order)}, all exits zero. Elapsed {time.monotonic()-start:.1f} s.\n'
        require(hashes(drivers)==(ev/'client-scripts.sha256').read_text(),'client build drivers changed')
        require(setup(args)==(out,env,info),'environment changed during build')
        (ev/'client.log').write_text(msg)
        validate(out,env,info)
        print(msg,end='',flush=True)

if __name__=='__main__':
    main()
