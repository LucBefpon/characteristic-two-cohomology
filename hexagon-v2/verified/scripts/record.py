"""Run one verifier at a time, retain commands, hashes and failures, publish only completed evidence locally."""
from datetime import datetime,UTC
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
import time
from common import ROOT,sha,require
from inspection import zipped

def timestamp():
    return datetime.now(UTC).isoformat()

def tree_hashes(tree):
    require(not any(p.is_symlink() for p in tree.rglob('*')),'symbolic link in evidence')
    return ''.join(f'{sha(p)}  {p.relative_to(tree).as_posix()}\n' for p in sorted(tree.rglob('*'))
                   if p.is_file() and p!=tree/'FILES.sha256')

def check_directory(tree):
    require((tree/'FILES.sha256').read_text()==tree_hashes(tree),'evidence changed '+tree.name)

def tools_digest(search,tools):
    prefix=search[-1].parent.parent
    libs=search[-1]
    files=[prefix/'bin'/t for t in tools]
    files.extend(f for f in libs.glob('lib*shared*') if f.is_file() and f.suffix in ('.so','.dylib'))
    require(all(f.is_file() for f in files),'a required verification binary is missing')
    return ''.join(f'{sha(f)}  {f.relative_to(prefix).as_posix()}\n' for f in sorted(files))

class Run:
    def __init__(self,out,env,label):
        self.out=out
        self.env=env
        self.dest=out/'evidence'/label
        require(not self.dest.exists(),label+' evidence already exists')
        self.work=Path(tempfile.mkdtemp(prefix=label+'-',dir=out))
        self.ev=self.work/'evidence'
        self.ev.mkdir()
        self.start=time.monotonic()
        self.rows=[]
        self.say('Started '+label+' '+timestamp())
        print('Working directory',self.work,flush=True)

    def say(self,text):
        message=f'[{time.monotonic()-self.start:.1f}s] {text}'
        print(message,flush=True)
        with (self.ev/'summary.log').open('a') as log:
            print(message,file=log)

    def relative(self,path):
        return os.path.relpath(path,ROOT)

    def call(self,label,cmd,*,output=None,stdin=None,compression=False,save=True):
        output=output or self.work/(label+'.log')
        errors=self.work/(label+'.err')
        self.say('Running '+label)
        start=timestamp()
        t=time.monotonic()
        with output.open('xb') as log, errors.open('xb') as err:
            fp=stdin.open('rb') if stdin else None
            try:
                proc=subprocess.run(cmd,env=self.env,stdout=log,stderr=err,stdin=fp)
            finally:
                if fp: fp.close()
        elapsed=time.monotonic()-t
        self.rows.append({'step':label,'command':shlex.join(cmd),'stdin':self.relative(stdin) if stdin else None,
                          'started_utc':start,'elapsed_seconds':round(elapsed,3),'exit':proc.returncode,
                          'stdout_bytes':output.stat().st_size,'stdout_sha256':sha(output),
                          'stderr_bytes':errors.stat().st_size,'stderr_sha256':sha(errors)})
        (self.ev/'commands.json').write_text(json.dumps(self.rows,indent=2,sort_keys=True)+'\n')
        self.say(f'{label} exit {proc.returncode}, {elapsed:.1f} s.')
        if proc.returncode:
            for f in [output,errors]:
                with f.open('rb') as s:
                    s.seek(max(0,f.stat().st_size-3000))
                    print(s.read().decode(errors='replace'),flush=True)
            raise SystemExit('FAIL '+label+' (see '+str(self.work)+')')
        if errors.stat().st_size:
            shutil.copyfile(errors,self.ev/errors.name)
        if save:
            if compression:
                zipped(output,self.ev/(label+'.log.gz'))
            else:
                shutil.copyfile(output,self.ev/(label+'.log'))
        return output

    def finish(self):
        self.say('PASS all stages. Finished '+timestamp())
        (self.ev/'FILES.sha256').write_text(tree_hashes(self.ev))
        check_directory(self.ev)
        require(not self.dest.exists(),'previous result at destination')
        self.ev.rename(self.dest)
        # Only scratch files in the new, unique attempt directory, after success.
        shutil.rmtree(self.work)
