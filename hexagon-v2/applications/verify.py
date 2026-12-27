"""Rebuild the examples and the additional applications after the comparison checks."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,sys,time
here=Path(__file__).resolve().parent
def need(v,s):
 if not v: raise ValueError(s)
def sha(p):
 with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def verify(tool,comparison,project,library,out,guard=None):
 c=here.parent/'comparisons'
 e=here.parent/'examples'
 sys.path.insert(0,str(c))
 from validate import receipt,verify_build
 verified=c.resolve().parent/'verified'
 seal=comparison/'validation.json'
 examples=e/'evidence/checked.json'
 controls=[here/'ORDER.txt',here/'Audit.lean',here/'verify.py',examples,seal]
 before=[sha(f) for f in controls]
 record=json.loads(seal.read_text())
 def check_comparison():
  names=set((comparison/'names.txt').read_text().splitlines())
  need(len(names)==7519 and verify_build(comparison,project,library)==names,'comparison modules')
  need((comparison/'replay.log').read_text().strip()=='replaying SupplementChecks with --fresh','comparison replay')
  need(record==receipt(comparison,project,library,tool,verified),'stale comparison validation')
  need(before==[sha(f) for f in controls],'controls changed')
 check_comparison()
 if guard:guard()
 out.mkdir()
 obj=out/'obj'
 logs=out/'logs'
 obj.mkdir()
 logs.mkdir()
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,comparison/'obj',project,library])),LEAN_NUM_THREADS='1')
 entries=['JointEightDense','JointEightOrbits','Applications']
 order=(here/'ORDER.txt').read_text().splitlines()
 modules=entries+order
 need(len(set(modules))==len(modules) and order[-1]=='GeometricApplications','order')
 need({p.stem for p in (here/'src').glob('*.lean')}==set(order),'source names')
 seen=set()
 def command(cwd,argv,f):
  if guard: guard()
  start=time.monotonic()
  with f.open('wb') as z:
   child=subprocess.Popen(list(map(str,argv)),env=env,cwd=cwd,stdout=z,stderr=subprocess.STDOUT)
   try:
    while child.poll() is None:
     try:child.wait(timeout=10)
     except subprocess.TimeoutExpired:
      if guard:guard()
   finally:
    if child.poll() is None:child.terminate();child.wait()
   need(child.returncode==0,'see '+f.name)
  print(f.name,0,round(time.monotonic()-start,2),flush=True)
 def evidence(m):
  p=e if m in entries else here/'src'
  return dict(module=m,source=sha(p/(m+'.lean')),object=sha(obj/(m+'.olean')),log=sha(logs/(m+'.txt')))
 compiler=[tool/'lean','-j1','-DwarningAsError=true','-R.']
 ledger=[]
 for m in modules:
  need(re.fullmatch('[A-Z][a-zA-Z0-9_]*',m) and not any((base/(m+'.olean')).exists() for base in (project,library,comparison/'obj')),m)
  src=e if m in entries else here/'src'
  pre=sha(src/(m+'.lean'))
  for dep in re.findall(r'(?m)^import ([\w.]+)',(src/(m+'.lean')).read_text()):
   need(dep not in modules or dep in seen, m+' imports '+dep+' out of order')
  command(src,compiler+[m+'.lean','-o',obj/(m+'.olean')],logs/(m+'.txt'))
  x=evidence(m)
  need(x['source']==pre,m)
  seen.add(m);ledger.append(x)
 need([(x['module'],x['source']) for x in ledger[:len(entries)]]==
      [(x['module'],x['source']) for x in json.loads(examples.read_text())],
      'released example sources')
 audit=out/'audit.tsv'
 command(here,compiler+['Audit.lean'],audit)
 sys.path.insert(0,str(verified/'scripts'))
 from inspection import inspect as inspect_proofs
 names=out/'names.txt'
 names.write_text(''.join(m+'\n' for m in sorted(seen)))
 walk=out/'walk.tsv'
 command(here,[tool/'lean','-j1','-DwarningAsError=true','--run',verified/'audit/Walk.lean',
               'GeometricApplications',names],walk)
 imports={m:re.findall(r'(?m)^import ([\w.]+)',((e if m in entries else here/'src')/(m+'.lean')).read_text()) for m in seen}
 _,external=inspect_proofs(audit,walk,seen,out,imports)
 prior=set()
 with (comparison/'walk.tsv').open() as f:
  for row in f:
   if row.startswith('C\t'): break
   if row.startswith('M\t'): prior.add(row.split('\t',2)[1])
 need(external<=prior,'imports outside comparison closure '+str(sorted(external-prior)))
 decl=[l.split('\t') for l in audit.read_text().splitlines() if l.startswith('C\t')]
 count=sum(a[2]=='true' for a in decl)
 replay=out/'replay.log'
 command(here,[tool/'leanchecker','--fresh','--verbose','GeometricApplications'],replay)
 need(replay.read_text().strip()=='replaying GeometricApplications with --fresh','replay')
 need(ledger==[evidence(m) for m in modules],'proof changed')
 check_comparison()
 (out/'checked.json').write_text(json.dumps(ledger,indent=2)+'\n')
 print('PASS',len(ledger),'modules including the three examples,',len(decl),'constant records including',count,'theorem records. Fresh replay and final digest checks passed.',flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 for key in ['tool','comparison','project','library','out']:p.add_argument('--'+key,type=lambda x:Path(x).resolve(),required=True)
 verify(**vars(p.parse_args()))
