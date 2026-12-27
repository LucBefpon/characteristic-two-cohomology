#!/usr/bin/env python3
"""Recompute the distributed audit summaries without using Lean or downloading packages.

This checks the internal consistency of the recorded run. Only a new
compiler and kernel run can verify the proof terms from the sources.
"""
import csv
from datetime import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import tempfile
from clauses import index,type_paths
from common import ROOT,MATHLIB,TOOLCHAIN,check_seal,graph,hashes,require,sha
from inspection import inspect,signature_checks,library_scope
from layout import FLAGS,check_clients,check_controls,client_plan,path_for
from proofs import CHECKERS,check_summary,seed_map,success
from record import check_directory
from reader import render
from signatures import verify_sources
from terms import check_record
from verify import verify_names

def digest(s):
    return re.fullmatch(r'[a-f0-9]{64}',s) is not None

def inventory(f):
    result={}
    for line in f.read_text().splitlines():
        dg,name=line.split('  ',1)
        require(digest(dg) and name not in result and not Path(name).is_absolute()
                and '..' not in Path(name).parts,'invalid inventory '+str(f))
        result[name]=dg
    return result

def output(ev,tmp,name):
    source=ev/(name+'.gz')
    if not source.exists():
        return ev/name
    dest=tmp/name
    with gzip.open(source,'rb') as f,dest.open('xb') as g:
        shutil.copyfileobj(f,g)
    return dest

def library_build(ev,project):
    import library
    lib=ev/'library'
    check_directory(lib)
    plan=library.units()
    info=json.loads((lib/'environment.json').read_text())
    require(info['lean']==project['lean'] and info['compiler']==project['tools']['lean']
            and info['driver']==sha('scripts/library.py') and info['initial_objects']==0
            and info['LEAN_NUM_THREADS']==2 and info['different']==0
            and info['search_order']==['empty output directory','toolchain']
            and info['modules']==len(plan) and info['files']==len(plan)*len(library.KINDS),
            'dependency rebuild environment')
    files=inventory(lib/'binaries.sha256')
    require(files==inventory(Path('provenance/external-binaries.sha256'))
            and set(files)=={f[:-5]+s for m,pkg,f,dg in plan for s in library.KINDS},
            'dependency object comparison')
    with (lib/'build.tsv').open(newline='') as f:
        table=list(csv.DictReader(f,delimiter='\t'))
    require(len(table)==len(plan),'dependency rebuild ledger length')
    total=0
    for i,((m,pkg,f,dg),row) in enumerate(zip(plan,table),1):
        seconds=float(row['seconds'])
        require(row['ordinal']==str(i) and row['module']==m and row['package']==pkg
                and seconds>=0 and row['exit']=='0' and row['output_sha256']==hashlib.sha256(b'').hexdigest()
                and shlex.split(row['command'])==library.command(pkg,f),'dependency ledger row '+m)
        total+=seconds
    require(total<=info['elapsed'] and gzip.decompress((lib/'outputs.log.gz').read_bytes())==b'',
            'dependency rebuild timing or output')
    print(f'PASS clean dependency rebuild records for {len(plan)} modules and {len(files)} identical files.')

def builds(ev,stem,raw,entries,prefix=None):
    with (ev/(stem+'.tsv')).open(newline='') as f:
        table=list(csv.DictReader(f,delimiter='\t'))
    require(len(table)==len(entries),'ledger length '+stem)
    printed=[]
    for i,((m,p),row) in enumerate(zip(entries,table),1):
        require(row['module']==m and row['ordinal']==str(i) and row['exit']=='0'
                and digest(row['object_sha256']) and digest(row['output_sha256'])
                and float(row['seconds'])>=0,'ledger row '+m)
        cmd=shlex.split(row['command'])
        target=Path(cmd[-2])
        if prefix is None:
            prefix=target.parents[len(path_for(m).parts)-1]
            require(prefix.name=='lib' and not prefix.is_absolute(),'output prefix')
        require(cmd==['lean',*FLAGS,'-R'+p.parts[0],'-o',str(prefix/path_for(m)),str(p)],
                'recorded build command '+m)
        if row['output_sha256']!=hashlib.sha256(b'').hexdigest():
            printed.append((('\n$ '+row['command']+'\n').encode(),row['output_sha256'],m))
    with gzip.open(ev/raw,'rb') as f:
        blob=f.read()
    pos=0
    for i,(marker,dg,m) in enumerate(printed):
        require(blob.startswith(marker,pos),'log marker at '+m)
        end=blob.find(printed[i+1][0],pos+len(marker)) if i+1<len(printed) else len(blob)
        require(end>=0 and hashlib.sha256(blob[pos+len(marker):end]).hexdigest()==dg,'compiler output '+m)
        pos=end
    require(pos==len(blob),'extra compiler output')
    label='clean build' if stem=='build' else 'clean client build'
    require((ev/(stem+'.log')).read_text().startswith(f'PASS {label} {len(entries)}/{len(entries)}, all exits zero.'),
            'build log '+stem)
    return prefix

def check_builds(ev):
    check_seal()
    check_clients()
    check_controls()
    base=graph()
    clients,imps,main=client_plan(base)
    info=json.loads((ev/'environment.json').read_text())
    require(info['initial_objects']==0 and info['LEAN_NUM_THREADS']==1 and info['modules']==len(base)
            and info['flags']==[*FLAGS,'-Rsrc'] and TOOLCHAIN in info['lean']
            and info['mathlib_pin']==MATHLIB and info['project_sha256']==sha('PROJECT.sha256'),
            'build environment')
    require((ev/'build-scripts.sha256').read_text()==hashes([Path('scripts/common.py'),Path('scripts/rebuild.py')]),
            'build scripts')
    require((ev/'client.sha256').read_bytes()==Path('CLIENT.sha256').read_bytes(),'client seal')
    drivers=[Path('scripts')/p for p in ['common.py','client.py','layout.py']]
    require((ev/'client-scripts.sha256').read_text()==hashes(drivers),'client build scripts')
    meta=json.loads((ev/'client-environment.json').read_text())
    expected={**{k:v for k,v in info.items() if k not in ('initial_objects','modules','flags','started_utc')},
              'initial_client_objects':0,'modules':len(clients),'flags':[*FLAGS,'-Rclient'],
              'client_sha256':sha('CLIENT.sha256')}
    require(datetime.fromisoformat(info['started_utc'])<datetime.fromisoformat(meta['started_utc'])
            and all(meta[k]==v for k,v in expected.items()),'client environment')
    for name,modules in [('modules',[m for m,p in base]),('main-modules',main),
                         ('all-modules',[m for m,p in base+clients])]:
        require((ev/(name+'.txt')).read_text().splitlines()==modules,name)
    prefix=builds(ev,'build','compiler.log.gz',base)
    builds(ev,'client','clients.log.gz',clients,prefix)
    print(f'PASS compiler records and outputs for {len(imps)} modules. Main import contains {len(main)}.')
    return info,imps,main,prefix.parent

def commands(ev,expected,outputs):
    check_directory(ev)
    steps=json.loads((ev/'commands.json').read_text())
    require([s['step'] for s in steps]==list(expected),'verification command order')
    for row in steps:
        key=row['step']
        date=datetime.fromisoformat(row['started_utc'])
        require(date.tzinfo and row['elapsed_seconds']>=0 and row['exit']==0
                and digest(row['stdout_sha256']) and digest(row['stderr_sha256']),'command status '+key)
        require(shlex.split(row['command'])==expected[key],'command '+key)
        require((row['stdin'] is None)==(key!='nanoda_bin'),'unexpected standard input')
        err=ev/(key+'.err')
        data=err.read_bytes() if err.is_file() else b''
        require(len(data)==row['stderr_bytes'] and hashlib.sha256(data).hexdigest()==row['stderr_sha256'],
                'error log '+key)
        if key=='export':
            require(row['stdout_bytes']>0,'empty export')
        else:
            out=outputs[key]
            require(sha(out)==row['stdout_sha256'] and out.stat().st_size==row['stdout_bytes'],
                    'output log '+key)
    require('PASS all stages. Finished ' in (ev/'summary.log').read_text().splitlines()[-1],
            'incomplete verification log')
    return steps

def libraries(audit,info,external):
    require((audit/'external-modules.txt').read_text().splitlines()==sorted(external),'external modules')
    libs=inventory(audit/'library.sha256')
    scope=library_scope((audit/'library.sha256').read_text(),external)
    require(scope==json.loads((audit/'imports.json').read_text()) and
            scope['missing_files']==scope['different_files']==0,'imported library comparison')
    print(f"PASS imported reference binaries. {scope['imported_modules']} modules from the "
          f"{scope['reference_modules']}-module external build and {scope['toolchain_modules']} toolchain modules.")
    binaries=inventory(Path('provenance/external-binaries.sha256'))
    sources=inventory(Path('provenance/external-sources.sha256'))
    packages={p['name']:p['rev'] for p in json.loads(Path('lake-manifest.json').read_text())['packages']}
    require(packages.get('mathlib')==MATHLIB,'mathlib pin')
    files={n.split('/',1)[1][:-5] for n in sources if n.endswith('.lean') and n.split('/',1)[0] in packages}
    require(len(files)==len(sources) and set(binaries)=={n+s for n in files for s
            in ('.olean','.olean.private','.olean.server','.ir','.ir.sig')},'library inventory mismatch')
    used=set()
    for m in external:
        obj=str(path_for(m))
        matches=[where+obj for where in ('toolchain/','external/') if where+obj in libs]
        require(len(matches)==1,'object for '+m)
        used.add(matches[0])
    require(used=={n for n in libs if n.endswith('.olean')},'wrong object list')
    for n,d in libs.items():
        if n.startswith('external/'):
            require(binaries.get(n.removeprefix('external/'))==d,'external object '+n)
        else:
            require(n.startswith('toolchain/'),'unknown library file '+n)
    tools=inventory(audit/'tools.sha256')
    require(all(tools.get('bin/'+n)==dg for n,dg in info['tools'].items()),'tool mismatch')
    print(f'PASS {len(external)} external and toolchain imports, {len(files)} pinned library source records.')

def audit_run(ev,tmp,info,imps,main,root):
    audit=ev/'audit'
    require((audit/'checks.sha256').read_bytes()==Path('CHECKS.sha256').read_bytes(),'audit input seal')
    items,proofs,defs=index()
    calls={'collector':['lean',*FLAGS,'audit/All.lean'],
           'walk':['lean',*FLAGS,'--run','audit/Walk.lean','Verification',str(root/'evidence/all-modules.txt')],
           'types':['lean',*FLAGS,'--run','audit/Types.lean','Manuscript',*proofs]}
    for key in ['Statements','Numbered','Additional','Client','Named']:
        calls[key]=['lean',*FLAGS,'audit/'+key+'.lean']
    calls['fresh']=['leanchecker','--fresh','--verbose','Verification']
    logs={key:output(audit,tmp,'graph.tsv' if key=='walk' else key+'.log') for key in calls}
    commands(audit,calls,logs)
    require(logs['fresh'].read_text().strip()=='replaying Verification with --fresh','fresh replay record')
    derived=tmp/'derived'
    derived.mkdir()
    reported,external=inspect(logs['collector'],logs['walk'],set(imps),derived,imps)
    for f in derived.iterdir():
        if f.suffix=='.gz':
            with gzip.open(f,'rb') as x,gzip.open(audit/f.name,'rb') as y:
                require(hashlib.file_digest(x,'sha256').digest()==hashlib.file_digest(y,'sha256').digest(),
                        'decompressed digest '+f.name)
        else:
            require(sha(f)==sha(audit/f.name),'reconstructed audit mismatch '+f.name)
    libraries(audit,info,external)
    named,hidden=verify_names(audit,*verify_sources())
    for key in ['Statements','Numbered','Additional','Client','Named']:
        signature_checks(Path('audit')/(key+'.lean'),logs[key],reported)
    links,n=type_paths(logs['types'],items,proofs,defs,set(main))
    require((audit/'type-paths.tsv').read_text()==links,'incorrect clause paths')
    print(f'PASS source origins for {named} public and {hidden} private PhaseTwo names, and all named axiom checks.')
    print(f'PASS {len(items)} clause rows, {len(links.splitlines())-1} statement paths, {n} statement dependencies.')

def export_run(ev,tmp,root):
    from export import command
    export=ev/'export'
    audit=ev/'audit'
    tools=inventory(export/'tools.sha256')
    require(all(tools.get(n)==dg for n,dg in inventory(audit/'tools.sha256').items()),'different Lean binaries')
    logs={t:export/(t+'.log') for t in CHECKERS}
    data=json.loads((export/'commands.json').read_text())
    stream=Path(data[1]['stdin'])
    require(stream.name=='proof.ndjson' and stream.parent.parent==root and
            stream.parent.name.startswith('export-'),'proof stream path')
    calls={'export':['lean',*FLAGS,'--run','audit/Export.lean','Verification',
                     str(root/'evidence/all-modules.txt'),str(stream.with_name('seeds.tsv'))]}
    for tool in CHECKERS:
        calls[tool]=command(tool,str(stream))
        require('bin/'+tool in tools,'checker digest '+tool)
    commands(export,calls,logs)
    seeds=seed_map(output(export,tmp,'seeds.tsv'),audit)
    report=json.loads((export/'inventory.json').read_text())
    check_summary(report,seeds)
    stats=json.loads((export/'expressions.json').read_text())
    check_record(audit,seeds,report,data[0],stats)
    print(f"PASS recorded native/export dependency comparison for {stats['comparison']['declarations']} declarations.")
    require(data[0]['stdout_sha256'] in (export/'summary.log').read_text(),'export digest record')
    for t,log in logs.items():
        success(t,report,log,export/(t+'.err'))
    print(f"PASS recorded export of {len(seeds)} roots, {report['constants']} declarations, {len(logs)} checker logs.")

def main():
    os.chdir(ROOT)
    ev=Path('verification')
    check_directory(ev)
    info,imps,main_modules,root=check_builds(ev)
    library_build(ev,info)
    with tempfile.TemporaryDirectory(prefix='lean-record-') as temp:
        audit_run(ev,Path(temp),info,imps,main_modules,root)
        export_run(ev,Path(temp),root)
    require(render(ev/'audit')==Path('review/Index.md').read_text(),'rendered article index')
    print('PASS links from the manuscript tables to the recorded declaration types and definitions.')
    print('PASS recorded evidence. No Lean compiler or kernel was run in this mode.')

if __name__=='__main__':
    main()
