#!/usr/bin/env python3
"""Audit the complete import, print the statements, and replay the kernel in an empty environment."""
import csv
import gzip
import json
from pathlib import Path
import re
import shutil
from common import arguments,hashes,require,serialized,setup
from layout import FLAGS,check_controls,fingerprint,validate
from record import Run,tools_digest
from inspection import inspect,signature_checks,zipped,library_scope
from signatures import verify_sources
from clauses import index,type_paths,numbered,additional

def verify_names(ev,public,private):
    # Cross-check ordinary source names against the defining module as
    # well as the merged environment. Private names carry a Lean scope.
    data,anchors=numbered()
    extra,more=additional()
    for n,m in more.items():
        require(anchors.setdefault(n,m)==m,'conflicting module for '+n)
    indexed=set()
    seen=set()
    hidden=set()
    private_pattern=re.compile(r'^_private\.(PhaseTwo\.\w+)\.[0-9]+\.(.*)$')
    with gzip.open(ev/'constants.tsv.gz','rt') as f:
        for row in csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE):
            name,mod=row['name'],row['module']
            if name in anchors:
                require(mod==anchors[name] and row['logical']=='1' and row['kind']=='thm',
                        'theorem index owner/kind of '+name)
                indexed.add(name)
            if name in public:
                require(mod=='PhaseTwo.'+public[name].stem and row['logical']=='1','owner of '+name)
                seen.add(name)
            if match:=private_pattern.fullmatch(name):
                if match[2] in private and mod==match[1] and row['logical']=='1':
                    hidden.add((match[2],mod))
    require(indexed==anchors.keys(),'missing anchor '+str(sorted(set(anchors)-indexed)[:5]))
    print(f'PASS {len(data)} printed statements, {len(extra)} selections, {len(indexed)} theorem origins.',flush=True)
    require(set(public)==seen,'unmatched source names '+str(sorted(set(public)-seen)[:5]))
    want={(n,'PhaseTwo.'+p.stem) for n,ps in private.items() for p in ps}
    require(want<=hidden,'unmatched private names '+str(sorted(want-hidden)[:5]))
    return len(seen),len(want)

def main():
    args=arguments(__doc__)
    out,env,info=setup(args)
    with serialized():
        check_controls()
        ev,_,imps,main_modules,search=validate(out,env,info)
        require(shutil.disk_usage(out).free>3*1024**3,'less than 3 GiB free')
        guard=hashes([f for f in ev.iterdir() if f.is_file()])
        tools=tools_digest(search,['lean','leanchecker'])
        items,proofs,defs=index()
        public,internal=verify_sources()
        run=Run(out,env,'audit')
        shutil.copyfile('CHECKS.sha256',run.ev/'checks.sha256')
        (run.ev/'tools.sha256').write_text(tools)
        run.say(f'PASS clean source and object seals. {len(imps)} modules, {len(main_modules)} for Manuscript.')
        raw=run.call('collector',['lean',*FLAGS,'audit/All.lean'],compression=True)
        walk=run.call('walk',['lean',*FLAGS,'--run','audit/Walk.lean','Verification',
                              run.relative(ev/'all-modules.txt')],save=False)
        reported,external=inspect(raw,walk,set(imps),run.ev,imps)
        (run.ev/'external-modules.txt').write_text(''.join(m+'\n' for m in sorted(external)))
        binary=fingerprint(external,search)
        (run.ev/'library.sha256').write_text(binary)
        scope=library_scope(binary,external)
        (run.ev/'imports.json').write_text(json.dumps(scope,indent=2,sort_keys=True)+'\n')
        run.say(f"Library binaries for the actual import on this platform. {scope}")
        run.say(f'PASS all-constant checks, {len(reported)} names and {len(external)} external modules.')
        named,private=verify_names(run.ev,public,internal)
        run.say(f'PASS source and module origins for {named} public and {private} private PhaseTwo declarations.')
        types=run.call('types',['lean',*FLAGS,'--run','audit/Types.lean','Manuscript',*proofs],compression=True)
        links,n=type_paths(types,items,proofs,defs,set(main_modules))
        (run.ev/'type-paths.tsv').write_text(links)
        run.say(f'PASS {len(items)} clause rows, {len(proofs)} theorems, {len(defs)} definitions, '
                f'{len(links.splitlines())-1} paths within {n} statement dependencies.')
        for name in ['Statements','Numbered','Additional','Client','Named']:
            src=Path('audit')/(name+'.lean')
            log=run.call(name,['lean',*FLAGS,str(src)],compression=name not in ['Statements','Numbered','Additional'])
            found=signature_checks(src,log,reported)
            run.say(f'PASS {len(found)} #print axioms checks for {name}.')
        replay=run.call('fresh',['leanchecker','--fresh','--verbose','Verification'])
        require(replay.read_text().strip()=='replaying Verification with --fresh','unexpected replay output')
        run.say('PASS fresh kernel replay of Verification including the full imported environment.')
        check_controls()
        again=setup(args)
        require(again==(out,env,info),'toolchain or environment changed')
        validate(out,env,info)
        require(guard==hashes([f for f in ev.iterdir() if f.is_file()]),'build evidence changed')
        require(binary==fingerprint(external,search),'library binaries changed')
        require(tools==tools_digest(search,['lean','leanchecker']),'verification tool changed')
        run.say('PASS sources, script seals, build evidence, project objects, imports and tools rechecked.')
        run.finish()

if __name__=='__main__':
    main()
