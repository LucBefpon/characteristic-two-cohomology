#!/usr/bin/env python3
"""Check the complete logical proof export with four separate readers, one at a time."""
import json
import shutil
from pathlib import Path
from common import arguments,hashes,require,serialized,setup,sha
from layout import FLAGS,check_controls,fingerprint,validate
from record import Run,check_directory,tools_digest
from inspection import zipped
from proofs import CHECKERS,endpoints,seed_map,scan,success
from terms import checked

def command(tool,stream):
    if tool=='nanoda_bin':
        return [tool,'audit/nanoda.json']
    return [tool,'--import' if tool=='lean4lean' else '--from-export',stream]

def main():
    args=arguments(__doc__)
    out,env,info=setup(args)
    with serialized():
        check_controls()
        ev,_,imps,_,search=validate(out,env,info)
        audit=ev/'audit'
        check_directory(audit)
        require((audit/'checks.sha256').read_bytes()==Path('CHECKS.sha256').read_bytes(),'audit scripts changed')
        require(not (ev/'export').exists(),'export evidence already present')
        require(shutil.disk_usage(out).free>10*1024**3,'free at least 10 GiB for the optional export')
        guard=hashes([f for f in ev.rglob('*') if f.is_file()])
        tools=['lean',*CHECKERS]
        for t in tools:
            require(shutil.which(t,path=env['PATH'])==str(search[-1].parent.parent/'bin'/t),'tool '+t)
        digests=tools_digest(search,tools)
        imports=(audit/'external-modules.txt').read_text().splitlines()
        binary=(audit/'library.sha256').read_text()
        require(binary==fingerprint(imports,search),'library changed')
        run=Run(out,env,'export')
        (run.ev/'tools.sha256').write_text(digests)
        run.say(f'PASS {len(imps)} built modules, control and object seals, complete prior audit.')
        seeds=run.work/'seeds.tsv'
        stream=run.call('export',['lean',*FLAGS,'--run','audit/Export.lean','Verification',
            run.relative(ev/'all-modules.txt'),run.relative(seeds)],output=run.work/'proof.ndjson',save=False)
        digest=run.rows[-1]['stdout_sha256']
        run.say(f'Proof stream {digest}, {stream.stat().st_size} bytes.')
        wanted=seed_map(seeds,audit)
        zipped(seeds,run.ev/'seeds.tsv.gz')
        report=scan(stream,wanted)
        (run.ev/'inventory.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
        run.say(f"PASS {len(wanted)} logical roots, {report['constants']} exported constants, "
                f"{report['blocks']} declaration records, {len(endpoints())} named theorem bodies.")
        run.say('Reading all exported expressions independently of the environment walk.')
        stats=checked(stream,audit,wanted,report,digest)
        (run.ev/'expressions.json').write_text(json.dumps(stats,indent=2,sort_keys=True)+'\n')
        graph=stats['comparison']
        run.say(f"PASS independent comparison of {sum(stats['expression_kinds'].values())} expressions, "
                f"{graph['declarations']} declarations, {graph['term_edges']} term edges and "
                f"{graph['package_edges']} package edges. All logical axiom sets agree.")
        for t in CHECKERS:
            require(shutil.disk_usage(out).free>3*1024**3,'space reserve')
            log=run.call(t,command(t,run.relative(stream)),stdin=stream if t=='nanoda_bin' else None)
            success(t,report,log,run.work/(t+'.err'))
            require(sha(stream)==digest,'stream changed during '+t)
            run.say('PASS '+t+' on identical proof bytes.')
        check_controls()
        require(setup(args)==(out,env,info),'toolchain or environment changed')
        validate(out,env,info)
        check_directory(audit)
        require(guard==hashes([f for f in ev.rglob('*') if f.is_file()]),'prior evidence changed')
        require(binary==fingerprint(imports,search),'external objects changed')
        require(digests==tools_digest(search,tools),'checker changed')
        run.say('PASS inputs and prior evidence rechecked. Removing only this temporary proof stream and scratch files.')
        run.finish()

if __name__=='__main__':
    main()
