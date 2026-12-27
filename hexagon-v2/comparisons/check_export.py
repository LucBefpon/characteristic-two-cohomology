"""Optional serial proof export and four validators. Stream the same gzip archive each time."""
from contextlib import contextmanager
from pathlib import Path
import hashlib
import gzip
import json
import os
import subprocess
import sys
import time
from validate import args, verify_build, check, sha, receipt


@contextmanager
def unpack(data):
    reader = subprocess.Popen(['gzip', '-dc', str(data)], stdout=subprocess.PIPE)
    try:
        yield reader.stdout
        reader.stdout.close()  # release the pipe even on early consumer success
        check(reader.wait() == 0, 'gzip exit status')
    finally:
        reader.stdout.close()
        if reader.poll() is None:
            reader.kill()
            reader.wait()


def wait(proc, test):
    try:
        while proc.poll() is None:
            try:
                proc.wait(timeout=12)
            except subprocess.TimeoutExpired:
                if test:
                    test()
        check(proc.returncode == 0, 'validator failure '+str(proc.args[0]))
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def export(dest, project, library, tool, verified, test=None):
    sys.path.insert(0, str(verified/'scripts'))
    from proofs import CHECKERS, scan, seed_map, success
    from terms import checked
    os.chdir(verified)
    env = dict(os.environ, LEAN_NUM_THREADS='1',
               LEAN_PATH=os.pathsep.join(map(str, [dest/'obj', project, library])))
    names = dest/'names.txt'
    check(verify_build(dest, project, library) == set(names.read_text().splitlines()),
          'unmatched source set')
    check((dest/'replay.log').read_text().strip() == 'replaying SupplementChecks with --fresh',
          'run validate.py first')
    validation = dest/'validation.json'
    record = json.loads(validation.read_text())
    check(record == receipt(dest, project, library, tool, verified), 'stale validation')
    ev = dest/'export'
    ev.mkdir(exist_ok=True)
    cfg = verified/'audit/nanoda.json'
    executables = [tool/name for name in ['lean', *CHECKERS]]
    seals = {path.name: sha(path) for path in executables}
    stream = ev/'proof.ndjson.gz'
    seeds = ev/'seeds.tsv'
    stamp = ev/'seal.json'
    if not stamp.is_file():
        print('Exporting all logical roots', flush=True)
        start = time.monotonic()
        digest = hashlib.sha256()
        size = 0
        with (ev/'export.err').open('wb') as err:
            args = [str(tool/'lean'), '-j1', '-DwarningAsError=true', '--run',
                    'audit/Export.lean', 'SupplementChecks', str(names), str(seeds)]
            with subprocess.Popen(args, stdout=subprocess.PIPE, stderr=err, env=env) as proc:
                try:
                    with gzip.open(stream,'wb',compresslevel=2) as sink:
                        for block in iter(lambda: proc.stdout.read(1024*1024), b''):
                            digest.update(block)
                            size += len(block)
                            sink.write(block)
                            if test and size % (64*1024*1024) == 0:
                                test()
                    wait(proc, test)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()
        stamp.write_text(json.dumps(dict(raw=digest.hexdigest(), bytes=size, gzip=sha(stream),
                                         names=sha(names), seeds=sha(seeds), tools=seals,
                                         validation=sha(validation),
                                         ledger=sha(dest/'ledger.jsonl')), indent=2)+'\n')
        print('Export time', round(time.monotonic()-start,1), flush=True)
    seal = json.loads(stamp.read_text())
    check(seal.get('validation') == sha(validation), 'export belongs to another validation')
    check(seal['names'] == sha(names) and seal['seeds'] == sha(seeds)
          and seal['ledger'] == sha(dest/'ledger.jsonl') and seal['tools'] == seals
          and seal['gzip'] == sha(stream), 'export seal')
    print('Proof stream', seal['raw'], seal['bytes'], flush=True)
    wanted = seed_map(seeds, dest)
    with unpack(stream) as pipe:
        report = scan(Path('/dev/fd/'+str(pipe.fileno())), wanted)
    (ev/'inventory.json').write_text(json.dumps(report, sort_keys=True, indent=2)+'\n')
    with unpack(stream) as pipe:
        stats = checked(Path('/dev/fd/'+str(pipe.fileno())),dest,wanted,report,seal['raw'])
    (ev/'expressions.json').write_text(json.dumps(stats, sort_keys=True, indent=2)+'\n')
    check(stats['export_bytes'] == seal['bytes'], 'size disagreement')
    check(stats['comparison']['declarations'] == report['constants'], 'unreachable declarations')
    print('PASS roots, declarations and expression graph', len(wanted), report['constants'],
          sum(stats['expression_kinds'].values()), flush=True)
    for name in CHECKERS:
        if test:
            test()
        log = ev/(name+'.log')
        err = ev/(name+'.err')
        marker = ev/(name+'.json')
        if marker.exists():
            prior = json.loads(marker.read_text())
            check(prior['stamp']==sha(stamp) and prior['stdout']==sha(log)
                  and prior['stderr']==sha(err) and prior['exit']==0,'result changed')
            success(name, report, log, err)
            print('Confirmed prior PASS', name, flush=True)
            continue
        args = [str(tool/name)]
        if name == 'nanoda_bin':
            args.append(str(cfg))
        else:
            args += ['--import' if name == 'lean4lean' else '--from-export', '/dev/stdin']
        start = time.monotonic()
        print('Starting', name, flush=True)
        with unpack(stream) as pipe, log.open('wb') as out, err.open('wb') as errors:
            with subprocess.Popen(args, stdout=out, stderr=errors, stdin=pipe, env=env) as proc:
                wait(proc, test)
        success(name, report, log, err)
        check(sha(stream)==seal['gzip'] and seals[name]==sha(tool/name), 'input changed')
        elapsed = round(time.monotonic()-start,2)
        marker.write_text(json.dumps(dict(stamp=sha(stamp), stdout=sha(log), stderr=sha(err),
                                          exit=0, seconds=elapsed), indent=2)+'\n')
        print('PASS', name, elapsed, flush=True)
    check(verify_build(dest,project,library)==set(names.read_text().splitlines()),'inputs changed')
    check(record == json.loads(validation.read_text()) == receipt(dest, project, library, tool, verified),
          'validation changed')
    print('PASS all four checks', flush=True)


if __name__ == '__main__':
    export(*args())
