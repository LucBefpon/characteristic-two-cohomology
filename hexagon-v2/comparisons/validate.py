"""Replay and audit the combined baseline and comparison sources with Lean 4.36.0."""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import sys
from rebuild import check, cmd, compile_all, here, sha


def inputs(project, library, tool, verified):
    # Compare the same local build and controls across validation and export.
    groups = {
        'comparison': (here, ['rebuild.py', 'validate.py', 'check_export.py',
                              'Audit.lean', 'Signatures.lean']),
        'project': (project.parent/'evidence', ['build.tsv', 'client.tsv',
                                               'environment.json', 'client-environment.json']),
        'library': (library.parent/'evidence', ['binaries.sha256']),
        'tools': (tool, ['lean', 'leanchecker']),
        'v2': (verified, ['CHECKS.sha256', 'verification/all-modules.txt',
                          'provenance/external-binaries.sha256', 'review/clauses.tsv',
                          'audit/Statements.lean', 'audit/Walk.lean', 'audit/Export.lean',
                          'audit/nanoda.json', 'scripts/common.py', 'scripts/inspection.py',
                          'scripts/clauses.py', 'scripts/printed.py', 'scripts/proofs.py',
                          'scripts/terms.py']),
    }
    state = {k: {n: sha(base/n) for n in paths} for k, (base, paths) in groups.items()}
    ev = project.parent/'evidence'
    base = json.loads((ev/'environment.json').read_text())
    client = json.loads((ev/'client-environment.json').read_text())
    check(base['tools'] == client['tools'] == state['tools'], 'v2 tool mismatch')
    check(base['project_sha256'] == client['project_sha256'] == sha(verified/'PROJECT.sha256')
          and client['client_sha256'] == sha(verified/'CLIENT.sha256'), 'v2 source inventories')
    return state


def receipt(dest, project, library, tool, verified):
    names = ['names.txt', 'ledger.jsonl', 'dependencies.sha256', 'constants.tsv.gz',
             'graph.tsv.gz', 'signatures.log', 'replay.log', 'axioms.tsv', 'walk.tsv']
    roots = {'library': library, 'toolchain': tool.parent/'lib/lean'}
    for row in (dest/'dependencies.sha256').read_text().splitlines():
        digest, path = row.split('  ', 1)
        origin, filename = path.split('/', 1)
        check(sha(roots[origin]/filename) == digest, 'dependency changed '+path)
    return dict(root='SupplementChecks', replay_exit=0,
                inputs=inputs(project, library, tool, verified),
                evidence={n: sha(dest/n) for n in names})


def files_in(folder):
    paths = set()
    for p in folder.rglob('*'):
        check(not p.is_symlink(), 'unexpected link '+str(p))
        if not p.is_dir():
            check(p.is_file(), 'unexpected entry '+str(p))
            paths.add(p.relative_to(folder).as_posix())
    return paths


def verify_build(dest, project, library):
    """Compare dependency binaries to the v2 build logs and the local object ledger."""
    for folder in (project, library):
        check(folder.name == 'lib', 'use the lib directory of the indicated clean build')
    baseline = {}
    for table in ('build.tsv', 'client.tsv'):
        path = project.parent / 'evidence' / table
        with path.open() as f:
            for entry in csv.DictReader(f, delimiter='\t'):
                m = entry['module']
                check(entry['exit'] == '0' and m not in baseline, 'build record for '+m)
                baseline[m] = entry['object_sha256']
    objects = {m.replace('.', '/')+'.olean' for m in baseline}
    check(len(baseline) == 6753 and files_in(project) == objects, 'baseline coverage')
    for name, digest in baseline.items():
        check(sha(project / (name.replace('.', '/')+'.olean')) == digest, 'object '+name)
    rows = (library.parent/'evidence/binaries.sha256').read_text().splitlines()
    manifest = dict(reversed(row.split('  ', 1)) for row in rows)
    check(len(rows) == len(manifest) and files_in(library) == manifest.keys(), 'library files')
    for path, digest in manifest.items():
        check(sha(library / path) == digest, 'dependency '+path)
    sources = {p.stem: p for p in (here/'src').glob('*.lean')}
    mods = set()
    for row in (dest/'ledger.jsonl').read_text().splitlines():
        x = json.loads(row)
        m = x['module']
        obj = dest/'obj'/(m+'.olean')
        log = dest/'logs'/(m+'.txt')
        check(m in sources and m not in mods and m not in baseline, 'name '+m)
        check(not (library / (m+'.olean')).exists(), 'dependency shadowed '+m)
        for f, k in [(sources[m], 'source'), (obj, 'object'), (log, 'log')]:
            check(sha(f) == x[k], 'ledger mismatch '+m+' '+k)
        mods.add(m)
    check(mods == sources.keys() and files_in(dest/'obj') == {m+'.olean' for m in mods}
          and files_in(here/'src') == {m+'.lean' for m in mods}, 'extension module set')
    return set(baseline) | mods


def audit(dest, project, library, tool, verified, env, lock=None, test=None):
    sys.path.insert(0, str(verified/'scripts'))
    from inspection import inspect, signature_checks
    before = inputs(project, library, tool, verified)
    ledger = sha(dest/'ledger.jsonl')
    expected = verify_build(dest, project, library)
    base = set((verified/'verification/all-modules.txt').read_text().splitlines())
    check(base == expected - {p.stem for p in (here/'src').glob('*.lean')}, 'wrong v2 modules')
    source = (here/'Signatures.lean').read_text()
    check(re.findall(r'(?m)^#check @(\S+)$', source) ==
          re.findall(r'(?m)^#print axioms (\S+)$', source), 'signature pairs')
    names = dest/'names.txt'
    names.write_text(''.join(k+'\n' for k in sorted(expected)))
    print('PASS input digests and build ledgers', len(expected), flush=True)
    lean = [str(tool/'lean'), '-j1', '-DwarningAsError=true']
    raw, walk = dest/'axioms.tsv', dest/'walk.tsv'
    cmd(lean+['Audit.lean'], raw, env, lock, test)
    cmd(lean+['--run', str(verified/'audit/Walk.lean'), 'SupplementChecks', str(names)],
        walk, env, lock, test)
    if test:
        test()
    reported, external = inspect(raw, walk, expected, dest)
    modules = {p.stem: re.findall(r'(?m)^import ([\w.]+)', p.read_text())
               for p in (here/'src').glob('*.lean')}
    for line in walk.open():
        if line.startswith('M\t'):
            _, m, _, _, imports = line.rstrip('\n').split('\t')
            if m in modules:
                check([n for n in imports.split(',') if n and n != 'Init'] == modules[m],
                      'import mismatch '+m)
    paths = {'toolchain': tool.parent/'lib/lean', 'library': library}
    gold = dict(reversed(row.split('  ', 1)) for row in
                (verified/'provenance/external-binaries.sha256').read_text().splitlines())
    rows = (library.parent/'evidence/binaries.sha256').read_text().splitlines()
    local = dict(reversed(row.split('  ', 1)) for row in rows)
    check(len(rows) == len(local) and local.keys() == gold.keys(), 'library coverage')
    print('Library files differing from reference', sum(local[n] != gold[n] for n in gold))
    with (dest/'dependencies.sha256').open('w') as handle:
        for module in sorted(external):
            base = module.replace('.', '/')
            found = [k for k, folder in paths.items() if (folder/(base+'.olean')).is_file()]
            check(len(found) == 1, 'missing or ambiguous import '+module)
            label = found[0]
            for suffix in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'):
                filename = base+suffix
                f = paths[label]/filename
                if f.is_file():
                    if label == 'library':
                        check(filename in gold, 'unknown library file '+filename)
                    print(sha(f)+'  '+label+'/'+filename, file=handle)
    print('PASS external dependency inventory', len(external), flush=True)
    sig = dest/'signatures.log'
    cmd(lean+['Signatures.lean'], sig, env, lock, test)
    named = signature_checks(here/'Signatures.lean', sig, reported)
    print('PASS checked signatures and axiom reports', len(named), flush=True)
    replay = dest/'replay.log'
    elapsed = cmd([str(tool/'leanchecker'), '--fresh', '--verbose', 'SupplementChecks'],
                  replay, env, lock, test)
    check(replay.read_text().strip() == 'replaying SupplementChecks with --fresh', 'replay')
    check(expected == verify_build(dest, project, library), 'proof inputs changed')
    proof = receipt(dest, project, library, tool, verified)
    check(proof['inputs'] == before and proof['evidence']['ledger.jsonl'] == ledger,
          'validation inputs changed')
    tmp = dest/'validation.json.part'
    tmp.write_text(json.dumps(proof, sort_keys=True, indent=2)+'\n')
    tmp.replace(dest/'validation.json')
    print('PASS fresh kernel replay and final object check', elapsed, flush=True)


def args():
    parser = argparse.ArgumentParser()
    for flag in ('project', 'library', 'tool', 'out'):
        parser.add_argument('--'+flag, type=Path, required=True)
    parser.add_argument('--verified', type=Path, default=here.parent/'verified')
    a = parser.parse_args()
    return [i.resolve() for i in (a.out, a.project, a.library, a.tool, a.verified)]


if __name__ == '__main__':
    out, project, library, tool, verified = args()
    initial = inputs(project, library, tool, verified)
    sources = {f: sha(f) for f in (here/'src').glob('*.lean')}
    out.mkdir(parents=True)
    env = compile_all(out, project, library, tool)
    check(initial == inputs(project, library, tool, verified), 'build inputs changed')
    check(sources == {f: sha(f) for f in (here/'src').glob('*.lean')}, 'sources changed')
    audit(out, project, library, tool, verified, env)
