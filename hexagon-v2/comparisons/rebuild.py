"""Compile the comparison modules against a built, pinned v2 package."""
import fcntl, hashlib, json, os, re, subprocess, time
from pathlib import Path
here = Path(__file__).resolve().parent


def sha(f):
    with f.open('rb') as h:
        return hashlib.file_digest(h, 'sha256').hexdigest()


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def cmd(a, log, env, lock=None, test=None):
    with open(lock, 'a') if lock else open(os.devnull, 'w') as guard:
        if lock:
            fcntl.flock(guard, fcntl.LOCK_EX)
        if test:
            test()
        start = time.time()
        with log.open('wb') as out:
            p = subprocess.Popen(a, cwd=here, stdout=out, stderr=subprocess.STDOUT, env=env)
            try:
                while p.poll() is None:
                    try:
                        p.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        if test:
                            test()
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()
            check(p.returncode == 0, log.name + ' failed')
        return round(time.time() - start, 2)


def compile_all(dest, project, library, tool, lock=None, test=None):
    env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, [dest / 'obj', project, library])), 'LEAN_NUM_THREADS': '1'}
    for q in ('obj', 'logs'):
        (dest / q).mkdir(exist_ok=True, parents=True)
    sources = {f.stem: f for f in sorted((here / 'src').glob('*.lean'))}
    order = []
    visiting = set()

    def visit(m):
        if m in order:
            return
        check(m not in visiting, 'import cycle')
        visiting.add(m)
        for child in re.findall('(?m)^import ([\\w.]+)', sources[m].read_text()):
            if child in sources:
                visit(child)
        visiting.remove(m)
        order.append(m)
    for m in sources:
        visit(m)
    ledger = dest / 'ledger.jsonl'
    done = {r['module']: r for r in map(json.loads, ledger.read_text().splitlines())} if ledger.exists() else {}
    check(done.keys() <= sources.keys(), 'source removed')
    for m in order:
        f = sources[m]
        out = dest / 'obj' / (m + '.olean')
        log = dest / 'logs' / (m + '.txt')
        if m in done:
            check((sha(f), sha(out), sha(log)) == tuple((done[m][k] for k in ['source', 'object', 'log'])), m + ' modified')
            continue
        check(re.fullmatch('[A-Z][A-Za-z0-9_]*', m), m)
        t = cmd([str(tool / 'lean'), '-j1', '-DwarningAsError=true', '-Rsrc', '-o', str(out), 'src/' + f.name], log, env, lock, test)
        with ledger.open('a') as h:
            print(json.dumps(dict(module=m, source=sha(f), object=sha(out), log=sha(log), seconds=t)), file=h)
    return env
