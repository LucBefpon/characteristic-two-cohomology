"""Compare finite calculations from earlier reviews with archived outputs."""
from pathlib import Path
import subprocess, sys, tempfile
here = Path(__file__).resolve().parent
tests = sorted(here.glob('*/*.py'))
if len(tests) != 20:
    raise SystemExit('Missing test files')
for script in tests:
    with tempfile.TemporaryDirectory() as scratch:
        output = subprocess.check_output([sys.executable,'-B','-E',str(script)],cwd=scratch)
    if output != script.with_suffix('.out').read_bytes():
        raise SystemExit(f'{script.name} differs')
    print(script.name, 'output reproduced',flush=True)
