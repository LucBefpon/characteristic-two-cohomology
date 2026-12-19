"""Run the 21 audit checks in isolation and compare the saved results."""
from pathlib import Path
import subprocess, sys, tempfile
root = Path(__file__).resolve().parent
for folder, count in [('independent',15),('reconciliation',6)]:
    tests = root / folder / 'tests'
    scripts = sorted(tests.glob('check_*.py'))
    if len(scripts) != count: raise SystemExit(f'Missing scripts in {tests}')
    outputs = set(tests.glob('*.json'))
    for script in scripts:
        with tempfile.TemporaryDirectory() as scratch:
            result = subprocess.run([sys.executable,'-B','-E',str(script)],cwd=scratch,stdout=subprocess.PIPE,check=True)
            if folder == 'independent':
                generated, = Path(scratch).glob('*.json')
                data = generated.read_bytes()
                expected = tests/generated.name
            else:
                data = result.stdout
                expected = tests/(script.stem[6:]+'.json')
            outputs.remove(expected)
            if data != expected.read_bytes():
                raise SystemExit(f'{script.name}: different output for {expected.name}')
            print(f'{script.name} matches {expected.name}',flush=True)
    if outputs: raise SystemExit('Unused output files')
