"""Reproduce the accompanying finite checks without modifying any file.
Usage: python3 -B verify.py [short|all]
'all' includes the memory-intensive E7/E8 degree-four computation.
These are supplementary tests. The article uses no numerical input from them.
"""
from pathlib import Path
import subprocess
import sys
import difflib

if len(sys.argv)>2 or sys.argv[1:] not in ([],['short'],['all']):
    raise SystemExit('Expected short or all')
base=Path(__file__).resolve().parent
checks=['pgl4','commutator','borel','reciprocity','orthogonal','characters','parabolic']
if 'all' in sys.argv:
    checks.extend(['quotients','parabolic_sample','large_rank','poincare'])
for key in checks:
    run=subprocess.run([sys.executable,'-B','-E',str(base/(key+'.py'))],
                       cwd=base,stdout=subprocess.PIPE,check=True)
    expected=(base/(key+'.out')).read_bytes()
    if expected!=run.stdout:
        print(''.join(difflib.unified_diff(expected.decode().splitlines(True),
                                           run.stdout.decode().splitlines(True))))
        raise SystemExit(key+' differs')
    print(key+': output reproduced',flush=True)
