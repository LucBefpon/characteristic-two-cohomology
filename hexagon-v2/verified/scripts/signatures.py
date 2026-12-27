"""Recreate named checks for the ordinary source declarations of PhaseTwo."""
import csv
import hashlib
import re
from collections import Counter
from pathlib import Path
from common import require,sha,strip_comments

def source_layers():
    """Compare the flat build manifest with the original inventories, including the research checkpoint."""
    with Path('provenance/layers.tsv').open(newline='') as f:
        data=list(csv.DictReader(f,delimiter='\t'))
    expected={'v1.0.1':2013,'v1.0.1-root':1,'Rev59':49,'LeviCheck':23,'PhaseTwo':2619}
    require(Counter(r['layer'] for r in data)==expected,'source layer sizes')
    project={path:dg for dg,path in (s.split('  ',1) for s in Path('PROJECT.sha256').read_text().splitlines())
             if path.startswith('src/') and path!='src/Expanded.lean'}
    require(len(project)==len(data) and {r['file']:r['sha256'] for r in data}==project,'source layers')
    for r in data:
        name=r['file']
        group={'Cohomology.lean':'v1.0.1-root','Rev59':'Rev59','AstraSprint':'Rev59',
               'LeviCheck':'LeviCheck','PhaseTwo':'PhaseTwo'}.get(Path(name).parts[1],'v1.0.1')
        require(r['layer']==group,'incorrect source layer '+name)
    baseline=Path('provenance/public-v1.0.1.sha256')
    original=''.join(f"{r['sha256']}  {r['file'][4:]}\n" for r in data if r['layer']=='v1.0.1')
    require(sha(baseline)=='3caf3bcc7f18d9376200697c96b613be0c2f7954d565e480074cb5e8bc5f5dc6'
            and baseline.read_bytes()==original.encode()
            and project['src/Cohomology.lean']=='7667dd9a46ea303761e3968f35f23791a3d41a15b353324a9e37c9fd6e93b30e',
            'public source inventory')
    frozen=''.join(f"{r['sha256']}  phase2/{r['file']}\n" for r in data if r['layer']=='PhaseTwo')
    require(hashlib.sha256(frozen.encode()).hexdigest()=='afaa9c16f36eb0bfc2efd6e6aac2c2265fe1dd83e9edb44dc35d471d9b0850bf',
            'research checkpoint')
    print(f'PASS source layers for {len(data)} earlier modules, public inventory and research checkpoint.',flush=True)

# Only explicitly named declarations are printed individually. Anonymous
# instances, generated and scoped names are enumerated from the kernel data.
DECL = re.compile(r"^(?:@\[[^]]*\]\s*)?((?:(?:private|protected|noncomputable|scoped|local)\s+)*)"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^:\s({\[]+)")

def inventory(folder):
    found={}
    internal={}
    for f in sorted(Path(folder).glob('*.lean')):
        stack=[]
        for line in strip_comments(f.read_text()).splitlines():
            s=line.strip()
            if s.startswith('namespace '):
                stack.append(s.split()[1])
            elif s.startswith('end ') and stack and s.split()[1]==stack[-1]:
                stack.pop()
            match=DECL.match(s)
            if match:
                name='.'.join(stack+[match[2]])
                require(stack and name.startswith(('PhaseTwo.','CharTwo.PhaseTwo.')),f'name in {f} {name}')
                if 'private' in match[1]:
                    internal.setdefault(name,[]).append(f)
                else:
                    require(name not in found, f'repeated public declaration {name} in {f}')
                    found[name]=f
    return found,internal

def generate(names):
    lines=''.join(f'#check @{n}\n#print axioms {n}\n' for n in sorted(names))
    return 'import Verification\n\n/-! Public declarations in the manuscript comparison and supplementary proofs. -/\n'+lines

def names_in(src):
    checks=re.findall(r'^#check @(\S+)\s*$',src.read_text(),re.M)
    prints=re.findall(r'^#print axioms (\S+)\s*$',src.read_text(),re.M)
    require(checks==prints and checks and len(set(prints))==len(prints),f'bad name list {src}')
    return set(prints)

def verify_sources():
    source_layers()
    old,priv=inventory('src/PhaseTwo')
    require(not priv and set(old)<=names_in(Path('audit/Named.lean')),'PhaseTwo name mismatch')
    client,internal=inventory('client/PhaseTwo')
    require(Path('audit/Client.lean').read_text()==generate(client),'client name mismatch')
    return {**old,**client},internal
