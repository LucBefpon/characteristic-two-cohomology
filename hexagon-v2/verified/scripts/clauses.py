"""Check correspondence index coverage against Lean's statement dependencies."""
import csv
import re
from pathlib import Path
from collections import deque
from common import require
from inspection import rows
from printed import pages,match_pdf

def index():
    with Path('review/clauses.tsv').open() as f:
        items=list(csv.DictReader(f,delimiter='\t'))
    require(len(items)==len({i['id'] for i in items}) and items,'clause count')
    checked=set()
    for r in items:
        key,span,field,sentence,thm,defs=r.values()
        require(all([key,sentence,thm,defs]) and field in ('field','closed'),'incomplete row '+key)
        require(re.fullmatch(r'[0-9]+(-[0-9]+)?',span),'line span '+key)
        a,b=map(int,span.split('-') if '-' in span else [span,span])
        require(a<=b and a>=126 and b<=1917,'line order '+key)
        checked.update(range(a,b+1))
        expected='field' if key.startswith('A.') or key in ['scope','7.5','D.field'] else 'closed'
        require(field==expected,'field scope '+key)
    for a,b in [(234,253),(256,260),(311,327),(361,365),(367,373),(375,381),(383,387),
                (410,414),(416,427),(432,439),(441,446),(448,448),(1913,1917)]:
        require(set(range(a,b+1))<=checked,f'unindexed line in {a}-{b}')
    proofs=list(dict.fromkeys(r['theorem'] for r in items))
    definitions=list(dict.fromkeys(q for r in items for q in r['definitions'].split()))
    source=Path('audit/Statements.lean').read_text()
    require(source.startswith('import Manuscript\n') and
            re.findall(r'^#check @(\S+)$',source,re.M)==proofs and
            re.findall(r'^#print (\S+)$',source,re.M)==definitions and
            re.findall(r'^#print axioms (\S+)$',source,re.M)==proofs+definitions,
            'statement client differs from the clause table')
    return items,proofs,definitions

def type_paths(f,items,proofs,definitions,main=None):
    origins={}
    edges={}
    done=False
    for row in rows(f):
        require(not done,'extra Types output')
        if row[0]=='T':
            _,module,n,*deps=row
            require((main is None or module in main) and n not in edges,'unexpected type record '+n)
            edges[n]=[d for d in deps if d]
            origins[n]=module
        elif row[0]=='PASS':
            require(tuple(map(int,row[1:]))==(len(proofs),len(edges)),'wrong Types totals')
            done=True
        else:
            require(False,'unknown Types output '+str(row)[:160])
    require(done and list(edges)[:len(proofs)]==proofs,'missing statement root')
    via={}
    for root in proofs:
        parents={root:None}
        todo=deque([root])
        while todo:
            n=todo.popleft()
            for d in edges[n]:
                if d not in parents:
                    parents[d]=n
                    todo.append(d)
        via[root]=parents
    aggregate='PhaseTwo.Manuscript.main'
    require(aggregate==proofs[0] and set(definitions)<=via[aggregate].keys(),
            'indexed definition missing from aggregate type '+
            str(sorted(set(definitions)-via[aggregate].keys())))
    def path_from(root,q):
        parts=[]
        while q:
            parts.append(q)
            q=via[root][q]
        return ' -> '.join(reversed(parts))
    result=['id\ttex_lines\ttheorem\tdefinition\tmodule\tstatement_path\tmain_path\n']
    missing=[]
    for r in items:
        root=r['theorem']
        for q in r['definitions'].split():
            if q not in via[root]:
                missing.append((r['id'],q))
                continue
            result.append('\t'.join([r['id'],r['tex_lines'],root,q,origins[q],
                                     path_from(root,q),path_from(aggregate,q)])+'\n')
    require(not missing,'no definition path in the specified theorem '+str(missing))
    return ''.join(result),len(edges)


def numbered():
    """Verify the coverage and names of the printed-statement index."""
    with Path('review/numbered.tsv').open() as f:
        data=list(csv.DictReader(f,delimiter='\t'))
    expected=[f'{s}.{i}' for s,k in enumerate([1,2,5,3,3,3,6,9,8,5,9,6],1)
              for i in range(1,k+1)]
    expected[1:1]=list('ABCD')
    require([r['number'] for r in data]==expected,'numbered statement inventory')
    require(len({r['tex_label'] for r in data})==len(expected),'duplicate TeX label')
    proofs={}
    prev=0
    for r in data:
        num,kind,label,span,digest,names,modules=r.values()
        a,b=map(int,span.split('-'))
        require(prev<a<=b and re.fullmatch(r'[0-9a-f]{64}',digest),'statement index at '+num)
        prev=b
        require(label and kind in ['Theorem','Example','Lemma','Proposition','Corollary'],
                'kind or label at '+num)
        names,modules=names.split(),modules.split()
        require(len(names)==len(set(names))==len(modules)>0,'empty or duplicate anchors at '+num)
        for n,m in zip(names,modules):
            require(proofs.setdefault(n,m)==m,'inconsistent owner at '+n)
    client=Path('audit/Numbered.lean').read_text()
    require(client.startswith('import Verification\n') and
            re.findall(r'^#check @(\S+)$',client,re.M)==list(proofs) and
            re.findall(r'^#print axioms (\S+)$',client,re.M)==list(proofs),
            'numbered audit mismatch')
    pages(data)
    return data,proofs

def additional():
    """Inspect selected unnumbered assertions separately from the printed environments."""
    with Path('review/additional.tsv').open() as f:
        data=list(csv.DictReader(f,delimiter='\t'))
    require(data and len(data)==len({r['tex_lines'] for r in data}),'additional assertion inventory')
    anchors={}
    for row in data:
        span,digest,topic,names,modules=row.values()
        a,b=map(int,span.split('-'))
        require(0<a<=b and topic and re.fullmatch(r'[0-9a-f]{64}',digest),
                'invalid passage '+span)
        names,modules=names.split(),modules.split()
        require(len(names)==len(set(names))==len(modules)>0,'unequal additional anchors at '+span)
        for n,m in zip(names,modules):
            require(anchors.setdefault(n,m)==m,'inconsistent owner at '+span)
    audit=Path('audit/Additional.lean').read_text()
    require(audit.startswith('import Verification\n') and
            re.findall(r'^#check @(\S+)$',audit,re.M)==list(anchors) and
            re.findall(r'^#print axioms (\S+)$',audit,re.M)==list(anchors),
            'additional audit mismatch')
    return data,anchors

def match_tex(path):
    """Optionally check an author's exact copy of the TeX. No TeX execution."""
    import hashlib
    data,proofs=numbered()
    sources={p:h for h,p in (line.split() for line in
                             Path('provenance/manuscript.sha256').read_text().splitlines())}
    raw=path.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==sources['cohomology.tex'],'wrong manuscript revision')
    tex=raw.decode('utf-8')
    blocks=list(re.finditer(r'\\begin\{(mainthm|example|corollary|theorem|proposition|lemma)\}(.*?)\\end\{\1\}',
                            tex,re.S))
    require(len(blocks)==len(data),'wrong environment count')
    for r,s in zip(data,blocks):
        key=r['number']
        a,b=[tex[:pos].count('\n')+1 for pos in s.span()]
        labels=re.findall(r'\\label\{([^}]+)\}',s[2])
        require((s[1]=='mainthm')==(key in list('ABCD')) and
                s[1].replace('mainthm','theorem').title()==r['kind'] and
                labels and labels[0]==r['tex_label'] and f'{a}-{b}'==r['tex_lines'] and
                hashlib.sha256(s[0].encode()).hexdigest()==r['block_sha256'],
                'TeX difference at '+key)
    extra,anchors=additional()
    lines=raw.splitlines(keepends=True)
    for row in extra:
        a,b=map(int,row['tex_lines'].split('-'))
        require(b<=len(lines) and hashlib.sha256(b''.join(lines[a-1:b])).hexdigest()==row['excerpt_sha256'],
                'TeX difference at '+row['tex_lines'])
    print(f'PASS {len(extra)} additional passages, {len(anchors)} theorem anchors.')
    print(f'PASS manuscript hash, {len(data)} environments, spans and labels, {len(proofs)} indexed theorems.')

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description='Check the statement indexes and optionally the source manuscript.')
    p.add_argument('--manuscript',type=Path,help='the exact v2 cohomology.tex')
    p.add_argument('--pdf',type=Path,help='the exact v2 cohomology.pdf')
    args=p.parse_args()
    items,proofs,definitions=index()
    data,anchors=numbered()
    extra,entries=additional()
    print(f'PASS {len(items)} clause rows, {len(data)} printed statements, {len(anchors)} theorem anchors.')
    print(f'PASS {len(extra)} unnumbered selections and {len(entries)} theorem anchors.')
    if args.manuscript:
        match_tex(args.manuscript)
    if args.pdf:
        match_pdf(args.pdf,data)

