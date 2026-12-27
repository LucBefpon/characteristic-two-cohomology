"""Inventory of the exact declaration stream read by the external type checkers."""
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import re
from common import ALLOWED, TOOLCHAIN, require
from clauses import index

CHECKERS=['nanoda_bin','leanchecker','leanchecker-paranoid','lean4lean']
KINDS={'types':'ind','ctors':'ctor','recs':'rec','def':'def','thm':'thm',
       'opaque':'opaque','quot':'quot','axiom':'axiom'}

def endpoints():
    cfg=json.loads(Path('audit/nanoda.json').read_text())
    roots=index()[1]
    require(set(cfg['permitted_axioms'])==ALLOWED and cfg['unpermitted_axiom_hard_error'] is True
            and cfg['unsafe_permit_all_axioms'] is False and cfg['use_stdin'] is True
            and cfg['unknown_pp_declar_hard_error'] is True and cfg['num_threads']==1
            and roots==cfg['pp_declars'],'independent checker configuration')
    return roots

def logical(audit):
    seeds={}
    with gzip.open(audit/'constants.tsv.gz','rt') as f:
        for row in csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE):
            if row['logical']=='1':
                n,k=row['name'],row['kind']
                require(seeds.setdefault(n,k)==k,'duplicate logical kind '+n)
    require(all(seeds.get(t)=='thm' for t in endpoints()),'expected theorems absent')
    return seeds

def seed_map(path,audit):
    kinds=logical(audit)
    seen=set()
    table={}
    with path.open() as f:
        for row in csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE):
            n=row['name']
            key=tuple(json.loads(row['components']))
            require(key and all(type(k) in (str,int) for k in key),'bad name parts '+n)
            require(n in kinds and n not in seen and key not in table,'unknown or repeated seed '+n)
            seen.add(n)
            table[key]=(n,kinds[n])
    require(seen==set(kinds),'incorrect seed coverage')
    require(all(table.get(tuple(n.split('.')))==(n,'thm') for n in endpoints()),'endpoint spelling')
    return table

def check_summary(report,seeds):
    meta=report['metadata']
    require(meta['lean']==dict(githash=TOOLCHAIN,version='4.36.0')
            and meta['format']['version']=='3.1.0','wrong exporter metadata')
    count=report['by_kind']
    require(count.get('quot')==4 and count.get('axiom')==len(ALLOWED)
            and set(report['axioms'])==ALLOWED,'incorrect axiom or quotient counts')
    required=Counter(k for n,k in seeds.values())
    require(set(count)<=set(KINDS.values()) and all(count[k]>=v for k,v in required.items())
            and report['roots']==dict(required),'wrong counts by kind')
    require(report['constants']==sum(count.values()) and
            report['blocks']==report['constants']-count['ind']-count['ctor']-count['rec']
                +report['inductive_blocks'],'wrong block count')
    require(report['endpoints']==endpoints(),'wrong printed endpoints')

def scan(path,seeds):
    # Distinguish e.g. string and numeric components of constructor or theorem names.
    # Check bodies in the seed and library inventory. The actual validators consume
    # the original file with expressions and universe levels included.
    names=[()]
    decls=set()
    axioms=set()
    seen=set()
    count=Counter()
    blocks=groups=0
    meta=None

    def declaration(raw,item):
        k=KINDS[raw]
        i=item['name']
        require(type(i) is int and 0<i<len(names) and i not in decls,'declaration index')
        decls.add(i)
        key=names[i]
        require('type' in item and item.get('safety','safe')=='safe' and not item.get('isUnsafe'),
                'invalid declaration '+str(key))
        if k in ('def','thm','opaque'):
            require('value' in item,'absent body '+str(key))
        if k=='axiom':
            name='.'.join(key)
            require(name in ALLOWED,'unapproved exported axiom '+name)
            axioms.add(name)
        if key in seeds:
            require(key not in seen and seeds[key][1]==k,'export kind or ambiguity '+str(key))
            seen.add(key)
        count[k]+=1

    with path.open('rb') as stream:
        for line in stream:
            if b'"ie":' in line or b'"il":' in line:
                continue
            obj=json.loads(line)
            if 'in' in obj:
                require(obj['in']==len(names),'nonsequential name index')
                entry=obj.get('str') or obj['num']
                part=entry['str'] if 'str' in entry else entry['i']
                names.append((*names[entry['pre']],part))
                continue
            require(len(obj)==1,'unexpected top-level record')
            kind,item=next(iter(obj.items()))
            if kind=='meta':
                require(meta is None,'repeated export header')
                meta=item
                continue
            blocks+=1
            if kind=='inductive':
                groups+=1
                for k in ('types','ctors','recs'):
                    for ent in item[k]:
                        declaration(k,ent)
            else:
                require(kind in ('def','thm','opaque','quot','axiom'),'unknown export record '+kind)
                declaration(kind,item)
    require(seen==set(seeds),'missing export roots '+str(list(set(seeds)-seen)[:4]))
    report={'metadata':meta,'by_kind':dict(count),'constants':sum(count.values()),'blocks':blocks,
            'roots':dict(Counter(k for n,k in seeds.values())),'inductive_blocks':groups,
            'axioms':sorted(axioms),'endpoints':endpoints()}
    check_summary(report,seeds)
    return report

def success(checker,report,log,errors):
    msg=log.read_text()+('\n'+errors.read_text() if errors.exists() else '')
    if checker=='nanoda_bin':
        require(f"Checked {report['constants']} declarations with no errors" in msg,'Nanoda count')
        for n in endpoints():
            require(re.search(r'(?m)^theorem '+re.escape(n)+r'(?=\s|\.\{)',msg),'Nanoda omitted '+n)
    elif checker=='lean4lean':
        # The four Quot records form one primitive package.
        count=re.search(r'checked (\d+) declarations',msg)
        require(count is not None and int(count[1])==report['blocks']-3,'Lean4Lean count')
    else:
        require(checker in CHECKERS and 'kernel accepts the solution' in msg,'missing '+checker+' result')
