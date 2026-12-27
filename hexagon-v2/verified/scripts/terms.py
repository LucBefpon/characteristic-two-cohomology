"""Recover literal dependency edges from Lean's exported expressions.

This pass is deliberately separate from the native environment walker.
It has no access to an environment or to the stored axiom summaries.
A compact binary DAG retains only the ordered unions of constant references.
Reading the expression DAG does not type-check it. The four subsequent
checks consume the full original stream, including the proofs and levels.
"""
from array import array
from collections import Counter
from hashlib import sha256
from itertools import chain
from pathlib import Path
import csv
import gzip
import json
from common import ALLOWED,require

# Expression indices are zero-based. Zero as a *tree value* denotes no
# references. A positive value is a name index. A negative value refers
# to two child tree values stored in the flat node array.
class References:
    def __init__(self):
        self.roots=array('i')
        self.nodes=array('i')
        self.forms=Counter()

    def join(self,a,b):
        if not a or a==b:
            return b
        if not b:
            return a
        i=~len(self.nodes)
        self.nodes.append(a)
        self.nodes.append(b)
        return i

    def add(self,expr):
        roots=self.roots
        if expr.pop('ie')!=len(roots) or len(expr)!=1:
            raise ValueError('expression index or format')
        key,val=next(iter(expr.items()))
        self.forms[key]+=1
        if key=='app':
            x=self.join(roots[val['fn']],roots[val['arg']])
        elif key=='const':
            x=val['name']
            if x<=0:
                raise ValueError('constant name')
        elif key in ('lam','forallE'):
            x=self.join(roots[val['type']],roots[val['body']])
        elif key=='letE':
            x=self.join(self.join(roots[val['type']],roots[val['value']]),roots[val['body']])
        elif key=='proj':
            if val['typeName']<=0:
                raise ValueError('projection name')
            x=self.join(val['typeName'],roots[val['struct']])
        elif key=='mdata':
            x=roots[val['expr']]
        elif key in ('sort','bvar','natVal','strVal'):
            x=0
        else:
            raise ValueError('unexpected expression '+key)
        roots.append(x)

    def deps(self,terms):
        result=set()
        nodes=self.nodes
        todo=[self.roots[t] for t in terms]
        seen=set()
        while todo:
            x=todo.pop()
            if x>0:
                result.add(x)
            elif x<0 and x not in seen:
                seen.add(x)
                todo.append(nodes[~x])
                todo.append(nodes[~x+1])
        return result

class Stream:
    def __init__(self):
        self.names=[()]
        self.records={}
        self.forms={}
        self.levels=0
        self.bytes=0
        self.digest=None

    def read(self,path):
        h=sha256()
        refs=References()
        records=self.records
        names=self.names
        quot=[]
        def add(kind,item,terms,extra=()):
            n=item['name']
            require(n>0 and n<len(names) and n not in records,'invalid declaration number')
            records[n]=(kind,array('I',sorted(terms)),tuple(sorted(set(extra))))
        with Path(path).open('rb') as f:
            for line in f:
                h.update(line)
                self.bytes+=len(line)
                obj=json.loads(line)
                if 'ie' in obj:
                    refs.add(obj)
                elif 'in' in obj:
                    require(obj['in']==len(names),'nonsequential name')
                    field=obj.get('str') or obj['num']
                    segment=field['str'] if 'str' in field else field['i']
                    require(0<=field['pre']<len(names) and type(segment) in (int,str),'name format')
                    names.append(names[field['pre']]+(segment,))
                elif 'il' in obj:
                    self.levels+=1
                elif 'meta' in obj:
                    continue
                elif 'inductive' in obj:
                    package=obj['inductive']
                    recs=[r['name'] for r in package['recs']]
                    for d in package['types']:
                        add('ind',d,refs.deps([d['type']]).union(d['ctors']),d['all']+recs)
                    for d in package['ctors']:
                        # Lean ConstantInfo.getUsedConstantsAsSet includes a
                        # constructor's own name in addition to its type.
                        add('ctor',d,refs.deps([d['type']])|{d['name']},[d['induct']])
                    for d in package['recs']:
                        rules=d['rules']
                        extra=refs.deps([r['rhs'] for r in rules])
                        extra.update(r['ctor'] for r in rules)
                        add('rec',d,refs.deps([d['type']]).union(d['all']),extra)
                else:
                    [(kind,d)]=obj.items()
                    if kind in ('def','opaque','thm'):
                        add(kind,d,refs.deps([d['type'],d['value']]))
                    elif kind=='axiom':
                        add(kind,d,refs.deps([d['type']]))
                    elif kind=='quot':
                        add(kind,d,refs.deps([d['type']]))
                        quot.append(d['name'])
                    else:
                        raise ValueError('unexpected declaration '+kind)
        self.forms=dict(refs.forms)
        del refs
        for i in quot:
            records[i]=(*records[i][:2],tuple(sorted(quot)))
        self.digest=h.hexdigest()
        return self

    def propagate(self,allowed):
        # Mark each axiom and propagate to every reachable dependent.
        # Unions are idempotent, including across mutual blocks.
        reverse={i:array('I') for i in self.records}
        starts={}
        for i,(kind,direct,extra) in self.records.items():
            if kind=='axiom':
                starts[self.names[i]]=i
            for j in chain(direct,extra):
                if j not in reverse:
                    raise ValueError('unresolved name '+repr(self.names[j]))
                reverse[j].append(i)
        require(set(starts)=={tuple(n.split('.')) for n in allowed},'export axiom set differs')
        masks=bytearray(len(self.names))
        for b,n in enumerate(sorted(allowed)):
            bit=1<<b
            start=starts[tuple(n.split('.'))]
            masks[start]|=bit
            work=[start]
            while work:
                for j in reverse[work.pop()]:
                    if not masks[j]&bit:
                        masks[j]|=bit
                        work.append(j)
        return masks

def mask(s):
    a=set(s.split(',')) if s else set()
    require(a<=ALLOWED,'unknown axiom '+s)
    return sum(1<<i for i,n in enumerate(sorted(ALLOWED)) if n in a)

def actual_name(header):
    return tuple(json.loads(header))

def numbers(cell):
    return array('I',map(int,cell.split(','))) if cell else array('I')

class Comparison:
    def __init__(self,audit,seeds):
        # Load an independent snapshot of the native walk. Raw names are
        # compared by component and never reconstructed by splitting dots.
        self.ids={}
        self.rows=[]
        self.names=[]
        with gzip.open(audit/'graph.tsv.gz','rt',encoding='utf-8') as f:
            for text in f:
                if not text.startswith('C\t'):
                    continue
                _,i,_,k,_,_,n,d,e,raw=text.rstrip('\n').split('\t')
                key=actual_name(raw)
                require(int(i)==len(self.rows) and key not in self.ids,'duplicate graph id or name')
                self.ids[key]=int(i)
                self.names.append(key)
                self.rows.append((n,k,numbers(d),numbers(e)))
        self.root_masks={}
        with gzip.open(audit/'constants.tsv.gz','rt',encoding='utf-8') as f:
            for row in csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE):
                if row['logical']=='1':
                    self.root_masks[row['name']]=mask(row['graph_axioms'])
        require({v[0] for v in seeds.values()}==self.root_masks.keys(),'root set mismatch')
        self.roots=set()
        for key,(name,kind) in seeds.items():
            i=self.ids[key]
            require(self.rows[i][:2]==(name,kind),'root name or declaration mismatch at '+name)
            self.roots.add(i)
        self.expected=self.roots.copy()
        work=list(self.expected)
        while work:
            _,_,d,e=self.rows[work.pop()]
            for j in chain(d,e):
                if j not in self.expected:
                    work.append(j)
                    self.expected.add(j)

    def summary(self):
        h=sha256()
        terms=extra=0
        for i in sorted(self.expected):
            name,kind,d,e=self.rows[i]
            terms+=len(d)
            extra+=len(e)
            # Include the structured name, both edge sets, and each
            # logical root's axiom bitmask in canonical graph order.
            record=[i,self.names[i],kind,sorted(d),sorted(e),self.root_masks.get(name)]
            h.update((json.dumps(record,ensure_ascii=True,separators=(',',':'))+'\n').encode())
        return dict(sha256=h.hexdigest(),declarations=len(self.expected),
                    term_edges=terms,package_edges=extra,logical_roots=len(self.roots),
                    axiom_counts={n:sum(bool(m&(1<<i)) for m in self.root_masks.values())
                                  for i,n in enumerate(sorted(ALLOWED))})

    def compare(self,raw):
        masks=raw.propagate(ALLOWED)
        shared=set()
        export_id={raw.names[i]:i for i in raw.records}
        require(len(export_id)==len(raw.records),'duplicate exported name')
        to_graph={i:self.ids.get(raw.names[i]) for i in raw.records}
        export_reached={export_id[self.names[i]] for i in self.roots}
        work=list(export_reached)
        while work:
            i=work.pop()
            kind,d,e=raw.records[i]
            j=to_graph[i]
            if j is None:
                raise ValueError('export dependency absent from native walk '+repr(raw.names[i]))
            name,k,terms,additional=self.rows[j]
            require(kind==k,'export kind '+name)
            if j in self.roots:
                require(self.root_masks[name]==masks[i],'independent axiom propagation '+name)
            for source,expected,label in ((d,terms,'term'),(e,additional,'package')):
                found=set()
                for child in source:
                    found.add(to_graph[child])
                    if child not in export_reached:
                        work.append(child)
                        export_reached.add(child)
                if found!=set(expected):
                    raise ValueError(f'{label} edges at {name}: export-only {found-set(expected)}, '
                                     f'native-only {set(expected)-found}')
            shared.add(j)
        require(shared==self.expected,'different native and exported logical closures')
        return self.summary()

def checked(stream,audit,seeds,inventory,digest):
    raw=Stream().read(stream)
    require(raw.digest==digest and len(raw.records)==inventory['constants'],'stream changed')
    table=Comparison(audit,seeds)
    matched=table.compare(raw)
    return dict(export_sha256=digest,export_bytes=raw.bytes,export_constants=len(raw.records),
                expression_kinds=raw.forms,levels=raw.levels,comparison=matched)

def check_record(audit,seeds,inventory,metadata,stats):
    require(stats['export_sha256']==metadata['stdout_sha256']
            and stats['export_bytes']==metadata['stdout_bytes']
            and stats['export_constants']==inventory['constants'],'term comparison stream')
    require(stats['comparison']==Comparison(audit,seeds).summary(),'term comparison graph')
    require(stats['levels']>0 and stats['expression_kinds']['const']>0 and
            all(isinstance(v,int) and v>0 for v in stats['expression_kinds'].values()),
            'term comparison expression counts')

