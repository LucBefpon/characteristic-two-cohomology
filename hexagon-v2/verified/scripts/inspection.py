"""Cross-check module records, independent proof reachability and Lean's axiom sets."""
import collections
import gzip
import json
import re
from pathlib import Path
from common import ALLOWED, require

def rows(path):
    with path.open(encoding='utf8') as f:
        for line in f:
            require(line.endswith('\n'), 'incomplete line in '+path.name)
            yield line[:-1].split('\t')

def flag(s):
    require(s in {'true','false'},'unrecognized Boolean '+s)
    return s=='true'

def indices(text):
    return tuple(map(int,text.split(','))) if text else ()

def closure(edges, roots):
    reached = set(roots)
    todo = list(reached)
    while todo:
        for p in edges[todo.pop()]:
            if p not in reached:
                reached.add(p)
                todo.append(p)
    return reached

def routes(reverse, root):
    # A shortest dependency path to this axiom from every name that uses it.
    todo=collections.deque([root])
    via={root:None}
    while todo:
        i=todo.popleft()
        for j in reverse[i]:
            if j not in via:
                via[j]=i
                todo.append(j)
    return via

def zipped(src,dst):
    with dst.open('xb') as f, gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=6) as g:
        with src.open('rb') as data:
            while chunk:=data.read(1024*1024):
                g.write(chunk)

def library_scope(fingerprint,external):
    """Distinguish the imported modules from the larger, separately rebuilt cache."""
    reference={p:h for h,p in (s.split('  ',1) for s in
               Path('provenance/external-binaries.sha256').read_text().splitlines())}
    used={}
    toolchain=set()
    for line in fingerprint.splitlines():
        dg,name=line.split('  ',1)
        label,rel=name.split('/',1)
        require(label in ('toolchain','external'),'unknown import origin')
        if label=='external':
            require(rel in reference and rel not in used,'unaccounted external file '+rel)
            used[rel]=dg
        elif rel.endswith('.olean'):
            toolchain.add(rel[:-6].replace('/','.'))
    mods={n[:-6].replace('/','.') for n in used if n.endswith('.olean')}
    direct=set(Path('audit/direct-imports.txt').read_text().splitlines())
    require(direct<=mods and mods.isdisjoint(toolchain) and mods|toolchain==set(external),
            'external import coverage')
    expected={m.replace('.','/')+s for m in mods for s in
              ('.olean','.olean.private','.olean.server','.ir','.ir.sig')}
    require(set(used)<=expected,'unmatched imported file')
    differences=sum(reference[name]!=dg for name,dg in used.items())
    return dict(imported_modules=len(mods),toolchain_modules=len(toolchain),
                reference_modules=sum(n.endswith('.olean') for n in reference),
                recorded_files=len(used),missing_files=len(expected)-len(used),different_files=differences)

def collector(filename, expected):
    modules, checks, done = set(), {}, False
    for row in rows(filename):
        require(not done,'extra output from All')
        if row[0]=='M':
            _,m=row
            require(m in expected and m not in modules,'wrong module in All '+m)
            modules.add(m)
        elif row[0]=='C':
            _,m,proof,unsafe,partial,name,dep=row
            require(m in modules and (m,name) not in checks,'invalid All record '+m+' / '+name)
            axioms=frozenset(dep.split(',')) if dep else frozenset()
            require(axioms<=ALLOWED,'disallowed axioms '+str(axioms))
            checks[m,name]=(flag(proof),flag(unsafe),flag(partial),axioms)
        elif row[0]=='PASS':
            require(modules==expected and len(checks)>0,'incomplete All coverage')
            require(tuple(map(int,row[1:]))==(len(expected),len(checks),sum(v[0] for v in checks.values())),
                    'wrong All totals')
            done=True
        else:
            require(False,'unexpected All output '+str(row)[:200])
    require(done,'missing All summary')
    return checks

def inspect(raw,walk,expected,ev,imports=None):
    checks=collector(raw,expected)
    modules={}
    owners=collections.defaultdict(list)
    module_count=collections.Counter()
    by_name={}
    keys=set()
    names=[]
    definitions=[]
    edges=[]
    additional=[]
    banned=set()
    axioms={}
    done=False
    for row in rows(walk):
        require(not done,'extra Walk output')
        if row[0]=='M':
            _,m,project,n,imps=row
            require(m not in modules and flag(project)==(m in expected),'module mismatch '+m)
            modules[m]=int(n)
            if flag(project) and imports:
                obs=[d for d in imps.split(',') if d and d!='Init']
                require(obs==imports[m],f'import mismatch {m} {obs} vs {imports[m]}')
        elif row[0]=='R':
            _,m,i=row
            require(m in expected and m in modules,'wrong record origin '+m)
            owners[int(i)].append(m)
            module_count[m]+=1
        elif row[0]=='C':
            _,sid,m,knd,unsafe,partial,n,deps,more,components=row
            parts=tuple(json.loads(components))
            require(parts and all(type(p) in (str,int) for p in parts) and parts not in keys,
                    'ambiguous name '+n)
            keys.add(parts)
            i=len(names)
            require(int(sid)==i and m in modules and n not in by_name,'wrong node '+n)
            by_name[n]=i
            names.append(n)
            definitions.append((m,knd))
            edges.append(indices(deps))
            additional.append(indices(more))
            require(knd in {'thm','def','ind','ctor','rec','opaque','quot','axiom'},'unknown kind '+knd)
            u,p=flag(unsafe),flag(partial)
            if u or p:
                banned.add(i)
            if i in owners:
                for origin in owners[i]:
                    obs=checks.get((origin,n))
                    require(obs and obs[:3]==(knd=='thm',u,p),'constant mismatch in '+origin+' / '+n)
                if u or p:
                    require(knd=='def' and ((p and not u and n.endswith('._unsafe_rec')) or
                            (u and not p and n.endswith('.ctorIdx._impl'))),'unexpected nonlogical record '+n)
            else:
                require(m not in expected,'unlisted project declaration '+n)
            if knd=='axiom':
                require(n in ALLOWED and i not in owners,'disallowed axiom '+n)
                axioms[n]=i
        elif row[0]=='PASS':
            require(tuple(map(int,row[1:]))==(len(expected),len(checks),len(owners),len(names)),
                    'wrong Walk totals')
            done=True
        else:
            require(False,'unexpected Walk output '+str(row)[:200])
    require(done and set(owners)==set(range(len(owners))),'missing roots')
    require(all(modules[m]==module_count[m] for m in expected),'missing module or wrong record count')
    require(set(axioms)==ALLOWED,'unexpected union '+str(axioms.keys()))
    for i in banned.intersection(owners):
        parent=by_name.get(names[i].rsplit('.',1)[0])
        require(parent in owners and parent not in banned and definitions[parent][1]=='def'
                and owners[i]==owners[parent], 'missing logical parent of '+names[i])
    logical=set(owners).difference(banned)
    reverse=[[] for _ in names]
    for i,deps in enumerate(edges):
        for d in deps:
            require(0<=d<len(names),'invalid edge at '+names[i])
            reverse[d].append(i)
    direct={ax:routes(reverse,idx) for ax,idx in axioms.items()}
    for i,more in enumerate(additional):
        for d in more:
            require(0<=d<len(names),'invalid extra edge at '+names[i])
            reverse[d].append(i)
    bad=closure(reverse,banned) & logical
    require(not bad,'logical proof refers to nonlogical code '+str([names[i] for i in sorted(bad)[:5]]))
    # Track all paths, including the additional constructor/recursor links.
    paths={ax:routes(reverse,idx) for ax,idx in axioms.items()}
    reported={}
    calculated={}
    diff=[]
    for i in owners:
        n=names[i]
        aset=frozenset(ax for ax,v in paths.items() if i in v)
        for m in owners[i]:
            used=checks[m,n][3]
            require(used<=aset,'reported dependency missing in graph '+n)
            require(used==reported.setdefault(n,used),'inconsistent duplicate '+n)
        calculated[n]=aset
        for ax in sorted(aset-used):
            on_terms=i in direct[ax]
            via=direct[ax] if on_terms else paths[ax]
            chain=[]
            kinds=[]
            j=i
            while j is not None:
                chain.append(names[j])
                kinds.append(definitions[j][1])
                j=via[j]
            require(chain[-1]==ax and len(set(chain))==len(chain),'invalid path')
            diff.append((n,ax,'terms' if on_terms else 'extended',' -> '.join(chain),' '.join(kinds)))
    with (ev/'additional-paths.tsv').open('w') as f:
        print('name','axiom','graph','dependency_path','kinds',sep='\t',file=f)
        for entry in sorted(diff):
            print(*entry,sep='\t',file=f)
    ordinary=sum(g=='terms' and not {'rec','quot'}.intersection(k.split()) for _,_,g,_,k in diff)
    # Check the full recorded graph is reached, and count the logical subgraph separately.
    graph=[d+e for d,e in zip(edges,additional)]
    require(len(closure(graph,owners))==len(names),'unreached graph nodes')
    reached=closure(graph,logical)
    require(not (reached & banned),'nonlogical dependency')
    require(set(axioms.values())<=reached,'logical union')
    out=raw.parent/'constants.tsv'
    with out.open('w') as f:
        print('module','kind','logical','name','collectAxioms','graph_axioms',sep='\t',file=f)
        for (m,n),(*_,a) in sorted(checks.items()):
            i=by_name[n]
            print(m,definitions[i][1],int(i in logical),n,','.join(sorted(a)),
                  ','.join(sorted(calculated[n])),sep='\t',file=f)
    zipped(out,ev/'constants.tsv.gz')
    zipped(walk,ev/'graph.tsv.gz')
    with (ev/'compiler-generated.tsv').open('w') as f:
        print('module','auxiliary','logical_parent',sep='\t',file=f)
        for i in sorted(banned.intersection(owners)):
            print(definitions[i][0],names[i],names[i].rsplit('.',1)[0],sep='\t',file=f)
    with (ev/'coverage.tsv').open('w') as f:
        print('module','records','logical','theorems',sep='\t',file=f)
        count=collections.Counter(m for m,n in checks if by_name[n] in logical)
        proofs=collections.Counter(m for m,n in checks if checks[m,n][0])
        for m in sorted(expected):
            print(m,modules[m],count[m],proofs[m],sep='\t',file=f)
    info=[f'PASS {len(expected)} project modules in {len(modules)} imports.',
          f'PASS {len(checks)} constant records, {len(owners)} distinct names, '
          f'{len(checks)-len(owners)} repeated records checked for identical kernel data.',
          f'PASS {len(logical)} distinct total safe roots, {sum(definitions[i][1]=="thm" for i in logical)} distinct theorem constants.',
          f'PASS {len(owners)-len(logical)} compiler-generated auxiliaries checked for axioms and isolated from all logical dependencies.',
          f'PASS {len(names)} graph nodes, {len(reached)} reachable from logical roots, '
          f'{sum(map(len,edges))} direct edges and {sum(map(len,additional))} extra inductive and recursion links.',
          'PASS every reported axiom also occurs in the graph. Both checks use the same allowlist.',
          f'Graph adds {len(diff)} name/axiom pairs across {len(set(x[0] for x in diff))} names. See additional-paths.tsv.',
          f'{ordinary} additional paths use only type, body and inductive-constructor references, without traversing recursor or quotient-package edges.',
          'PASS axiom union '+', '.join(sorted(axioms))+'. No project axioms.']
    for a in sorted(axioms):
        extra=sum(ax==a for _,ax,*_ in diff)
        info.append(f'{a} reaches {len(logical & paths[a].keys())} logical project names. '
                    f'The full inventory adds {extra} pairs for {a}.')
    (ev/'axioms.log').write_text('\n'.join(info)+'\n')
    print('\n'.join(info),flush=True)
    return reported,set(modules)-expected

def signature_checks(client,log,exact):
    wanted=re.findall(r"^#print axioms (\S+)$",client.read_text(),re.M)
    require(wanted and len(wanted)==len(set(wanted)),f'invalid signature inventory {client}')
    actual={}
    # The pretty printer may wrap a list of axioms over several lines.
    pattern=re.compile(r"^'(.*)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",re.M)
    for match in pattern.finditer(log.read_text()):
        name=match[1]
        require(name not in actual,'duplicate signature '+name)
        deps={s.strip() for s in (match[2] or '').split(',') if s.strip()}
        require(name in exact and deps==exact[name],'axiom mismatch '+name)
        actual[name]=deps
    require(set(wanted)==actual.keys(),f'printed names differ {client}: '+str(sorted(set(wanted)^set(actual))[:5]))
    return set(wanted)
