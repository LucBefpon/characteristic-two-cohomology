"""Render a human-readable index linking the manuscript tables to the actual Lean transcripts."""
from pathlib import Path
import re
import sys
from clauses import index,numbered,additional
from common import require
from printed import pages

def locations(folder,log,names):
    text=(folder/(log+'.log')).read_text()
    pattern=re.compile(r"^'(.*)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",re.M)
    entries={}
    start=0
    for hit in pattern.finditer(text):
        name=hit[1]
        first=start
        while first<hit.start() and text[first].isspace():
            first+=1
        require(name in text[first:hit.start()].split('\n',1)[0] and name not in entries,
                'cannot locate printed declaration '+name)
        entries[name]=text.count('\n',0,first)+1
        start=hit.end()
    require(not text[start:].strip() and list(entries)==list(names),'printed order in '+log)
    def link(name):
        return f'[`{name.split(".")[-1]}`](../verification/audit/{log}.log#L{entries[name]})'
    return link

def render(folder):
    clauses,roots,definitions=index()
    blocks,owners=numbered()
    locations_pdf=pages(blocks)
    extra,more=additional()
    main=locations(folder,'Statements',roots+definitions)
    article=locations(folder,'Numbered',owners)
    selected=locations(folder,'Additional',more)
    text=['# Printed statements and elaborated Lean declarations','',
          'Use the links to inspect the types, definitions and axiom reports in the actual build. '
          'Link labels use the last component of each Lean name. '
          'Read [the assessment and its limits](README.md) alongside this index. '
          'The line numbers are from the [identified TeX revision](../provenance/manuscript.sha256).','',
          '## A–D, Corollary 7.5 and refinements','',
          'Both field scopes have characteristic two. “Any” includes imperfect fields. '
          '“Closed” means algebraically closed. Each row links to a theorem type and selected definitions. '
          'The [statement paths](../verification/audit/type-paths.tsv) show how each definition occurs '
          'in that statement and in the combined theorem.','',
          '| TeX | Field | Clause | Theorem | Definitions |',
          '| --- | --- | --- | --- | --- |']
    for r in clauses:
        scope='Any' if r['field_scope']=='field' else 'Closed'
        links=' '.join(map(main,r['definitions'].split()))
        text.append(f"| {r['tex_lines']} | {scope} | {r['assertion']} | {main(r['theorem'])} | {links} |")
    def pairs(r,lookup,table):
        names=r['theorems'].split()
        related=[]
        for n in names:
            module=table[n]
            base='client' if module.startswith('PhaseTwo.Manuscript') else 'src'
            path=base+'/'+module.replace('.','/')+'.lean'
            require(Path(path).is_file(),'missing source '+path)
            related.append(lookup(n)+' ([source](../'+path+'))')
        return ', '.join(related)
    text.extend(['','## The 64 printed statements','',
                 'These are entry points for inspection. Several statements use additional lemmas identified '
                 'in the [section reviews](README.md).','',
                 '| Number | PDF page | TeX | Kind | Theorems and source files |','| --- | --- | --- | --- | --- |'])
    for r in blocks:
        text.append(f"| {r['number']} | {locations_pdf[r['number']]} | {r['tex_lines']} | {r['kind']} | {pairs(r,article,owners)} |")
    text.extend(['','## Selected unnumbered passages','',
                 '| TeX | Topic | Theorems and source files |','| --- | --- | --- |'])
    for r in extra:
        text.append(f"| {r['tex_lines']} | {r['topic']} | {pairs(r,selected,more)} |")
    return '\n'.join(text)+'\n'

if __name__=='__main__':
    sys.stdout.write(render(Path('verification/audit')))
