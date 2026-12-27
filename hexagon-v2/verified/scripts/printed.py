"""Follow named destinations in the exact reference PDF. This is a fixed-edition check, not a PDF reader."""
from pathlib import Path
from decimal import Decimal
import csv
import hashlib
import re
import zlib
from common import require

LOCATIONS=Path('provenance/printed.tsv')

def key(n):
    return 'mainthm.'+str(ord(n)-64) if n in ['A','B','C','D'] else 'theorem.'+n

def pages(rows):
    with LOCATIONS.open(newline='') as f:
        entries=list(csv.DictReader(f,delimiter='\t'))
    require(len(entries)==len(rows),'printed index size')
    page={}
    previous=(0,Decimal(0))
    for r,row in zip(entries,rows,strict=True):
        n=row['number']
        pos=(int(r['pdf_page']),-Decimal(r['height_pt']))
        require(r['number']==n and r['kind']==row['kind'] and r['destination']==key(n)
                and 1<=pos[0]<=59 and -792<pos[1]<0 and previous<pos,'printed index at '+n)
        page[n]=pos[0]
        previous=pos
    return page

def extract(path,rows):
    # Parse no bytes until the reference hash matches. The patterns and
    # object-stream layout are specific to this edition's PDF generator.
    raw=path.read_bytes()
    ref=[dg for dg,n in (s.split() for s in Path('provenance/manuscript.sha256').read_text().splitlines())
         if n=='cohomology.pdf']
    require([hashlib.sha256(raw).hexdigest()]==ref,'wrong reference PDF')
    objects={}
    def add(n,b):
        require(n not in objects,'duplicate PDF object')
        objects[n]=b
    for match in re.finditer(rb'(?ms)^(\d+) 0 obj\s*(.*?)\s*endobj',raw):
        data=match[2]
        add(int(match[1]),data)
        if b'/Type /ObjStm' in data[:96]:
            first=int(re.search(rb'/First (\d+)',data)[1])
            stream=zlib.decompress(data.split(b'stream\n',1)[1])
            header=list(map(int,stream[:first].split()))
            require(len(header)==2*int(re.search(rb'/N (\d+)',data)[1]),'object stream header')
            for i in range(0,len(header),2):
                end=first+header[i+3] if i+3<len(header) else len(stream)
                add(header[i],stream[first+header[i+1]:end].strip())
    catalog,=[s for s in objects.values() if b'/Type /Catalog' in s[:256]]
    def field(data,name):
        return objects[int(re.search(b'/'+name+rb' (\d+) 0 R',data)[1])]
    def kids(data):
        return [int(n) for n in re.findall(rb'(\d+) 0 R',re.search(rb'/Kids \[(.*?)\]',data)[1])]
    order=[]
    def visit(data):
        start=len(order)
        for i in kids(data):
            if b'/Type /Pages' in objects[i]:
                visit(objects[i])
            else:
                require(b'/Type /Page ' in objects[i],'non-page child')
                order.append(i)
        require(len(order)-start==int(re.search(rb'/Count (\d+)',data)[1]),'page count')
    visit(field(catalog,b'Pages'))
    require(len(set(order))==len(order)==59,'wrong reference pagination')
    destinations={}
    def names(data):
        if b'/Kids [' in data:
            for i in kids(data):
                names(objects[i])
            return
        for name,obj in re.findall(rb'\(((?:mainthm|theorem|page)\.[0-9.]+)\) (\d+) 0 R',data):
            token=name.decode()
            require(token not in destinations,'duplicate destination '+token)
            dst=re.search(rb'/D \[ (\d+) 0 R /XYZ [0-9.]+ ([0-9.]+) null',objects[int(obj)])
            destinations[token]=(order.index(int(dst[1]))+1,dst[2].decode())
    names(field(field(catalog,b'Names'),b'Dests'))
    require(len(destinations)==len(order)+len(rows) and
            all(destinations['page.'+str(i)][0]==i for i in range(1,len(order)+1)),
            'mismatch of printed destinations and physical PDF pages')
    text=['number\tkind\tpdf_page\theight_pt\tdestination']
    for r in rows:
        k=key(r['number'])
        page,height=destinations[k]
        text.append('\t'.join([r['number'],r['kind'],str(page),height,k]))
    return '\n'.join(text)+'\n'

def match_pdf(path,rows):
    require(extract(path,rows)==LOCATIONS.read_text(),'different PDF destination index')
    print(f'PASS PDF hash, 59 pages, {len(pages(rows))} statement destinations in order.')
