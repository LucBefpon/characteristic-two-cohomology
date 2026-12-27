#!/usr/bin/env python3
"""Repack the exact distribution listed in SHA256SUMS, ignoring all build directories."""
import argparse
import gzip
import hashlib
import io
from pathlib import Path
import re
import tarfile
from common import ROOT,require,sha

PREFIX='hexagon-2612.04230v2-lean'

def distributed(root):
    sums=root/'SHA256SUMS'
    require(sums.is_file() and not sums.is_symlink(),'missing distribution manifest')
    listed={}
    for line in sums.read_text(encoding='utf8').splitlines():
        dg,name=line.split('  ',1)
        path=Path(name)
        require(re.fullmatch(r'[a-f0-9]{64}',dg) and path.as_posix()==name and
                not path.is_absolute() and all(p and not p.startswith('.') for p in path.parts) and
                name not in listed and name!='SHA256SUMS','distribution path '+name)
        listed[name]=dg
    require(list(listed)==sorted(listed) and 'verify.sh' in listed and 'verification/FILES.sha256' in listed,
            'unordered or incomplete release manifest')
    listed['SHA256SUMS']=sha(sums)
    for name,dg in sorted(listed.items()):
        src=root/name
        require(src.is_file() and src.resolve()==src and src.is_relative_to(root),'missing file or symlink '+name)
        data=src.read_bytes()
        require(hashlib.sha256(data).hexdigest()==dg,'changed file '+name)
        yield name,data

def archive(root,output):
    # The tar has relative POSIX paths, a fixed top directory and a single executable.
    # No timestamps, checkout metadata, platform attributes or user names are copied.
    sidecar=output.with_suffix(output.suffix+'.sha256')
    require(not output.exists() and not sidecar.exists(),'choose a new archive and digest path')
    n=0
    with output.open('xb') as raw, gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0,compresslevel=6) as gz:
        with tarfile.open(fileobj=gz,mode='w|',format=tarfile.PAX_FORMAT) as tape:
            for name,data in distributed(root):
                info=tarfile.TarInfo(PREFIX+'/'+name)
                info.size=len(data)
                info.mode=0o755 if name=='verify.sh' else 0o644
                info.mtime=info.uid=info.gid=0
                info.uname=info.gname=''
                tape.addfile(info,io.BytesIO(data))
                n+=1
    digest=sha(output)
    with sidecar.open('x') as f:
        print(digest+'  '+output.name,file=f)
    print(f'PASS {n} regular files, {output.stat().st_size} bytes, SHA-256 {digest}')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path,help='new .tar.gz file')
    args=p.parse_args()
    require(args.output.name.endswith('.tar.gz') and not any(c in args.output.name for c in '\r\n\\'),
            'choose a simple .tar.gz filename')
    archive(ROOT,args.output.absolute())
