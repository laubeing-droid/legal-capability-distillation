"""Check a pinned snapshot. Fetch only after managed network access is active."""
from argparse import ArgumentParser
import hashlib
import json
import os
from pathlib import Path
import sys
import time
import urllib.parse
import urllib.request
from capture import SPEC, check_assets

HOSTS = {'huggingface.co','cas-bridge.xethub.hf.co'}


def allowed(url):
    u = urllib.parse.urlparse(url)
    if u.scheme!='https' or u.netloc not in HOSTS:
        raise ValueError('unapproved model file host')
    return url


class OfficialOnly(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return super().redirect_request(req,fp,code,msg,headers,allowed(newurl))


def urls():
    return {k:allowed('https://huggingface.co/'+SPEC['repo']+'/resolve/'+SPEC['sha']+'/'+k)
            for k in SPEC['files']}


def download(dest):
    # Anonymous public GET only. No Hub credentials, dynamic code or case inputs.
    if dest.is_relative_to(Path(__file__).resolve().parents[1]):
        raise ValueError('use a private location outside Git')
    os.umask(0o077)
    dest.mkdir(mode=0o700,parents=True,exist_ok=True)
    opener = urllib.request.build_opener(OfficialOnly)
    home = urls()
    receipts = []
    for name,status in sorted(check_assets(dest).items(),key=lambda row:SPEC['files'][row[0]]['bytes']):
        if status=='verified':
            continue
        target = dest/name
        if status!='missing' or target.is_symlink():
            raise ValueError('refusing to overwrite local asset '+name)
        partial = dest/(name+'.partial.'+str(time.time_ns()))
        spec = SPEC['files'][name]
        h = hashlib.sha256()
        count = 0
        started = time.monotonic()
        try:
            with opener.open(home[name],timeout=120) as response,partial.open('xb') as stream:
                allowed(response.geturl())
                if response.status!=200:
                    raise ValueError('incomplete response')
                while block:=response.read(1024**2):
                    count += len(block)
                    if count>spec['bytes']:
                        raise ValueError('size exceeded')
                    stream.write(block)
                    h.update(block)
        except Exception as exc:
            # Never print a signed URL or request headers.
            raise RuntimeError('official GET failed for %s (%s, %s)' %
                               (name,type(exc).__name__,getattr(exc,'code','transport'))) from None
        if count!=spec['bytes'] or h.hexdigest()!=spec['sha256']:
            raise ValueError('unverified download preserved separately '+name)
        if target.exists() or target.is_symlink():
            raise ValueError('destination changed')
        partial.rename(target)
        receipts.append(dict(name=name,sha256=h.hexdigest(),bytes=count,s=time.monotonic()-started))
    with (dest/('verified-'+str(time.time_ns())+'.json')).open('x') as f:
        json.dump(dict(repo=SPEC['repo'],revision=SPEC['sha'],fetched=receipts),f)


if __name__=='__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('snapshot',type=Path)
    cli.add_argument('--download',action='store_true')
    args = cli.parse_args()
    if args.download:
        download(args.snapshot.resolve())
    report = check_assets(args.snapshot)
    print(json.dumps(report,sort_keys=True))
    sys.exit(0 if set(report.values())=={'verified'} else 2)
