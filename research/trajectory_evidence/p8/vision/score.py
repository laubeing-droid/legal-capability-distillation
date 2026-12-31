"""Scorer, run in isolation after both raw outputs have been locked."""
import json, math, sys
import numpy as np
from PIL import Image
from pathlib import Path

def decode(r):
    pool=[]
    for i,(a,b,x,y,w,h) in enumerate(r.astype(np.float64)):
        if a>=b and w>0 and h>0 and w*h<=.25:
            pool.append((i,a-b,[(x-w/2)*640,(y-h/2)*640,(x+w/2)*640,(y+h/2)*640]))
    pool.sort(key=lambda row:-row[1])
    keep=[]; removed=[]
    for i,_,(x,y,w,h) in pool:
        for j,(l,t,u,v) in keep:
            cross=max(0,min(w,u)-max(x,l))*max(0,min(h,v)-max(y,t))
            if 3*cross>(w-x)*(h-y)+(u-l)*(v-t):
                removed.append((i,j))
                break
        else:keep.append((i,[x,y,w,h]))
    return [[i,[int(math.floor(a+.5)) for a in b]] for i,b in keep], [i for i,_,_ in pool], removed

def score(r, mask, paper):
    (keep,rank,kills)=decode(r)
    row=dict(keep=keep,rank=rank,kills=kills,marked=bool(mask.any()),passed=False)
    if not mask.any():
        row["passed"]=not keep
    elif len(keep)==1:
        l,t,u,v=keep[0][1]
        if 0<=l<u<=640 and 0<=t<v<=640:
            yy,xx=np.where(mask)
            x,y,a,b=map(int,[xx.min(),yy.min(),xx.max()+1,yy.max()+1])
            z=max(0,min(a,u)-max(x,l))*max(0,min(b,v)-max(y,t))
            union=(a-x)*(b-y)+(u-l)*(v-t)-z
            ink=int(mask[t:v,l:u].sum())
            total=int(mask.sum())
            printed=int(paper[t:v,l:u].sum())
            row.update(iou=[z,union],ink=[ink,total],printed=printed,
                       passed=2*z>=union and 20*ink>=19*total and printed==0)
    return row

if __name__=="__main__":
    truth=Path(sys.argv[2])
    rows=[]
    for i,r in enumerate(np.load(sys.argv[1],allow_pickle=False)):
        ink,lines=[np.asarray(Image.open(truth/f"{i:02d}-{name}.png"))>=128 for name in ["ink","print"]]
        rows.append(score(r,ink,lines))
    print(json.dumps(rows))
