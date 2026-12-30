# Read the two saved receipts only; never import either network or run the detector.
import json,math,hashlib,resource,time
from pathlib import Path
import numpy as np
from PIL import Image
def read(path):return json.loads(Path(path).read_text())
def mask(key):return np.array(Image.open('referee/'+key+'.png'))>=128
ink=mask('ink');protected=mask('protected')
yy,xx=np.where(ink);truth=list(map(int,(xx.min(),yy.min(),xx.max()+1,yy.max()+1)))
def business(d):
 checks=[]
 for l,t,r,b in d['boxes']:
  a,c,e,f=truth
  inter=max(0,min(e,r)-max(l,a))*max(0,min(f,b)-max(c,t))
  iou=inter/((r-l)*(b-t)+(e-a)*(f-c)-inter)
  u=np.zeros_like(ink);u[max(0,t):max(0,b),max(0,l):max(0,r)]=True
  hit=int((ink & u).sum());skip=int(ink.sum())-hit;clash=int((protected & u).sum())
  checks.append(dict(box=[l,t,r,b],iou=iou,coverage=hit/int(ink.sum()),missed=skip,printed=clash,pass_box=iou>=.50 and 20*hit>=19*int(ink.sum()) and not clash))
 return dict(correct=len(checks)==1 and checks[0]['pass_box'],rank=d['rank'],keep=d['keep'],suppressed=d['suppressed'],checks=checks,peak_probability=max(row['p'] for row in d['rows']))
def ports(l):
 z=np.load(l+'/ports.npz')
 return [z[k].astype(np.float64)[0]/(1 if l=='reference' else 1<<42) for k in ('logits','pred_boxes')]
a,b=ports('candidate');c,d=ports('reference')
s,t=read('candidate/decisions.json'),read('reference/decisions.json')
rs,rt=read('candidate/time.json'),read('reference/time.json')
assert rs['input']==rt['input'] and rs['affinity']==rt['affinity']==[1]
def worst(x,y,mul,tol):
 e=np.abs(x-y)*mul; i,j=np.unravel_index(e.argmax(),e.shape)
 return dict(maximum=float(e[i,j]),query=int(i),coord=int(j),candidate=float(x[i,j]),reference=float(y[i,j]),over=int((e>tol).sum()),tolerance=tol,n=int(e.size))
diff={'logit':worst(a,c,1,.001),'box_px':worst(b,d,640,.25)}
cmp={key:s[key]==t[key] for key in ['rank','keep','suppressed','boxes']}
cmp['different_flags']=[i for i in range(100) if s['rows'][i]['flags']!=t['rows'][i]['flags']]
passes=all(cmp[k] for k in ('rank','keep','suppressed','boxes')) and not cmp['different_flags'] and all(x['over']==0 for x in diff.values())
bc=business(s);br=business(t)
mac=lambda q:2*1701*192*192+q*(2*192*192+2*192*768+2*1701*192)
stem=1600*768*192
heads=100*(4*192*192+192*6)
full=stem+12*mac(1701)+heads
thin=stem+11*mac(1701)+mac(100)+heads
assert thin==rs['graph']['dot_mac']
def costs(r):
 a=np.array([r[n] for n in ('pre','image','load','infer','done')],dtype=np.float64)/1e6
 return dict(wall_ms=a[-1,0],cpu_ms=a[-1,1],preprocess_ms=a[1,0]-a[0,0],load_ms=a[2,0]-a[1,0],forward_ms=a[3,0]-a[2,0],forward_cpu_ms=a[3,1]-a[2,1],decode_ms=a[4,0]-a[3,0],peak_KiB=r['peak_KiB'])
out=dict(status='single_frozen_observation',ink_pixels=int(ink.sum()),ink_box=truth,printed_pixels=int(protected.sum()),candidate=bc,reference=br,diff=diff,gates=cmp,empirical_ports_accepted=passes,costs={'candidate':costs(rs),'reference':costs(rt)},mac_shape_only=dict(native_graph=full,sliced=thin,omitted=full-thin),bytes_data_only=dict(onnx=read('inventory.json')['bytes'],npz=Path('compiler/weights.npz').stat().st_size))
print(json.dumps(out,indent=2,allow_nan=False))
