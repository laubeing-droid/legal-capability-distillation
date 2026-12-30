"""Frozen ONNX -> fixed white-box program data. No RGB input, fixture or labels."""
import json,hashlib,sys
import numpy as np
import onnx
from onnx import numpy_helper as nh
from scipy.special import erf,expit
from pathlib import Path
S=1<<42
f=Path('/workspace/ner-lab/lca/models/signature/signature_detection_yolos_tiny.onnx')
assert hashlib.sha256(f.read_bytes()).hexdigest()=='65c57ba21957e6e364baca1f94ead350cd341aa45f00a51f827305c3eb260d2b'
g=onnx.load(f,load_external_data=False).graph
N=g.node
W={x.name:nh.to_array(x) for x in g.initializer}; used=set()
def get(i,j):
 k=N[i].input[j];used.add(k)
 return W[k]
def const(i):return nh.to_array(N[i].attribute[0].t).item()
def q(x):
 y=np.asarray(x,np.float64)*S
 assert np.isfinite(y).all() and (np.abs(y)<2**63).all()
 return np.floor(y+0.5).astype('<i8')
P={}
def affine(i):
 assert N[i].op_type=='MatMul' and N[i].output[0]==N[i+1].input[1]
 P['w'+str(i)]=q(get(i,1));P['b'+str(i)]=q(get(i+1,0))
def norm(i):
 assert N[i].op_type=='LayerNormalization' and N[i].attribute[0].i==-1
 P['g'+str(i)]=q(get(i,1));P['b'+str(i)]=q(get(i,2))
 assert N[i].attribute[1].name=='epsilon' and q(N[i].attribute[1].f).item()==4
P['eps']=q(N[39].attribute[1].f);P['mean']=q(1/192)
P['patch']=q(get(0,1).reshape(192,-1).T)
P['patch_b']=q(get(0,2))
P['cls']=q(get(17,0)[0]);P['det']=q(get(25,0)[0])
# Fold the graph's data-independent resize of trained spatial embeddings once.
def cub(n):
 rows=np.zeros((40,n))
 for i in range(40):
  t=(i+.5)*n/40-.5
  for j in range(int(np.floor(t))-1,int(np.floor(t))+3):
   d=abs(t-j);a=-.75
   c=((a+2)*d-(a+3))*d*d+1 if d<=1 else ((a*d-5*a)*d+8*a)*d-4*a
   rows[i,min(n-1,max(0,j))]+=c
 assert np.max(abs(rows.sum(axis=1)-1))<1e-10
 return rows
assert list(get(27,3))==[1,192,40,40]
pos=cub(50)@get(27,0)[0].astype(np.float64)@cub(83).T
P['pos']=q(np.concatenate([get(37,0)[0],pos.transpose(1,2,0).reshape(1600,192),get(37,2)[0]]))
for j in range(39,903,72):
 norm(j);norm(j+58)
 for t in (4,25,29,55,59,69):affine(j+t)
 assert const(j+34)==const(j+36)==const(73)
 assert const(j+61)==const(100) and const(j+64)==1 and const(j+67)==.5
norm(903)
for i in (909,912,915,917,920,923):affine(i)
assert used==set(W) and len(used)==214
P['att']=q(const(73))
# Compile unary heights. Source atom values only, never sampled model outputs.
P['f0']=q(np.exp(np.arange(-32*4096,1,dtype=np.float64)/4096))
x=np.arange(-16*4096,16*4096+1,dtype=np.float64)/4096
P['f1']=q(.5*x*(1+erf(x/const(100))))
P['f2']=q(expit(np.arange(-32*4096,32*4096+1,dtype=np.float64)/4096))
for k,lo in ((3,2),(4,42)):
 arrays=[]
 for e in range(lo,62):
  n=1<<min(12,e)
  x=(1+np.arange(n+1,dtype=np.float64)/n)*(2.0**(e-42))
  h=q(1/np.sqrt(x) if k==3 else 1/x)
  arrays.append(np.pad(h,(0,4096-n)))
 P['f'+str(k)]=np.concatenate(arrays)
with open('weights.npz','xb') as dest:np.savez(dest,**P)
print(json.dumps(dict(read_initializers=len(used),elements=sum(t.size for t in W.values()),stored=sum(t.size for t in P.values()),unary={k:v.size for k,v in P.items() if k.startswith('f')},epsilon_q42=int(P['eps']),scale=S,prune=0,position_fold='half_pixel cubic -0.75 binary64 then nearest Q42',read_case=False)))
