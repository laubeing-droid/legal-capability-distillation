"""Q42 replay for frozen 926-node export. No ONNX imports, teacher or gold input."""
import numpy as np,ctypes as ct,os
from pathlib import Path
S=1<<42
A=np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')
I=ct.c_int
def load():
 global lib,D,stats
 lib=ct.CDLL(str(Path(__file__).resolve().parent.parent/'compiler/kernel.so'))
 lib.dot.argtypes=[I,I,I,A,A,A];lib.point.argtypes=[I,A,A,A]
 lib.line.argtypes=[I,I,A,A,I,A];lib.reduceRows.argtypes=[I,I,A,A]
 with np.load('../compiler/weights.npz',allow_pickle=False) as p:D={k:p[k] for k in p.files}
 stats={'dot_mac':0,'point_mul':0,'knots':[0]*5,'min_in':[None]*5,'max_in':[None]*5,'blocks':[]}
def cont(x):return np.ascontiguousarray(x,dtype=np.int64)
def check(code):
 if code:raise ArithmeticError('domain or overflow, kernel code '+str(code))
def plus(a,b):
 if max(abs(int(a.min())),abs(int(a.max())))+max(abs(int(b.min())),abs(int(b.max())))>=2**63:raise OverflowError('add')
 return a+b
def dot(x,b):
 x=cont(x);t=cont(b.T);assert x.ndim==t.ndim==2 and x.shape[1]==t.shape[1]
 y=np.empty((x.shape[0],t.shape[0]),dtype=np.int64)
 stats['dot_mac']+=y.size*x.shape[1]
 check(lib.dot(*y.shape,x.shape[1],x,t,y))
 return y
def proj(x,i):return plus(dot(x,D['w'+str(i)]),D['b'+str(i)])
def mul(x,b):
 x,b=map(cont,np.broadcast_arrays(x,b));y=np.empty_like(x)
 stats['point_mul']+=y.size
 check(lib.point(y.size,x,b,y));return y
def sums(x):
 x=cont(x)
 y=np.empty(x.shape[:-1]+(1,),dtype=np.int64)
 check(lib.reduceRows(y.size,x.shape[-1],x,y));return y
def line(x,k):
 x=cont(x); y=np.empty_like(x);z=D['f'+str(k)]
 stats['knots'][k]+=x.size
 for f,op in [('min_in',min),('max_in',max)]:
  v=int(x.min() if f=='min_in' else x.max())
  stats[f][k]=v if stats[f][k] is None else op(stats[f][k],v)
 check(lib.line(y.size,k,x,z,z.size,y))
 return y
def norm(x,i):
 y=plus(x,-mul(sums(x),D['mean']))
 var=plus(mul(sums(mul(y,y)),D['mean']),D['eps'])
 s=line(var,3)
 return plus(mul(mul(y,s),D['g'+str(i)]),D['b'+str(i)])
def heads(x):return x.reshape(-1,3,64).transpose(1,0,2)
def attention(q,k,v):
 q=mul(heads(q),D['att']);k=mul(heads(k),D['att']);v=heads(v)
 out=[]
 for j in range(3):
  logits=dot(q[j],k[j].T)
  e=line(plus(logits,-logits.max(axis=-1,keepdims=True)),0)
  h=mul(e,line(sums(e),4))
  out.append(dot(h,v[j]))
 return np.concatenate(out,axis=1)
def run(rgb):
 im=np.floor(rgb[0].astype(np.float64)*S+.5).astype(np.int64)
 patches=im.reshape(3,40,16,40,16).transpose(1,3,0,2,4).reshape(1600,768)
 vec=plus(dot(patches,D['patch']),D['patch_b'])
 x=plus(np.concatenate([D['cls'],vec,D['det']]),D['pos'])
 for block,j in enumerate(range(39,903,72)):
  z=norm(x,j)
  # Reverse dependency slice: final query positions 1601..1700 only.
  # Never drop any key, value or previous-layer patch.
  ks=proj(z,j+4);vs=proj(z,j+25)
  if block==11:z=z[-100:];x=x[-100:]
  qs=proj(z,j+29)
  x=plus(x,proj(attention(qs,ks,vs),j+55))
  a=line(proj(norm(x,j+58),j+59),1)
  x=plus(x,proj(a,j+69))
  stats['blocks'].append([block,len(qs),len(ks),int(x.min()),int(x.max())])
 x=norm(x,903)
 def head(i):return proj(np.maximum(0,proj(np.maximum(0,proj(x,i)),i+3)),i+6)
 return head(909)[None],line(head(917),2)[None]
