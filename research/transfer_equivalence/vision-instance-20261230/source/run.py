import time
t0=time.perf_counter_ns(); c0=time.process_time_ns()
import sys,resource,math,json,os,hashlib
import numpy as np
from PIL import Image
from pathlib import Path
lane=sys.argv[1]
assert Path.cwd().name==lane and lane in ('candidate','reference')
def point():return [time.perf_counter_ns()-t0,time.process_time_ns()-c0]
def decode(logits,boxes):
 rows=[];pool=[]
 for i in range(100):
  a,b=map(float,logits[i]);m=max(a,b);e=math.exp(a-m);p=e/(e+math.exp(b-m))
  x,y,w,h=map(float,boxes[i])
  l,t,r,d=((x-w/2)*640,(y-h/2)*640,(x+w/2)*640,(y+h/2)*640)
  ar=(r-l)*(d-t)/(640*640)
  flags=[int(a>b)-int(a<b),p>=.5,r>l and d>t,ar<=.25]
  rows.append(dict(i=i,p=p,rect=[l,t,r,d],flags=flags))
  if all(flags[1:]):pool.append(i)
 pool.sort(key=lambda i:-rows[i]['p'])
 keep=[];kills=[]
 for i in pool:
  l,t,r,d=rows[i]['rect']
  for j in keep:
   L,T,R,B=rows[j]['rect']
   inter=max(0,min(r,R)-max(l,L))*max(0,min(d,B)-max(t,T))
   union=(r-l)*(d-t)+(R-L)*(B-T)-inter
   if union>0 and inter/union>.5:
    kills.append([i,j]);break
  else:keep.append(i)
 return dict(rows=rows,rank=pool,suppressed=kills,keep=keep,boxes=[[math.floor(v+.5) for v in rows[i]['rect']] for i in keep])
if __name__=='__main__':
 pre=point()
 page=Path('../case/input.png')
 assert hashlib.sha256(page.read_bytes()).hexdigest()=='d39b1385396aebfc5534d69e1dc0390ea1760274a16b3d78169c383fb8e11216'
 im=Image.open(page);assert im.mode=='RGB' and im.size==(640,640)
 pixels=np.asarray(im,dtype=np.float64)/255
 x=np.ascontiguousarray(((pixels-[.485,.456,.406])/[.229,.224,.225]).transpose(2,0,1)[None],dtype=np.float32)
 inp=hashlib.sha256(x.tobytes()).hexdigest()
 start=point()
 if lane=='reference':
  import onnxruntime as ort
  opt=ort.SessionOptions();opt.intra_op_num_threads=1;opt.inter_op_num_threads=1
  f=Path('/workspace/ner-lab/lca/models/signature/signature_detection_yolos_tiny.onnx')
  assert hashlib.sha256(f.read_bytes()).hexdigest()=='65c57ba21957e6e364baca1f94ead350cd341aa45f00a51f827305c3eb260d2b'
  model=ort.InferenceSession(str(f),sess_options=opt,providers=['CPUExecutionProvider'])
  assert [t.name for t in model.get_outputs()]==['logits','pred_boxes']
 else:
  import fixed
  fixed.load()
 loaded=point()
 if lane=='reference':
  a,b=model.run(['logits','pred_boxes'],{'pixel_values':x})
  raw=(a,b)
 else:
  raw=fixed.run(x)
  a,b=[v.astype(np.float64)/fixed.S for v in raw]
 inferred=point()
 assert a.shape==(1,100,2) and b.shape==(1,100,4) and np.isfinite(a).all() and np.isfinite(b).all()
 receipt=decode(a[0],b[0])
 done=point()
 rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
 np.savez('ports.npz',logits=raw[0],pred_boxes=raw[1])
 Path('decisions.json').write_text(json.dumps(receipt,ensure_ascii=False,allow_nan=False))
 stats=dict(lane=lane,affinity=sorted(os.sched_getaffinity(0)),input=inp,pre=pre,image=start,load=loaded,infer=inferred,done=done,peak_KiB=rss)
 if lane=='candidate':stats['graph']=fixed.stats
 else:stats['runtime']=dict(ort=ort.__version__,optimization=str(opt.graph_optimization_level))
 print(json.dumps(stats,allow_nan=False))
