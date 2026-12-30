# This is an isolated fixture maker, never imported by either detector.
from PIL import Image,ImageDraw,ImageFont
import numpy as np, json
from pathlib import Path
R=3
glyph='/workspace/ner-lab/lca/models/pdf-font-noto-sans-sc/NotoSansSC-Regular.otf'
paper=Image.new('L',(640*R,640*R),0)
pen=Image.new('L',paper.size,0)
def printrow(x,y,s,h=17):
 ImageDraw.Draw(paper).text((R*x,R*y),s,fill=255,font=ImageFont.truetype(glyph,R*h))
printrow(228,45,'授权委托书',34)
for y,text in [(145,'受托事项：代为领取本次听证的书面通知及随附材料。'),
 (195,'授权范围仅限上述材料的领取、清点与签收。'),(245,'受托人无权变更请求、承认对方主张或转委托。'),
 (295,'本授权自签署之日起生效，至本次领取事项办结时止。'),
 (449,'委托人签名：'),(548,'签署日期：　　　　年　　　月　　　日')]:
 printrow(63,y,text)
printrow(206,596,'模拟文书　仅供版面审查　不具法律效力',12)
# Abstract invented ink, no human name, copied sample or keyed identifier.
def curve(p,segs,width):
 pts=[]
 for a,b,c in segs:
  for i in range(61):
   t=i/60; u=1-t
   pts.append(tuple(round(R*(u**3*p[k]+3*u*u*t*a[k]+3*u*t*t*b[k]+t**3*c[k])) for k in (0,1)))
  p=c
 ImageDraw.Draw(pen).line(pts,width=width,joint='curve',fill=255)
curve((291,467), [((308,439),(414,385),(386,427)),((350,487),(292,510),(325,452)),
 ((351,405),(372,389),(359,446)),((351,479),(365,442),(390,439)),
 ((375,450),(355,486),(397,449)),((414,425),(392,469),(415,450)),
 ((438,435),(451,421),(414,458)),((378,507),(376,481),(426,455)),
 ((470,433),(443,466),(460,451)),((483,430),(464,467),(520,432))],6)
curve((323,479), [((350,466),(427,461),(479,457)),((520,452),(481,457),(454,470))],4)
curve((444,429), [((461,403),(466,414),(446,440)),((396,493),(405,497),(438,459))],5)
for im,out in [(pen,'ink'),(paper,'protected')]:
 im.resize((640,640),Image.Resampling.LANCZOS).save('referee/'+out+'.png')
a=Image.new('RGB',paper.size,(255,255,255))
a.paste((30,30,30),mask=paper);a.paste((22,30,66),mask=pen)
a.resize((640,640),Image.Resampling.LANCZOS).save('case/input.png')
