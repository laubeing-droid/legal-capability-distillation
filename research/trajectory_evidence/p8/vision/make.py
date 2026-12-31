"""Independent generator. It needs an OFL font and no neural-network files."""
import hashlib
import math
from pathlib import Path
import sys
from PIL import Image, ImageDraw, ImageFont

font = Path(sys.argv[1])
assert hashlib.sha256(font.read_bytes()).hexdigest() == "2c76254f6fc379fddfce0a7e84fb5385bb135d3e399294f6eeb6680d0365b74b"
out = Path(sys.argv[2])
for folder in ["inputs", "truth"]:
    (out/folder).mkdir(parents=True, exist_ok=False)
jobs = [
    ("证据材料移交单", "原件核对后返还。接收人仅确认本批副本数量。", "接收人"),
    ("调解通知签收单", "签收仅表示收悉本件通知，不代表接受调解方案。", "签收人"),
    ("材料调取委托书", "仅授权调取庭审笔录，不含处分实体权利的授权。", "委托人"),
]
for j, (title, purpose, role) in enumerate(jobs):
    for k in range(4):
        bg = Image.new("L",(1920,1920))
        def text(x,y,s,h=19):
            ImageDraw.Draw(bg).text((3*x,3*y), s, font=ImageFont.truetype(str(font),3*h), fill=255)
        text(195,48,title,31)
        text(56,142,purpose)
        text(56,204,"附件按清单逐份点交。如有缺项，请另行注明。")
        text(56,258,"份数　"+str(2+j*4+k)+"　　交接方式　当面核验")
        y = [375,415,451,494][k] + 2*j
        text(56,y,role+"签字　")
        text(56,559,"日期　　　　年　　　　月　　　　日",16)
        text(204,603,"合成样张　仅限版面检测　无真实当事人",12)
        for mark in (0,1):
            ink = Image.new("L",bg.size)
            if mark:
                # Procedural strokes, no glyph, human sample or named individual.
                def stroke(points, w):
                    pts=[]
                    for u,v in zip(points,points[1:]):
                        for i in range(25):
                            t=i/24
                            a,b=(1-t)*u[0]+t*v[0],(1-t)*u[1]+t*v[1]
                            x0=225+17*k+12*j
                            pts.append((round(3*(x0+a*(.90+.07*k)-.17*b)),
                                        round(3*(y+11+b*(1+.06*j)-.058*a+math.sin(3*t)))))
                    ImageDraw.Draw(ink).line(pts,fill=255,width=w,joint="curve")
                stroke([(4,-6),(32,-26),(70,-38),(58,-12),(28,24),(42,-20),(69,-30),
                        (49,20),(32,27),(70,-1),(85,-13),(74,15),(87,19),(109,-6),
                        (120,-25),(92,21),(126,-5),(113,16),(146,-10),(161,-16),
                        (153,9),(143,20),(156,11),(192,-3),(174,13),(203,1)],6)
                stroke([(30,27),(80,17),(175,14),(186,18),(161,22)],4)
                stroke([(75,-8),(116,-30),(122,-14),(99,29),(97,16),(151,-26)],5)
            page=Image.new("L",bg.size,255)
            page.paste(35,mask=bg)
            page.paste(21,mask=ink)
            code=f"{(11*(8*j+2*k+mark)+7)%24:02d}"
            for layer, path in [(ink,"truth/"+code+"-ink"),(bg,"truth/"+code+"-print"),(page,"inputs/"+code)]:
                layer.resize((640,640),Image.Resampling.LANCZOS).save(out/(path+".png"))
