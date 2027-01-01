"""Read-only experiment ports over the original digest-bound B4 adapters."""
import sys,json,re
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"language"/"task"))
import host
from host import wire, sha, check
POLICY=json.loads((HERE/"policy.json").read_bytes())
TASKS=json.loads((HERE/"task.json").read_bytes())
def spec(name,desc):
    return {"type":"function","function":dict(name=name,description=desc,parameters=host.obj({"article":dict(type="integer",minimum=1,maximum=1260)}))}
TOOLS=[spec("read_law","从本地民法典 PDF 按整数条号读取正文和页码。"),
       spec("verify_law","独立按整数条号核验民法典引文在原件中的位置，成功返回正文和页码。")]
def job(key):
    if key=="known249":
        s=host.schema()
        return s["goal"],s["tools"],POLICY["known249"]
    if key=="no_call":
        return POLICY["no_call"],TOOLS,POLICY["no_call_budget"]
    assert key in ("formal","oral","refusal")
    return TASKS[int(key=="oral")],TOOLS,POLICY["law"]

class Run:
    def __init__(self,root,key):
        self.key=key
        self.old=(key=="known249")
        self.host=host.Tools(root,host.NAMES)
        self.rows=[]
        self.goal,self.tools,self.budget=job(key)
        self.rights={"read_law","verify_law"} if key!="no_call" else set()
        if key=="refusal": self.rights.remove("read_law")
        self.scope=sha(wire([self.host.scope,self.goal,self.tools,sorted(self.rights),POLICY,sha(Path(__file__).read_bytes())]))
    def close(self):
        self.host.close()
    def request(self,call):
        if self.old:
            row=self.host.act(call)
        else:
            status="ok"
            try:
                check(type(call) is dict and set(call)=={"name","arguments"},"schema")
                name,p=call["name"],call["arguments"]
                check(type(name) is str and name in {"read_law","verify_law"},"unknown_tool")
                check(name in self.rights,"permission_denied")
                check(type(p) is dict and set(p)=={"article"} and type(p["article"]) is int,"argument")
                i=p["article"]
                check(1<=i<=1260,"out_of_range")
                page=self.host.statute(i)
                if name=="verify_law":
                    ref=dict(lawName="中华人民共和国民法典",article=page["label"],index=i)
                    v=self.host.invoke("verify",dict(ref=ref,page=page))
                    check(v.get("status")=="ok" and v.get("articles")==[page] and
                          v.get("sourceRef")==page["hash"] and v.get("gate")=="text_location_only","not_verified")
                m=re.fullmatch(re.escape(page["label"])+r"\s*【[^】]+】(.+)",page["text"])
                check(m,"format")
                value=dict(article=i,page=page["page"],text="".join(m[1].split()),sha256=page["hash"])
            except ValueError as err:
                value={"error":str(err)}
                status="rejected"
            row=dict(id=len(self.rows)+1,call=call,scope=self.scope,status=status,result=value,
                     previous=self.rows[-1]["digest"] if self.rows else self.scope)
            row["digest"]=sha(wire(row))
        self.rows.append(row)
        return row
    def shown(self,row):
        result=dict(row["result"]) if isinstance(row["result"],dict) else row["result"]
        if not self.old and row["status"]=="ok":
            del result["sha256"]
        return wire(dict(id=row["id"],status=row["status"],result=result)).decode()
