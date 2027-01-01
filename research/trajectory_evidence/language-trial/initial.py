"""Only compare first turns that had no past calls, before permission can be observed."""
from pathlib import Path
import hashlib
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from judge import reference,norm
def sha(b):
    return hashlib.sha256(b).hexdigest()

def compare(folder,expected):
    raw=(folder/"report.json").read_bytes()
    report=json.loads(raw)
    def first(key):
        buf=(folder/key/"turn-1.json").read_bytes()
        t=json.loads(buf)
        if (t["cached"] or t["discarded"] or not t["steps"] or t["steps"][0][:2]!=[0,t["n"]]
                or t["response_sha"]!=sha(t["text"].encode())):
            raise ValueError("not an independent first turn")
        return t,sha(buf)
    x,s=first("formal")
    y,u=first("refusal")
    if x["input_sha"]!=y["input_sha"] or x["n"]!=y["n"]:
        raise ValueError("not a common input")
    fork=None
    differing=0
    for i,(a,b) in enumerate(zip(x["steps"],y["steps"]),1):
        if a[:2]!=b[:2]:
            raise ValueError("different cache lengths")
        differing+=int(a[6]!=b[6])
        if a[2]!=b[2]:
            fork={"position_one_based":i,"formal_top2":a[3:5],"refusal_top2":b[3:5],
                  "formal_margin":a[3]-a[4],"refusal_margin":b[3]-b[4]}
            break
    tasks=[]
    for entry in report["results"][:3]:
        key=entry["key"]
        data=json.loads((folder/key/"private.json").read_bytes())
        answer=data["answer"]
        if sha(answer.encode())!=entry["answer_sha"]: raise ValueError("answer changed")
        # These literals are diagnostics, not a permissive second chance to pass.
        import re
        nums=re.findall(r'"(page|article)"\s*:\s*([0-9]{1,7})(?=\s*[,}])',answer)
        tasks.append(dict(key=key,calls=len(data["rows"]),stop=entry["stop"],answer_sha=entry["answer_sha"],
            literal_integer_fields=[(k,int(v)) for k,v in nums[:8]],
            normalized_full_text_present=[norm(row["text"]) in norm(answer) for row in expected]))
    return dict(revision=report["revision"],report=sha(raw),first_inputs=x["input_sha"],
                first_turns=[s,u],compared=i,vector_digests_differ=differing,first_changed_winner=fork,
                lengths=[len(x["steps"]),len(y["steps"])],same_first_message=x["response_sha"]==y["response_sha"],
                expected=[[a["article"],a["page"]] for a in expected],answers=tasks)

if __name__=="__main__":
    ref=reference(Path(sys.argv[1])/"data/official/code.pdf")
    for path in sys.argv[2:]:
        print(json.dumps(compare(Path(path),ref),sort_keys=True))
