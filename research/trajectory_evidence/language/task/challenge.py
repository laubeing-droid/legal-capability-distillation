"""Negative controls on the recorded private execution. No new positive cases."""
from copy import deepcopy
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from host import NAMES, Tools, wire, sha
from session import replay, card_check
from oracle import truth

if not __debug__:
    raise SystemExit("need assertions")

def main(root,private):
    key=truth(root)
    host=Tools(root,NAMES)
    try:
        base=[json.loads(r) for r in (private/"cite/private.jsonl").read_bytes().splitlines()]
        assert replay(host,base) and card_check(base,key)=="verified"
        # Reissue all original tool calls, then independently replace the final submission.
        prefix=deepcopy(host.rows[:-1])
        command=base[-1]["call"]
        results={}
        for k,val in key.items():
            bad=deepcopy(command)
            if type(val) is int:
                alt=val+1
            elif type(val) is bool:
                alt=not val
            elif type(val) is list:
                alt=[1]
            elif k=="review_no":
                alt=val.replace("民再","民初")
            else:
                alt=key["filed" if k!="filed" else "confirmed"]
            bad["arguments"]["card"][k]=alt
            host.rows=prefix.copy()
            assert host.act(bad)["status"]=="ok"
            assert card_check(host.rows,key)=="wrong_fact"
            results[k]="wrong_fact"
        proof=command["arguments"]["evidence"]
        bad=deepcopy(command)
        bad["arguments"]["evidence"]["order"]=proof["facts"]
        host.rows=prefix.copy()
        results["role_substitution"]=host.act(bad)["result"]["reason"]
        assert results["role_substitution"]=="source_role"
        # The gold values alone cannot discharge the wrong calendar operation.
        host.rows=prefix.copy()
        row=host.act(dict(name="interval",arguments=dict(
            source=proof["facts"],start=1,end=7,law=proof["law"])))
        assert row["status"]=="ok" and row["result"]["start"]==key["confirmed"]
        bad=deepcopy(command)
        bad["arguments"]["evidence"]["interval"]=row["id"]
        assert host.act(bad)["status"]=="ok"
        results["correct_card_wrong_argument"]=card_check(host.rows,key)
        assert results["correct_card_wrong_argument"]=="wrong_arguments"
        # Rehashed false data still fails actual source replay.
        for label in ["rehashed","different_scope","stale_parent","extra_call","missing_stop"]:
            trail=deepcopy(base)
            if label=="rehashed":
                trail[0]["result"]["text"]+=" "
                for j,r in enumerate(trail):
                    if j:
                        r["previous"]=trail[j-1]["digest"]
                    del r["digest"]
                    r["digest"]=sha(wire(r))
            elif label=="different_scope":
                trail[0]["scope"]="0"*64
            elif label=="stale_parent":
                trail[1]["previous"]="0"*64
            elif label=="extra_call":
                trail.append(trail[0])
            else:
                trail.pop()
            host.rows=[]
            try:
                assert not replay(host,trail)
                outcome="no_stop"
            except ValueError as exc:
                outcome=str(exc)
            results[label]=outcome
            assert outcome=={"missing_stop":"no_stop","extra_call":"after_stop"}.get(label,"altered_receipt")
        print(json.dumps(results,sort_keys=True,indent=2))
    finally:
        host.close()

if __name__=="__main__":
    main(Path(sys.argv[1]),Path(sys.argv[2]))
