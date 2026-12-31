"""Price only the executed matrix shapes. No calibration, inference or timing."""
from pathlib import Path
import json
p = Path(__file__).resolve().parent/"results"
m = json.loads((p/"build.json").read_bytes())
T,D,Q = 1701,192,100
def block(rows):
    # K,V on all positions. Q,O and MLP only on live query positions.
    return 2*T*D**2 + 2*rows*D**2 + 8*rows*D**2 + 2*rows*T*D

per_head = {key[1:]: Q*size[0]*size[1] for key,(size,_) in m["heads"].items() if key.startswith("w")}
patch = 1600*D*256
source = 3*patch+12*block(T)+sum(per_head.values())
for k in range(3):
    r = json.loads((p/f"circuit{k}.json").read_bytes())["pages"]
    scheduled = []
    for page in r:
        active = page["active"]
        assert set(active)=={"912","915","920","923"}
        scheduled.append(patch+11*block(T)+block(Q)+sum(
            active[key][3] if key in active else n for key,n in per_head.items()))
    total = source*len(r)
    print(f"round {k}, original {total}, circuit {sum(scheduled)}, shape reduction {1-sum(scheduled)/total:.8%}")
    assert total==542716747776 and sum(scheduled)==499660055800
