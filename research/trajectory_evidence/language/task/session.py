"""One private stdin/stdout JSONL session or independent replay.
Use only on the pinned public-law snapshots. The client never receives the key.
"""
import json
import os
from pathlib import Path
import sys
import time

HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME))
from host import GOAL, LOCK, NAMES, ROLES, Tools, check, norm, schema, sha, wire

def card_check(rows,want):
    last=rows[-1]
    if last["status"]!="ok" or last["call"]["name"]!="submit":
        return "review"
    proof=last["call"]["arguments"]["evidence"]
    card=last["call"]["arguments"]["card"]
    if set(card)!=set(ROLES):
        return "wrong_fields"
    # Type-sensitive equality. The two vacated judgments form an unordered set.
    got=dict(card)
    if type(got["vacated"]) is not list or not all(type(i) is int for i in got["vacated"]):
        return "wrong_levels"
    got["vacated"]=sorted(got["vacated"])
    if wire(got)!=wire(want):
        return "wrong_fact"
    by=lambda role: rows[proof[role]-1]["result"]
    fact,order=by("facts"),by("order")
    d=by("interval")
    if not (card["confirmed"] in fact["dates"] and card["review_date"] in order["dates"]
            and norm(card["review_no"]) in by("dockets") and card["review_no"] in order["text"]):
        return "unbound_ruling_or_date"
    if not (card["maturity"]==d["start"] and card["filed"]==d["end"]
            and all(card[k]==d[k] for k in ("elapsed","years","after"))
            and card["article"]==by("law")["articles"][0]["index"]):
        return "wrong_arguments"
    # The opinion itself must carry the findings. The separate court summary
    # was never a read port. No legal proposition follows from a day count.
    if not all(s in by("reasons")["text"] for s in ("中断","未届满","不适用","重新确认")):
        return "unbound_reasons"
    return "verified"

def terminal(row):
    return row["status"]=="ok" and row["call"]["name"] in {"submit","defer"}

def replay(host,rows):
    check(0<len(rows)<=18,"missing_or_excess")
    for j,record in enumerate(rows):
        check(not j or not terminal(rows[j-1]),"after_stop")
        repeated=host.act(record["call"])
        check(wire(repeated)==wire(record),"altered_receipt")
    return terminal(rows[-1])

def serve(host,out):
    def send(x):
        print(wire(x).decode(),flush=True)
    send(schema())
    start=time.perf_counter_ns()
    with (out/"private.jsonl").open("xb") as raw, (out/"calls.jsonl").open("xb") as meter:
        for _ in range(18):
            msg=sys.stdin.buffer.readline(65538)
            if not msg:
                break
            check(len(msg)<=65536 and msg.endswith(b"\n"),"invalid_message")
            call=json.loads(msg,parse_constant=lambda _: (_ for _ in ()).throw(ValueError("number")))
            begin=time.perf_counter_ns()
            r=host.act(call)
            took=time.perf_counter_ns()-begin
            raw.write(wire(r)+b"\n")
            raw.flush()
            stat=dict(id=r["id"],call_bytes=len(wire(call)),result_bytes=len(wire(r["result"])),
                      tool_ns=took,until_call_ns=begin-start)
            meter.write(wire(stat)+b"\n")
            send(r)
            if terminal(r):
                break
            start=time.perf_counter_ns()

def main():
    os.umask(0o077)
    mode,source,access,folder=sys.argv[1:]
    out=Path(folder)
    check(access in ("read","no-verify"),"invalid_permission")
    allowed=set(NAMES) - ({"verify"} if access=="no-verify" else set())
    host=Tools(Path(source),allowed)
    try:
        if mode=="serve":
            serve(host,out)
            return
        check(mode=="audit","invalid_mode")
        rows=[json.loads(x) for x in (out/"private.jsonl").read_bytes().splitlines()]
        stopped=replay(host,rows)
        from oracle import truth
        verdict=card_check(rows,truth(Path(source))) if stopped else "budget_or_no_stop"
        print(wire(dict(verdict=verdict,last=rows[-1]["digest"],count=len(rows))).decode())
    finally:
        host.close()

if __name__=="__main__":
    main()
