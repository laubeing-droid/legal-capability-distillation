"""Human-coded diagnostic reader. Only receives goal, schema and actual receipts.
Runs in its own process. It is neither a model nor a blind validation set.
"""
import json
import re
import sys
from datetime import date

def call(name,**arguments):
    print(json.dumps(dict(name=name,arguments=arguments),ensure_ascii=False),flush=True)
    return json.loads(input())

def need(row):
    if row["status"]!="ok":
        raise ValueError("review")
    return row["result"]

def stop(name,**arguments):
    print(json.dumps(dict(name=name,arguments=arguments),ensure_ascii=False),flush=True)

def extract_day(pattern,text):
    day = r"([0-9]{4}年[0-9]{1,2}月[0-9]{1,2}日)"
    [found]=re.findall(pattern.replace("DATE",day),text)
    return date(*map(int,re.findall(r"[0-9]+",found))).isoformat()

def main():
    job=json.loads(input())
    no=job["case"]
    def read(label):
        r=call("read",case=no,section=label)
        need(r)
        return r
    args=sys.argv[1:]
    reason_first=args==["reason"]
    if reason_first:
        reasons=read("裁判理由")
        r=call("references",source=reasons["id"])
    if not reason_first or r["status"]=="empty":
        cites=read("相关法条")
        r=call("references",source=cites["id"])
    refs=need(r)
    [i]=[j for j,x in enumerate(refs) if x["law"].endswith("民法典")]
    loc=call("locate",source=r["id"],index=i)
    page=need(loc)["page"]
    spelling="literal" if reason_first or page["text"].startswith(refs[i]["article"]) else "ordinal"
    law=call("verify",source=loc["id"],spelling=spelling)
    if spelling=="literal" and law["status"]=="rejected" and law["result"].get("reason")=="not_located":
        law=call("verify",source=loc["id"],spelling="ordinal")
    article=need(law)["articles"][0]["index"]
    if not reason_first:
        reasons=read("裁判理由")
    facts=read("基本案情")
    text=need(facts)["text"]
    why=need(reasons)["text"]
    due=extract_day("DATE，借款合同",text)
    suit=extract_day("DATE，原告",text)
    signed=extract_day("已于DATE通过",why)
    positions=need(facts)["dates"]
    if signed not in positions or "重新确认" not in why:
        raise ValueError("confirmation")
    timeline=call("interval",source=facts["id"],start=positions.index(due),
                  end=positions.index(suit),law=law["id"])
    duration=need(timeline)
    order=read("裁判结果")
    ruling=need(order)["text"]
    dockets=call("scan",source=order["id"])
    [code]=[x for x in need(dockets) if "民再" in x]
    code=code.replace("(","（").replace(")","）")
    review=extract_day("于DATE作出"+re.escape(code),ruling)
    before,final=ruling.split(code+"民事裁定：")
    if "中断" not in why or "最长权利保护期间" not in why or "诉讼时效抗辩" not in text:
        raise ValueError("insufficient reasons")
    if "不应以超过" not in why or "不适用" not in why:
        raise ValueError("review defence")
    vacated=[i for i,role in enumerate(["民初","民终"],1)
             if "撤销" in final and role in final.split("；")[0] and role in before]
    card=dict(maturity=due,confirmed=signed,filed=suit,review_date=review,review_no=code,
              elapsed=duration["elapsed"],article=article,years=duration["years"],
              after=duration["after"],ordinary_interrupted="有效中断" in why,
              ordinary_unexpired="期间未届满" in why,
              defence_sustained=not ("但不适用" in why),
              vacated=vacated,remand="发回" in final and "重审" in final,
              money_awarded=bool(re.search("支付|偿还|给付",final)))
    stop("submit",card=card,evidence=dict(facts=facts["id"],reasons=reasons["id"],
         order=order["id"],dockets=dockets["id"],law=law["id"],interval=timeline["id"]))

if __name__=="__main__":
    try:
        main()
    except (ValueError,KeyError,IndexError):
        stop("defer",reason="insufficient_or_ambiguous_evidence")
