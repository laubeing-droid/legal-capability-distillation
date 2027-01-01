"""Generate a cloud-private Lean instance, never publish the score tables.
instantiate.py LOCAL_SLOT_MODULE COEF_Q COEF_L NEW_PRIVATE_DIRECTORY
Uses the lean and leanchecker already on PATH. Does not install a toolchain.
"""
import hashlib,json,os,subprocess as sp,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(source,out,coefs):
    if digest(source.read_bytes())!="5eb8f3854e3ab946185f232d45636d63fa3aa2885db0e54571a2dabf201547a4":
        raise ValueError("proof source")
    out.mkdir()
    (out/"SlotTransfer.lean").write_bytes(source.read_bytes())
    version=sp.check_output(["lean","--version"]).decode().strip()
    if "version 4.30.0," not in version: raise ValueError("Lean version")
    env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1")
    def tool(cmd):
        return sp.check_output(cmd,cwd=out,env=env,stderr=sp.STDOUT)
    if tool(["lean","-j1","-o","SlotTransfer.olean","SlotTransfer.lean"]):
        raise ValueError("module messages")
    s=["import SlotTransfer","open SlotTransfer","set_option maxRecDepth 10000"]
    names=[]
    for n,(file,ev,g) in enumerate(zip(coefs,json.loads((HERE/"dual.json").read_bytes()),
                                      json.loads((HERE/"rowgap.json").read_bytes()),strict=True)):
        raw=file.read_bytes()
        x=json.loads(raw)
        if digest(raw)!=ev["file_sha"] or ev["revision"]!=g["revision"]:raise ValueError("different scores")
        name=f"real{n}"
        names.append(name)
        s.extend([f"namespace Batch{n}",
                  "def coeff : List Index := "+str(x["selected"]),
                  "def mat : List (List Int) := "+str(x["scores"]),
                  "def f : Mapping := fun i => coeff.getD i.val 0",
                  "def a : Table := fun i j => (mat.getD i.val []).getD j.val 0",
                  f'theorem {name} : check a f {g["gap"]} = true ∧ (2: Int) * {g["integer_radius"]} < {g["gap"]} := by decide +kernel',
                  f"#print axioms {name}",f"end Batch{n}"])
    text=("\n".join(s)+"\n").encode()
    (out/"LocalRows.lean").write_bytes(text)
    try:
        logs=tool(["lean","-j1","-o","LocalRows.olean","LocalRows.lean"])
        replay=tool(["leanchecker","--fresh","-v","LocalRows"])
    except sp.CalledProcessError as exc:
        (out/"failure").write_bytes(exc.output)
        raise
    (out/"build.log").write_bytes(logs)
    (out/"replay.log").write_bytes(replay)
    if b"sorryAx" in logs or any(name.encode() not in logs for name in names):raise ValueError("log")
    return dict(version=version,proof_sha=digest(source.read_bytes()),instance_sha=digest(text),instances=len(names),
                build_sha=digest(logs),replay_sha=digest(replay),fresh=True)


if __name__=="__main__":
    os.umask(0o077)
    source,q,l,out=[Path(x).resolve() for x in sys.argv[1:]]
    print(json.dumps(write(source,out,[q,l]),sort_keys=True))
