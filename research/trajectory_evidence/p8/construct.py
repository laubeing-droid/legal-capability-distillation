"""Exact rational construction and independent checks of a specified two-layer instrument.
It is deliberately not a trained checkpoint. No optimizer, calibration examples or data input.
"""
from fractions import Fraction as Q
import json

def eye(rows,cols):
    return [[int(i==j) for j in range(cols)] for i in range(rows)]

def product(a,b):
    assert a and b and b[0] and all(len(r)==len(b) for r in a)
    t = list(zip(*b,strict=True))
    return [[sum(x*y for x,y in zip(r,c,strict=True)) for c in t] for r in a]

def minus(a,b):
    return [[x-y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]

def norm(w):
    return max(sum(map(abs,row)) for row in w)

def compile_net(w1,w2,lift,read):
    assert product(read,lift)==eye(len(read),len(read))
    # This step sees source weights and the input encoding only.
    e = product(w1,lift)
    keys,representatives,scales = {},[],[]
    for index,row in enumerate(e):
        value = next((abs(x) for x in row if x),None)
        if not value:
            raise ValueError("zero row outside this compiler")
        key = tuple(Q(x,value) for x in row)   # retain orientation
        if key not in keys:
            keys[key] = len(keys)
            representatives.append(index)
        scales.append((keys[key],Q(value,next(abs(x) for x in e[representatives[keys[key]]] if x))))
    lift2 = [[scale if i==j else Q(0) for j in range(len(keys))] for i,scale in scales]
    read2 = [eye(len(e),len(e))[i] for i in representatives]
    first = product(read2,e)
    assert all(s>0 for _,s in scales) and product(lift2,first)==e
    assert product(read2,lift2)==eye(len(keys),len(keys))
    certificate = []
    for w,u,s in [(w1,lift,read),(w2,lift2,read2)]:
        a,b = product(w,u),s
        p = product(u,s)
        c = product(a,b)
        d = minus(w,c)
        assert product(p,p)==p and norm(product(d,p))==0
        certificate.append(dict(A=a,B=b,K=norm(c),D=norm(d),epsilon=0))
    return first,product(w2,lift2),certificate

def forward(a,b,x):
    for w in (a,b):
        x = [max(0,r[0]) for r in product(w,[[v] for v in x])]
    return x

def accepted(p,d,u,v):
    return all(type(z) is int for z in [p,d,u,v]) and p>0 and d>=0 and u==p+d and v==p-d

def run(a,b,fields):
    if not accepted(*fields):
        return None
    x,y = forward(a,b,fields[:2])
    return 2*(x-y)-1

def locate(k,m,x,bit_cap,table_slots):
    # Reject before constructing a giant integer or table.
    if min(k,x,table_slots)<0 or m<=0 or k+m.bit_length()>bit_cap:
        return None
    n = m<<k
    if x>n:
        return None
    i = min(x//m,(1<<k)-1)
    y = (x-i*m)<<k
    return (n-y if i%2 else y), (k<table_slots.bit_length())

def stream(k,n,x):
    for _ in range(k):
        x = 2*x if 2*x<=n else 2*n-2*x
    return x

def fixture():
    w1 = [[k*a-7,k*b+1,3,4] for k in (1,2,3) for a,b in ((-1,5),(1,-5),(1,0),(0,1))]
    w2 = [[v-5 for v in row]+[1]*8 for row in ([2,1,1,1],[1,2,1,1])]
    return w1,w2,[[1,0],[0,1],[1,1],[1,-1]],eye(2,4)

def audit():
    w1,w2,lift,read = fixture()
    a,b,cert = compile_net(w1,w2,lift,read)
    # No business test participates in compile_net.
    cases = excess = boundary = 0
    for p in range(1,101):
        for d in range(51):
            fields = [p,d,p+d,p-d]
            orig = forward(w1,w2,fields)
            comp = forward(a,b,[p,d])
            signed = run(a,b,fields)
            assert orig==comp and signed==2*(orig[0]-orig[1])-1
            assert abs(signed)>=1 and (signed>0)==(100*d>20*p)
            assert run(a,b,[p,d,p+d+1,p-d]) is None
            assert run(a,b,[p,d,p+d,p-d+1]) is None
            cases += 1
            excess += int(signed>0)
            boundary += int(100*d==20*p)
    assert all(run(a,b,bad) is None for bad in ((0,0,0,0),(2,-1,1,3),(True,0,1,1)))
    # One corrupted field changes the original first head, even its decision.
    witness = next(([p,d,p+d+t,p-d] for p in range(1,11) for d in range(6)
                    for t in (-10,-1,1,10) if
                    (lambda x:x[0]>x[1])(forward(w1,w2,[p,d,p+d+t,p-d])) != (5*d>p)))
    assert run(a,b,witness) is None
    number = 0
    for k in range(11):
        for m in (1,2,5):
            n = m<<k
            for x in range(n+1):
                assert locate(k,m,x,64,64)==(stream(k,n,x),(1<<k)<=64)
                number += 1
    assert locate(10**9,1,0,64,64) is None and locate(19,1,1,64,64)==(524288,False)
    ceil = 7390000000000 + 500000000 + 34800000000000 + 6000000000000
    build,base = 24000000000000000,11780000000000000
    room = base//100-ceil
    assert base%100==0 and (build+room-1)//room==345
    return dict(W1=w1,W2=w2,input_lift=lift,certificate=cert,reduced=[a,b],cases=cases,excess=excess,
                boundary=boundary,bad_fields_rejected=cases*2+3,
                corrupted=dict(fields=witness,original=forward(w1,w2,witness),
                               ignoring_guard=forward(a,b,witness[:2])),
                fold_checks=number,slack={n:n*room-build for n in [344,345,460]})

if __name__=="__main__":
    print(json.dumps(audit(),default=lambda q:int(q) if q.denominator==1 else str(q),sort_keys=True))
