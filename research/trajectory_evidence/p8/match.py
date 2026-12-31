from itertools import product
for n,h,s,k in product(range(81),range(9),range(4),range(4)):
    arcs = [(i,j,[0,1,-1][n // (3**(2*i+j)) % 3]) for i,j in product(range(2),repeat=2) if n // (3**(2*i+j))%3]
    for i in range(2):
        costs=[]
        status=0
        def visit(origin,node,c,ticks):
            global status
            if node==i:
                status=max(status,h//(3**origin)%3)
                if (s>>origin)&1:
                    costs.append(c)
            if ticks:
                for u,v,w in arcs:
                    if node==u:
                        visit(origin,v,c+w,ticks-1)
        for j in range(2): visit(j,j,j,k)
        print('g',n,h,s,k,i,min(costs,default=999),status,k*len(arcs),sep=',')
jobs = [(0,0,0,0,False),(1,2,0,4,True),(3,0,1,6,False),(0,1,7,2,True),(2,1,1,0,True)]
for js in product(jobs,repeat=3):
    A = [c+f for c,f,*_ in js]
    B = [b+t*d for _,_,b,t,d in js]
    Bfull = [b+t for _,_,b,t,d in js]
    longest=max(2+sum(A[:i])+js[i][0]+sum(B[i:]) for i in range(3))
    print('t',sum(A+B),sum(A+Bfull),2+sum(A),longest,sep=',')
for n in range(256):
    tiny=(n>>4)&3 == (n>>6)&3
    state=1
    code=0
    for i in (1,0,1,1):
        offset=2*state+i
        code=code*2+((n>>(4+offset))&1)
        state=(n>>offset)&1
    print('m',n,int(tiny),code,sep=',')
