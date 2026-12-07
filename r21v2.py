# v2: b_0 fixed to tr(y) by the (uy,u^-1 z) symmetry. independent re-derivation: which 3-dim X'' (orbits under scaling+Frobenius, field 0x11d) admit a 14-term doubled-Fano decomposition of Tr(xyz)|X''
import sys,subprocess,itertools,os
POLY=0x11d;N=256
def mul(a,b):
    p=0
    while b:
        if b&1:p^=a
        b>>=1;a<<=1
        if a&N:a^=POLY
    return p
inv=[0]*N
for a in range(1,N):
    for b in range(1,N):
        if mul(a,b)==1: inv[a]=b
def tr(a):
    t=0;x=a
    for _ in range(8):t^=x;x=mul(x,x)
    assert t in(0,1);return t
def span(B):
    S={0}
    for b in B:S|={s^b for s in S}
    return frozenset(S)
seen=set();reps=[]
for a in range(2,N):
    for b in range(a+1,N):
        S=span([1,a,b])
        if len(S)!=8 or S in seen:continue
        reps.append(S)
        for u in S-{0}:
            T=frozenset(mul(inv[u],s) for s in S)
            for _ in range(8):
                seen.add(T);T=frozenset(mul(t,t) for t in T)
print("orbits",len(reps),flush=True)
def cnf(S,fn):
    B=[]
    for s in sorted(S):
        if s and s not in span(B): B.append(s)
    nv=[0];cl=[]
    def new():nv[0]+=1;return nv[0]
    b=[[new() for _ in range(8)] for _ in range(14)];c=[[new() for _ in range(8)] for _ in range(14)]
    pr={(j,k,l):new() for j in range(14) for k in range(8) for l in range(8)}
    for (j,k,l),t in pr.items():
        cl+= [[-t,b[j][k]],[-t,c[j][l]],[t,-b[j][k],-c[j][l]]]
    for k in range(8): cl.append([b[0][k] if tr(1<<k) else -b[0][k]])
    pat=[m for m in range(1,8) for _ in (0,1)]
    for cc in range(1,8):
        x=0
        for i in range(3):
            if cc>>i&1:x^=B[i]
        act=[j for j in range(14) if bin(pat[j]&cc).count('1')&1]
        assert len(act)==8
        for k in range(8):
            for l in range(8):
                val=tr(mul(mul(x,1<<k),1<<l))
                lits=[pr[j,k,l] for j in act]
                # xor of 8 lits = val : direct encoding 128 clauses
                for bits in range(256):
                    if bin(bits).count('1')%2==(1-val)%2 and True:
                        pass
                # forbid assignments with wrong parity
                for bits in range(256):
                    par=bin(bits).count('1')&1
                    if par!=val:
                        cl.append([(-lits[i] if bits>>i&1 else lits[i]) for i in range(8)])
    with open(fn,'w') as f:
        f.write(f"p cnf {nv[0]} {len(cl)}\n")
        for C in cl:f.write(" ".join(map(str,C))+" 0\n")
    return B

if __name__=="__main__":
    import sys
    from pysat.solvers import Cadical153
    idx=int(sys.argv[1]);import time
    fn=f"/tmp/o{idx}.cnf";cnf(reps[idx],fn)
    cl=[];nv=0
    for line in open(fn).read().split("\n")[1:]:
        if line.strip():cl.append([int(x) for x in line.split()[:-1]])
    t=time.time();s=Cadical153(bootstrap_with=cl);r=s.solve()
    print(idx,"SAT" if r else "UNSAT",round(time.time()-t,1),flush=True)
