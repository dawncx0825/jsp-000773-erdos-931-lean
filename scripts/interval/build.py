# My own builder of the Appendix-D rank matrix (mirrors the Lean definition in Sample.lean).
import json,sys
from math import gcd, comb
P=100003
def fdiv(a,b): return a//b  # python floor div, b>0
def columns(rec):
    k,l,Ln,Ld,op,Hn,Hd,w,x,y,u,v,I,J,r,a,b=rec
    A,B=k-1,l-1
    cols=[]
    for d in range(w+1):
        c=(d-x)*A-x-I
        e=(w-d-y)*B-y-J
        hmax=e+max(c,0)
        h=(v-B*(w-d))%2
        while h<=hmax:
            gmax=min(c+fdiv((e-h)*Ln,Ld), c+fdiv((e-h)*Hn,Hd))
            g=(u-A*d)%2
            while g<=gmax:
                lf=(c-g)*Ld+(e-h)*Ln
                rt=(c-g)*Hd+(e-h)*Hn
                if lf>=0 and rt>=0 and lf*Hd+rt*Ld>0 and (op or lf>0):
                    cols.append((d,g,h))
                g+=2
            h+=2
    return cols
def cons(w,x,y,i,j):
    t=[]
    for uu in range(1,w):
        for vv in range(1,w):
            if gcd(uu,vv)!=1: continue
            for hh in range(w-(x+i)*uu-(y+j)*vv):
                t.append([comb(rr,hh)*pow(uu,rr,P)*pow(vv,w-rr,P)%P for rr in range(w+1)])
    if len(t)>w:
        return [[1 if a==bb else 0 for bb in range(w+1)] for a in range(w+1)]
    return t
def side(k,parity,exps,pows,j):
    pp=(parity+j)%2
    n=(k+1-pp)//2
    rows=[]
    for t in range(n):
        X=(2*t+1-k)%P
        W=comb(k-1,t)%P
        if t%2: W=(P-W)%P
        rows.append([pow(W,pw,P)*pow(X,max(0,ex-j),P)*comb(ex,j)%P for ex,pw in zip(exps,pows)])
    return rows
def matrix(rec):
    k,l,Ln,Ld,op,Hn,Hd,w,x,y,u,v,I,J,r,a,b=rec
    cols=columns(rec)
    ds=[c[0] for c in cols]; gs=[c[1] for c in cols]; hs=[c[2] for c in cols]
    M=[]
    for i in range(w-x-y):
        R=side(k,u,gs,ds,i)
        for j in range(w-x-y-i):
            S=side(l,v,hs,[w-d for d in ds],j)
            for crow in cons(w,x,y,i,j):
                for ra in R:
                    for sb in S:
                        M.append([ra[t]*sb[t]%P*crow[ds[t]]%P for t in range(len(cols))])
    return M
if __name__=="__main__":
    recs=json.load(open(sys.argv[1])); idx=int(sys.argv[2])
    M=matrix(recs[idx]); print(len(M),len(M[0]))
