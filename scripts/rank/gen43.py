# Generator of §4.3 structured certificates (own code). Emits Lean data mirroring Comp43.
import json, sys, numpy as np
from math import comb
from linalgp import rref_pivots, inv_modp
from struct43 import sidedata, best_cut, rep_n
P=100003; S=48
def Wn(K,t): return ((-1)**t*comb(K,t))%P
def Xn(K,t): return (2*t+P-K)%P
def vecs(K,e,n,amax):
    # V[t][a] = Wn^e Xn^a mod P
    V=np.zeros((n,amax),dtype=np.int64)
    for t in range(n):
        w=pow(Wn(K,t),e,P); x=Xn(K,t); c=w
        for a in range(amax): V[t,a]=c; c=c*x%P
    return V
def xi(Phi,K,e,n,amax):  # [alpha][a]
    return (np.array(Phi,dtype=np.int64) @ vecs(K,e,n,amax)) % P   # sums < 108*1e10 fits
def packrow(row):
    s=0
    for j,x in enumerate(row): s+=int(x)<<(S*j)
    return s
def inv_cert(rows, N):  # rows r x c (lists), N c x r ; returns np, qp
    np_=[packrow(N[k]) for k in range(len(N))]
    qp=[]
    for i,row in enumerate(rows):
        d=sum(int(a)*b for a,b in zip(row,np_))-(1<<(S*i))
        assert d%P==0; qp.append(d//P)
    return np_,qp
def side_cert(K,par,divW,wsq):
    # par: u for X (divW) ; v for Y
    n,X,W,pi,Phi=sidedata(K,par,divW,wsq)
    Phi_=inv_modp(Phi,P)
    # check Phi' * Phi = I : rows = Phi', N = Phi
    np_,qp=inv_cert(Phi_,Phi)
    return dict(K=K,pi=pi,n=n,Phi=Phi,Phi_=Phi_,qp=qp)
def tuple_cert(k,l,q,p,sx_cache,sy_cache):
    K,L=k-1,l-1
    D,opts=best_cut(K,L,q,p)
    for cut,u,v,p0 in opts:
        sx=sx_cache(K,u); sy=sy_cache(L,v)
        nx,ny=sx['n'],sy['n']; pix=(u+K)%2; piy=v%2
        sl=lambda r,a,b: (r-1)*K*q+(2-r)*L*p-q-p-a*q-b*p
        s0=sl(*p0); assert s0==cut
        cellsl=[(al,be) for al in range(nx) for be in range(ny)
                if sl(1,pix+2*al,piy+2*be)<=s0 and sl(2,K-pix-2*al,L-piy-2*be)<=s0]
        nc=len(cellsl)
        if nc==0: return dict(u=u,v=v,p0=p0,g3=[],np=[],qp=[])
        cand=[]
        for r in (0,3):
            bs=(v-L*(3-r))%2
            for a in range((u-K*r)%2, 4*k, 2):
                if sl(r,a,bs)<=s0: break
                for b in range(bs, 4*l, 2):
                    if sl(r,a,b)<=s0: break
                    cand.append((r,a,b))
        cand.sort(key=lambda g:(g[1],g[2],g[0]))
        amx=max(g[1] for g in cand)+1; amy=max(g[2] for g in cand)+1
        X0=xi(sx['Phi'],K,0,nx,amx); X3=xi(sx['Phi'],K,3,nx,amx)
        Y3=xi(sy['Phi'],L,3,ny,amy); Y0=xi(sy['Phi'],L,0,ny,amy)
        def col(g):
            r,a,b=g
            if r==0: return [int(X0[al,a]*Y3[be,b]%P) for al,be in cellsl]
            return [int(X3[al,a]*Y0[be,b]%P) for al,be in cellsl]
        # greedy pivot selection in chunks
        chosen=[]; cur=None; rank=0
        i=0
        while rank<nc and i<len(cand):
            chunk=cand[i:i+max(4*nc,64)]; i+=len(chunk)
            cols=chosen+chunk
            rk,piv=rref_pivots([list(x) for x in zip(*[col(g) for g in cols])],P)
            chosen=[cols[j] for j in piv]; rank=rk
        if rank<nc: continue
        Q=[list(x) for x in zip(*[col(g) for g in chosen])]  # rows=cells
        N=inv_modp(Q,P)
        np_,qp=inv_cert(Q,N)
        return dict(u=u,v=v,p0=p0,g3=chosen,np=np_,qp=qp,nc=nc)
    return None
def lst(xs): return '[' + ', '.join(str(x) for x in xs) + ']'
def lst2(xss): return '[' + ',\n  '.join(lst(r) for r in xss) + ']'
