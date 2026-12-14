# Structured certificate for §4.3 on Lean's rep-point rows. Own code.
import json, sys
from math import comb
from linalgp import rref_pivots
try:
    from flint import nmod_mat          # only tuple_data's rank check uses it
except ImportError:                      # pragma: no cover
    nmod_mat = None
P=100003
def inv(x): return pow(x%P,P-2,P)
def side(K,par,pL,pH,divW):
    """K grid, par = parity class index offset pi (0/1) of the basis, n rep points.
    Returns n, X,W lists, Phi (n x n), E1, E2 exponent lists."""
    pass
def rep_n(K,u): return (K+2-u%2)//2
def grid(K,n):
    X=[(2*t-K)%P for t in range(n)]
    W=[((-1)**t*comb(K,t))%P for t in range(n)]
    return X,W
def orthopolys(K,wt_full,deg):
    # monic orthogonal polys wrt weights on full grid X=2t-K, t=0..K ; return coeff lists
    Xf=[(2*t-K)%P for t in range(K+1)]
    def ev(c,x):
        r=0
        for a in reversed(c): r=(r*x+a)%P
        return r
    def ip(c1,c2): return sum(wt_full[t]*ev(c1,Xf[t])*ev(c2,Xf[t]) for t in range(K+1))%P
    U=[[1]]
    nrm=[ip(U[0],U[0])]
    for i in range(1,deg+1):
        c=[0]+U[-1]
        if i>=2:
            f=nrm[-1]*inv(nrm[-2])%P
            prev=U[-2]+[0,0]
            c=[(c[j]-f*prev[j])%P for j in range(len(c))]
        U.append(c); nrm.append(ip(c,c)); assert nrm[-1]!=0
    return U,ev
def sidedata(K,u,divW,wsq):
    """X side: divW=True (Phi_at = m_t U(X_t)/W_t, weight 1); Y side: divW=False, weight W^2."""
    n=rep_n(K,u); X,W=grid(K,n)
    pi=(u+K)%2 if divW else u%2
    Wf=[((-1)**t*comb(K,t))%P for t in range(K+1)]
    wt=[w*w%P for w in Wf] if wsq else [1]*(K+1)
    U,ev=orthopolys(K,wt,pi+2*(n-1))
    Phi=[]
    for a in range(n):
        c=U[pi+2*a]; row=[]
        for t in range(n):
            m=1 if X[t]==0 else 2
            v=m*ev(c,X[t])%P
            if divW: v=v*inv(W[t])%P
            row.append(v)
        Phi.append(row)
    return n,X,W,pi,Phi
def xi(Phi,X,W,n,pw,a):
    return [sum(Phi[al][t]*pow(W[t],pw,P)*pow(X[t],a,P) for t in range(n))%P for al in range(n)]
def check_side(K,u,divW,wsq,pL,pH):
    n,X,W,pi,Phi=sidedata(K,u,divW,wsq)
    ok=rref_pivots(Phi,P)[0]==n
    top=K-pi
    for al in range(n):
        v1=xi(Phi,X,W,n,pL,pi+2*al)
        v2=xi(Phi,X,W,n,pH,top-2*al)
        ok&= v1[al]!=0 and all(v1[b]==0 for b in range(al+1,n))
        ok&= v2[al]!=0 and all(v2[b]==0 for b in range(al))
    return ok
if __name__=="__main__":
    bad=[]
    for K in range(1,40):
        for u in range(2):
            if not check_side(K,u,True,False,1,2): bad.append(('X',K,u))
            if not check_side(K,u,False,True,2,1): bad.append(('Y',K,u))
    print('bad',bad)

def best_cut(K,L,q,p):
    D=[(r-1)*K*q+(2-r)*L*p-q-p for r in range(4)]
    opts=[]
    for u in range(2):
        for v in range(2):
            best=None
            for r in range(4):
                a0=(u-K*r)%2
                for b in range((v-L*(3-r))%2, 10**6, 2):
                    t=D[r]-b*p-q*a0
                    if t<=0: break
                    c=(t-1)%(2*q)+1
                    if best is None or c<best[0]:
                        m=(t-c)//(2*q); best=(c,(r,a0+2*m,b))
            if best: opts.append((best[0],u,v,best[1]))
    return D,sorted(opts)
def tuple_data(k,l,q,p,full=False):
    K,L=k-1,l-1
    D,opts=best_cut(K,L,q,p)
    for cut,u,v,p0 in opts:
        nx,Xx,Wx,pix,Phx=sidedata(K,u,True,False)
        ny,Xy,Wy,piy,Phy=sidedata(L,v,False,True)
        sl=lambda r,a,b: D[r]-a*q-b*p
        D1={(al,be) for al in range(nx) for be in range(ny) if sl(1,pix+2*al,piy+2*be)>cut}
        U2={(al,be) for al in range(nx) for be in range(ny) if sl(2,K-pix-2*al,L-piy-2*be)>cut}
        Cm=sorted((al,be) for al in range(nx) for be in range(ny) if (al,be) not in D1|U2)
        G3=[]
        for r in (0,3):
            for a in range((u-K*r)%2, 4*k, 2):
                if sl(r,a,0) <= cut: break
                for b in range((v-L*(3-r))%2, 4*l, 2):
                    if sl(r,a,b)<=cut: break
                    G3.append((r,a,b))
        cache={}
        def XI(r,a):
            if (r,a) not in cache: cache[(r,a)]=(xi(Phx,Xx,Wx,nx,r,a))
            return cache[(r,a)]
        cacheY={}
        def ET(r,b):
            if (r,b) not in cacheY: cacheY[(r,b)]=xi(Phy,Xy,Wy,ny,3-r,b)
            return cacheY[(r,b)]
        rk=-1
        if Cm:
            M=[[XI(r,a)[al]*ET(r,b)[be]%P for (r,a,b) in G3] for (al,be) in Cm]
            rk=nmod_mat(M,P).rank() if G3 else 0
        res=dict(cut=cut,u=u,v=v,p0=p0,nx=nx,ny=ny,cm=len(Cm),g3=len(G3),ok=(not Cm) or rk==len(Cm))
        if full:
            cols=[(1,pix+2*al,piy+2*be) for (al,be) in D1]+[(2,K-pix-2*al,L-piy-2*be) for (al,be) in U2]+G3
            F=[[pow(Wx[t],r,P)*pow(Xx[t],a,P)*pow(Wy[s],3-r,P)*pow(Xy[s],b,P)%P for (r,a,b) in cols] for t in range(nx) for s in range(ny)]
            res['fullrank']=nmod_mat(F,P).rank(); res['rows']=nx*ny
        if res['ok']: return res
    return None
