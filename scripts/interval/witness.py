import json, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from build import matrix,P
def right_inverse(M):
    A=np.array(M,dtype=np.int64)%P
    r,c=A.shape
    E=A.copy()
    piv=[]; row=0
    for col in range(c):
        if row==r: break
        nz=np.nonzero(E[row:,col])[0]
        if len(nz)==0: continue
        p=row+nz[0]
        E[[row,p]]=E[[p,row]]
        inv=pow(int(E[row,col]),P-2,P)
        E[row]=E[row]*inv%P
        others=np.nonzero(E[:,col])[0]
        for o in others:
            if o!=row: E[o]=(E[o]-E[o,col]*E[row])%P
        piv.append(col); row+=1
    assert row==r, "not full row rank"
    Ssub=A[:,piv]  # r x r invertible
    # invert Ssub mod P
    aug=np.concatenate([Ssub,np.eye(r,dtype=np.int64)],axis=1)
    for i in range(r):
        p=i+np.nonzero(aug[i:,i])[0][0]
        aug[[i,p]]=aug[[p,i]]
        aug[i]=aug[i]*pow(int(aug[i,i]),P-2,P)%P
        for o in np.nonzero(aug[:,i])[0]:
            if o!=i: aug[o]=(aug[o]-aug[o,i]*aug[i])%P
    Inv=aug[:,r:]
    N=np.zeros((c,r),dtype=np.int64); N[piv,:]=Inv
    return N
def bits(n): return n.bit_length()
if __name__=="__main__":
    recs=json.load(open(sys.argv[1])); idx=int(sys.argv[2])
    M=matrix(recs[idx]); r,c=len(M),len(M[0])
    N=right_inverse(M)
    Mi=[[int(v) for v in row] for row in M]; Ni=[[int(v) for v in row] for row in N]
    S=2*17+(c).bit_length()+1
    npk=[sum(Ni[kk][j]<<(S*j) for j in range(r)) for kk in range(c)]
    qp=[]
    for i in range(r):
        tot=sum(Mi[i][kk]*npk[kk] for kk in range(c))
        q,rem=divmod(tot-(1<<(S*i)),P)
        assert rem==0 and q>=0
        qp.append(q)
    json.dump({"rec":recs[idx],"r":r,"c":c,"S":S,"np":[hex(x) for x in npk],"qp":[hex(x) for x in qp]},open(sys.argv[3],"w"))
    print("ok",r,c,S)
