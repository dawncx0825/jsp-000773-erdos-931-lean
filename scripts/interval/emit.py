"""Recreate the packed interval proofs in JSP773/Cert from the Lean record headers."""
from pathlib import Path
import re,sys,os
from multiprocessing import Pool
from build import matrix,P
from witness import right_inverse

src=Path(__file__).resolve().parents[2]/'JSP773'
records=(src/'DChainRecs.lean').read_text()
def read(i):
    row=re.search(rf'^def r{i} : Rec := (.+)$',records,re.M)[1]
    t=re.search(rf'^def rt{i} : Nat × Nat × Nat := \((.+)\)$',records,re.M)[1]
    data={k: int(v=='true') if v in ('true','false') else int(v) for k,v in re.findall(r'(\w+) := (-?\d+|true|false)',row)}
    rec=[data[k] for k in 'k l Ln Ld op Hn Hd w x y u v I J'.split()]+list(map(int,t.split(',')))
    return row,rec

def emit(i):
    row,rec=read(i)
    M=matrix(rec)
    r=len(M)
    c=len(M[0])
    N=right_inverse(M)
    S=35+c.bit_length()
    npk=[sum(int(a) << (S*j) for j,a in enumerate(column)) for column in N]
    assert len(npk)==c
    qp=[]
    for j,ms in enumerate(M):
        z=sum(int(v)*a for v,a in zip(ms,npk))
        q,rem=divmod(z-(1 << (S*j)),P)
        assert rem==0 and q>=0
        qp.append(q)
    n=max(1, min(r,90000//c))
    ns=f'JSP773.Interval.R{i}'
    code=f"""import JSP773.DCheckSound
-- Generated packed interval certificate. All arithmetic is replayed by the kernel.
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace {ns}
open JSP773.Comp JSP773.DCheck
def row : Rec := {row}
private def N : List Nat := [{', '.join(map(hex,npk))}]
private def Q : List Nat := [{', '.join(map(hex,qp))}]
private theorem hd : headChk row {S} N Q = true := by decide +kernel
private theorem ql : Q.length = {r} := by decide +kernel
private theorem dl : (descs row).length = {r} := by decide +kernel
"""
    for t,lo in enumerate(range(0,r,n)):
        cnt=min(n,r-lo)
        code+=f'private theorem b{t} : blockChk2 row {S} {S-17} {r} N Q {lo} {cnt} = true := by decide +kernel\n'
    code+=f"""theorem checked : ∃ s np qp, CertOK row s np qp := by
  refine ⟨{S}, N, Q, hd, ?_⟩
  rw [ql]
  show ∀ i < {r}, rowChk row {S} {S-17} {r} N Q i = true
  have c0 : ∀ i < 0, rowChk row {S} {S-17} {r} N Q i = true := cover_nil
"""
    for t,lo in enumerate(range(0,r,n)):
        cnt=min(n,r-lo)
        code+=f"  have c{t+1} := cover_step' (lo := {lo}) (n := {cnt}) (hi := {lo+cnt}) rfl c{t}\n    (blockChk2_rows (by rw [dl]; try omega) b{t})\n"
    code+=f'  exact c{t+1}\nend {ns}\n'
    dest=src/'Cert'/f'Interval{i:04}.lean'
    temp=dest.with_suffix('.tmp')
    temp.write_text(code)
    temp.replace(dest)
    return i,r,c
if __name__=='__main__':
    args=list(map(int,sys.argv[1:])) or [0,1623,4]
    lo,hi,w=args
    assert 0<=lo<hi<=1623
    with Pool(w) as pool:
        for i,r,c in pool.imap_unordered(emit,range(lo,hi)):
            print(i,r,c,flush=True)
