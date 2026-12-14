"""Emit one Lean certificate file per slope, from a slope list.

usage: python3 genall.py --list slopes.json --out DIR [--prefix S] [--jobs 4]

slopes.json is a JSON list of [k, l, q, p] (extra fields ignored).  One file
DRank43<prefix><k>_<l>_<q>_<p>.lean per slope, namespace JSP773.R43.<same>, each
with its own `cert : RankCert ...`.  Writes <out>/manifest.json: name, k, l, q, p,
nc, bytes, seconds.
"""
import json, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
from functools import lru_cache
from gen43 import side_cert, tuple_cert, lst, lst2

@lru_cache(None)
def sx(K, u): return side_cert(K, u, True, False)
@lru_cache(None)
def sy(L, v): return side_cert(L, v, False, True)

TMPL = """import JSP773.DRank43Comp
import JSP773.DRank43Thm
set_option maxRecDepth 100000
namespace JSP773.R43.{name}
open JSP773.Comp JSP773.Comp43 JSP773.DRank43 Polynomial
private def PhiX : List (List Nat) := {phx}
private def PhiX' : List (List Nat) := {phx_}
private def qX : List Nat := {qx}
private def PhiY : List (List Nat) := {phy}
private def PhiY' : List (List Nat) := {phy_}
private def qY : List Nat := {qy}
private def g3 : List (Nat × Nat × Nat) := {g3}
private def np : List Nat := {np}
private def qp : List Nat := {qp}
private theorem sideX : sideOk {K} {pix} 1 2 {nx} PhiX PhiX' qX = true := by decide +kernel
private theorem sideY : sideOk {L} {piy} 2 1 {ny} PhiY PhiY' qY = true := by decide +kernel
private theorem tup : tupleOk {K} {L} {u} {v} {q} {p} {r0} {a0} {b0} PhiX PhiY g3 np qp = true := by decide +kernel
private theorem cert : RankCert {K} {L} {u} {v} {q} {p} :=
  ⟨{r0}, {a0}, {b0}, PhiX, PhiX', PhiY, PhiY', qX, qY, np, qp, g3, sideX, sideY, tup⟩
theorem witness : ∃ u v, RankCert ({k}-1) ({l}-1) u v {q} {p} := ⟨_, _, cert⟩
end JSP773.R43.{name}
"""

def emit(args):
    k, l, q, p, outdir, prefix = args
    t0 = time.time()
    t = tuple_cert(k, l, q, p, sx, sy)
    K, L = k - 1, l - 1
    X, Y = sx(K, t['u']), sy(L, t['v'])
    name = f"{prefix}{k}_{l}_{q}_{p}"
    src = TMPL.format(name=name, k=k, l=l, phx=lst2(X['Phi']), phx_=lst2(X['Phi_']), qx=lst(X['qp']),
                      phy=lst2(Y['Phi']), phy_=lst2(Y['Phi_']), qy=lst(Y['qp']),
                      g3=lst(['(%d, %d, %d)' % g for g in t['g3']]), np=lst(t['np']), qp=lst(t['qp']),
                      K=K, L=L, pix=X['pi'], nx=X['n'], piy=Y['pi'], ny=Y['n'],
                      u=t['u'], v=t['v'], q=q, p=p, r0=t['p0'][0], a0=t['p0'][1], b0=t['p0'][2])
    open(os.path.join(outdir, f"DRank43{name}.lean"), 'w').write(src)
    return dict(name=name, k=k, l=l, q=q, p=p, nc=len(t['g3']), bytes=len(src),
                seconds=round(time.time() - t0, 2))

if __name__ == "__main__":
    a = dict(zip(sys.argv[1::2], sys.argv[2::2]))
    slopes = json.load(open(a['--list']))
    outdir = a['--out']
    prefix = a.get('--prefix', 'S')
    jobs = int(a.get('--jobs', 4))
    os.makedirs(outdir, exist_ok=True)
    work = [(t[0], t[1], t[2], t[3], outdir, prefix) for t in slopes]
    t0 = time.time()
    with Pool(jobs) as P:
        man = []
        for i, r in enumerate(P.imap_unordered(emit, work, chunksize=4)):
            man.append(r)
            if (i + 1) % 25 == 0:
                print(f"{i+1}/{len(work)} {round(time.time()-t0)}s", flush=True)
    json.dump(man, open(os.path.join(outdir, 'manifest.json'), 'w'))
    print(f"{len(man)} files, {sum(m['bytes'] for m in man)/1e6:.1f} MB source, "
          f"{round(time.time()-t0)}s wall")
