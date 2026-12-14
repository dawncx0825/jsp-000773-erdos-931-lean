"""Emit the complete strict-cut exceptions. Lean checks all arithmetic and list coverage."""
import csv, json, re
from pathlib import Path
from collections import defaultdict,Counter
top=Path(__file__).resolve().parents[2]
src=top/'JSP773'
def witness(k,l,q,p,w):
    A=k-1;B=l-1
    C=[0]*4
    for r in range(w+1):
        for b in range(B):
            d=q*((r-w+2)*A-(w-2))+p*((w-r-1)*B-1-b)
            if d<=0:break
            idx=0
            for s in range(w+1):
                a=b+(r-s)*B
                hi=min(((s-r)*A-int(s>=r))//(2*p),(B-1-a)//(2*q))
                idx+=max(0,1+hi+a//(2*q))
            v=(b+B*(w-r))%2
            for u in (0,1):
                C[2*u+v]+=max(0,(d-w*q*idx-q*((u-A*r)%2)+2*q-1)//(2*q))
    for u in [0,1]:
        for v in [0,1]:
            if C[2*u+v]>((k+1-u)//2)*((l+1-(v+B*w)%2)//2):return u,v
    raise AssertionError((k,l,q,p,w,C))
rows=[tuple(map(int,i)) for i in re.findall(r'row_(\d+)_(\d+) : ∀ k : ℕ, \d+ ≤ k → k ≤ (\d+) → ShortNeed',(src/'DV7.lean').read_text())]
cells={(k,l):[] for l,a,b in rows for k in range(a,b+1)}
assert len(cells)==2325
ranks=set()
for r in csv.DictReader((top/'audit/pending.csv').open()):
    k,l,q,p=map(int,[r[t] for t in 'klqp'])
    if (k,l) not in cells:continue
    if r['route']=='rank':
        key=f'S{k}_{l}_{q}_{p}'
        ranks.add(key)
        method=f'removeRank R43.{key}.witness'
    else:
        w={'cubic':3,'quartic':4}[r['route']]
        u,v=witness(k,l,q,p,w)
        method=f'removeCount (A := {k-1}) (B := {l-1}) {w} {w-2} {u} {v} (by decide +kernel) (by decide +kernel)'
    cells[k,l].append((q,p,method))
assert len(ranks)==1751 and sum(map(len,cells.values()))==4830
assert ranks==set(json.loads((top/'scripts/rank/mixed.json').read_text()))
header=['import JSP773.DShortReplay']
ns=['','namespace JSP773.DFiniteSlope','']
end=['','end JSP773.DFiniteSlope','']
def cell(k,l):
    xs=cells[k,l]
    assert xs
    proof=[f'theorem cell_{k}_{l} : ShortNeed {k} {l} := by',
      f'  refine replayCell (by decide) [{", ".join(f"({q},{p})" for q,p,_ in xs)}] (by decide +kernel) ?_',
      '  intro q p h','  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h',
      '  rcases h with '+' | '.join(['⟨rfl,rfl⟩']*len(xs))]
    for _,_,t in xs:proof.append('  · exact '+t)
    return proof+['']
imports=['import JSP773.DRanksClosed']
glue=[]
fields=['theorem shortClosed : V7Inputs where']
chunk=0
batch=[]
def flush():
    global batch,chunk
    if not batch:return
    name=f'DCells{chunk:03}'
    head=header+[f'import JSP773.Cert.DRank43S{k}_{l}_{q}_{p}' for k,l in batch for q,p,t in cells[k,l] if t.startswith('removeRank')]
    body=[z for k,l in batch for z in cell(k,l)]
    (src/(name+'.lean')).write_text('\n'.join(head+ns+body+end))
    imports.append('import JSP773.'+name)
    batch=[];chunk+=1
for l,a,b in rows:
    fields.append(f'  row_{l}_{a} k lo hi := by')
    for i in range(a,b+1,12):
        h=min(i+11,b)
        for k in range(i,h+1):
            if sum(len(cells[t]) for t in batch)+len(cells[k,l])>35:flush()
            batch.append((k,l))
        glue += [f'private theorem cells_{l}_{i} (k : ℕ) (lo : {i} ≤ k) (hi : k ≤ {h}) : ShortNeed k {l} := by','  interval_cases k']
        glue += [f'  · exact cell_{k}_{l}' for k in range(i,h+1)]
        if h<b:fields += [f'    by_cases h{i} : k ≤ {h}',f'    · exact cells_{l}_{i} k (by omega) h{i}']
        else:fields += [f'    exact cells_{l}_{i} k (by omega) hi']
flush()
fields+=['','theorem erdos931_finite (eq : ∀ k : ℕ, 3 ≤ k → Both k k) (links : LinkInputs) : Erdos931Statement :=','  erdos931_ranked eq links shortClosed','#check shortClosed','#print axioms shortClosed','#check erdos931_finite','#print axioms erdos931_finite']
(src/'DFiniteClosed.lean').write_text('\n'.join(imports+ns+glue+fields+end))
print(len(cells),'cells in',chunk,'modules,',len(ranks),'additional rank certificates')
