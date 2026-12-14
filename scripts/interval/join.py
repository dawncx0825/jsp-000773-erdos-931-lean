"""Both polar configurations for the same interval need the same packed witness."""
from pathlib import Path
import re
src=Path(__file__).resolve().parents[2]/'JSP773'
links=(src/'DTwoLinks.lean').read_text()
groups=re.findall(r'^structure Links_(\d+)_(\d+) : Prop where\n(.*?)\n\ntheorem two_',links,re.S|re.M)
assert len(groups)==410
rank=[]
small=[]
final=['import JSP773.PairReduction','import JSP773.TriAll48','import JSP773.TriAll96','import JSP773.DFiniteClosed']
merge=['namespace JSP773.DFiniteSlope']
combine=['theorem linksClosed : LinkInputs where']
for k,l,body in groups:
    merge.append(f'private theorem linked_{k}_{l} : Links_{k}_{l} where')
    combine.append(f'  p{k}_{l} := linked_{k}_{l}')
    for pole,tag,idx in re.findall(r'^  (one|two)_([rs])(\d+) : ',body,re.M):
        if tag=='s':
            term=f'TriLink.{pole}_s{idx}'
            if pole=='one':small.append(int(idx))
        elif idx=='1623':
            assert pole=='two'
            term='two1623'
        else:
            if pole=='one':rank.append(int(idx))
            term=f'exclude{idx}.'+('1' if pole=='one' else '2')
        merge.append(f'  {pole}_{tag}{idx} := {term}')
    merge.append('')
merge+=combine
assert sorted(rank)==list(range(1623))
assert sorted(small)==list(range(144))
for a in range(0,1623,32):
    name=f'IRows{a:04}'
    final.append('import JSP773.'+name)
    rows=range(a,min(a+32,1623))
    lines=['import JSP773.DRecordTwo']+[f'import JSP773.Cert.Interval{i:04}' for i in rows]
    lines+=['','namespace JSP773.DFiniteSlope','open JSP773.DChain']
    for i in rows:
        lines+=['',f'theorem exclude{i} : RankExcl ℂ Recs.r{i} ∧ TwoLink Recs.r{i}.k Recs.r{i}.l (recLink Recs.r{i}) :=',
            f'  both_of_packed (t := Recs.rt{i}) (by decide +kernel) Interval.R{i}.checked',
            f'#check exclude{i}',f'#print axioms exclude{i}']
    (src/f'{name}.lean').write_text('\n'.join(lines+['end JSP773.DFiniteSlope','']))
merge+=["","theorem unequal_closed (k ℓ : ℕ) (hl : 3 ≤ ℓ) (hk : ℓ < k) : Both k ℓ :=",
        "  unequal_ranked linksClosed shortClosed k ℓ hl hk",
        "", "#check unequal_closed", "#print axioms unequal_closed",
        "", "theorem erdos931_unequal (k ℓ : ℕ) (hl : 3 ≤ ℓ) (hk : ℓ < k) :",
        "    (Sol k ℓ).Finite :=",
        "  finite_of_pair hl hk.le (unequal_closed k ℓ hl hk)",
        "#check erdos931_unequal", "#print axioms erdos931_unequal",
        '','theorem erdos931_of_equal (eq : ∀ k : ℕ, 3 ≤ k → Both k k) : Erdos931Statement :=',
        '  erdos931_finite eq linksClosed','','#check linksClosed','#print axioms linksClosed',
        '#check erdos931_of_equal','#print axioms erdos931_of_equal','end JSP773.DFiniteSlope','']
(src/'DLinksClosed.lean').write_text('\n'.join(final+['']+merge))
