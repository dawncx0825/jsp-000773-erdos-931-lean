import JSP773.TriC6Core
import JSP773.Cert.TriC0HighData

/-!
# `triple-high` (ρ ∈ (4/3, 3/2)): the kernel replay of the falling-factorial check (plan_C §1.6, T12)

`JSP773.Cert.TriC0HighData` supplies `certHigh`.  The check is
`JSP773.TriC6.descOK`: for every `B_k`, the bivariate integer polynomial

  `Σ z·(w!/∏(ν−1)!)·(∏_{ν∈c}(x)_ν ∏_{ν∈d}(y)_ν − x^{Σc} y^{Σd})`

is zero.  Verified in Python first for all the `B_k` of `src/data/jets-17-4.json`
(0 failures), then replayed here chunk by chunk along the 7 `jets` blocks of the generated
data module and glued back by `descOK_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC6

open JSP773.TriC0

set_option maxRecDepth 2000000 in
private theorem descHigh0 : descOK 17 jetsHigh_0 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh1 : descOK 17 jetsHigh_1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh2 : descOK 17 jetsHigh_2 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh3 : descOK 17 jetsHigh_3 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh4 : descOK 17 jetsHigh_4 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh5 : descOK 17 jetsHigh_5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descHigh6 : descOK 17 jetsHigh_6 = true := by decide +kernel

/-- **Certificate (`decide +kernel`): the falling-factorial identity of plan_C §1.6** holds for
every `B_k` of `triple-high`. -/
theorem certDescOK_high : certDescOK certHigh = true := by
  show descOK 17 (jetsHigh_0 ++
    jetsHigh_1 ++
    jetsHigh_2 ++
    jetsHigh_3 ++
    jetsHigh_4 ++
    jetsHigh_5 ++
    jetsHigh_6) = true
  simp only [descOK_append, descHigh0, descHigh1, descHigh2, descHigh3, descHigh4, descHigh5, descHigh6, Bool.and_self]

end JSP773.TriC6
