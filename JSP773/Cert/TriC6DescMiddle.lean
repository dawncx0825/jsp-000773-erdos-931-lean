import JSP773.TriC6Core
import JSP773.Cert.TriC0MiddleData

/-!
# `triple-middle` (ρ ∈ [5/4, 4/3]): the kernel replay of the falling-factorial check (plan_C §1.6, T12)

`JSP773.Cert.TriC0MiddleData` supplies `certMiddle`.  The check is
`JSP773.TriC6.descOK`: for every `B_k`, the bivariate integer polynomial

  `Σ z·(w!/∏(ν−1)!)·(∏_{ν∈c}(x)_ν ∏_{ν∈d}(y)_ν − x^{Σc} y^{Σd})`

is zero.  Verified in Python first for all the `B_k` of `src/data/jets-18-4.json`
(0 failures), then replayed here chunk by chunk along the 8 `jets` blocks of the generated
data module and glued back by `descOK_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC6

open JSP773.TriC0

set_option maxRecDepth 2000000 in
private theorem descMiddle0 : descOK 18 jetsMiddle_0 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle1 : descOK 18 jetsMiddle_1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle2 : descOK 18 jetsMiddle_2 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle3 : descOK 18 jetsMiddle_3 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle4 : descOK 18 jetsMiddle_4 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle5 : descOK 18 jetsMiddle_5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle6 : descOK 18 jetsMiddle_6 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descMiddle7 : descOK 18 jetsMiddle_7 = true := by decide +kernel

/-- **Certificate (`decide +kernel`): the falling-factorial identity of plan_C §1.6** holds for
every `B_k` of `triple-middle`. -/
theorem certDescOK_middle : certDescOK certMiddle = true := by
  show descOK 18 (jetsMiddle_0 ++
    jetsMiddle_1 ++
    jetsMiddle_2 ++
    jetsMiddle_3 ++
    jetsMiddle_4 ++
    jetsMiddle_5 ++
    jetsMiddle_6 ++
    jetsMiddle_7) = true
  simp only [descOK_append, descMiddle0, descMiddle1, descMiddle2, descMiddle3, descMiddle4, descMiddle5, descMiddle6, descMiddle7, Bool.and_self]

end JSP773.TriC6
