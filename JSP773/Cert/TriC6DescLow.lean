import JSP773.TriC6Core
import JSP773.Cert.TriC0LowData

/-!
# `triple-low` (ρ ∈ (1, 5/4)): the kernel replay of the falling-factorial check (plan_C §1.6, T12)

`JSP773.Cert.TriC0LowData` supplies `certLow`.  The check is
`JSP773.TriC6.descOK`: for every `B_k`, the bivariate integer polynomial

  `Σ z·(w!/∏(ν−1)!)·(∏_{ν∈c}(x)_ν ∏_{ν∈d}(y)_ν − x^{Σc} y^{Σd})`

is zero.  Verified in Python first for all the `B_k` of `src/data/jets-19-5.json`
(0 failures), then replayed here chunk by chunk along the 13 `jets` blocks of the generated
data module and glued back by `descOK_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC6

open JSP773.TriC0

set_option maxRecDepth 2000000 in
private theorem descLow0 : descOK 19 jetsLow_0 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow1 : descOK 19 jetsLow_1 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow2 : descOK 19 jetsLow_2 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow3 : descOK 19 jetsLow_3 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow4 : descOK 19 jetsLow_4 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow5 : descOK 19 jetsLow_5 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow6 : descOK 19 jetsLow_6 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow7 : descOK 19 jetsLow_7 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow8 : descOK 19 jetsLow_8 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow9 : descOK 19 jetsLow_9 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow10 : descOK 19 jetsLow_10 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow11 : descOK 19 jetsLow_11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
private theorem descLow12 : descOK 19 jetsLow_12 = true := by decide +kernel

/-- **Certificate (`decide +kernel`): the falling-factorial identity of plan_C §1.6** holds for
every `B_k` of `triple-low`. -/
theorem certDescOK_low : certDescOK certLow = true := by
  show descOK 19 (jetsLow_0 ++
    jetsLow_1 ++
    jetsLow_2 ++
    jetsLow_3 ++
    jetsLow_4 ++
    jetsLow_5 ++
    jetsLow_6 ++
    jetsLow_7 ++
    jetsLow_8 ++
    jetsLow_9 ++
    jetsLow_10 ++
    jetsLow_11 ++
    jetsLow_12) = true
  simp only [descOK_append, descLow0, descLow1, descLow2, descLow3, descLow4, descLow5, descLow6, descLow7, descLow8, descLow9, descLow10, descLow11, descLow12, Bool.and_self]

end JSP773.TriC6
