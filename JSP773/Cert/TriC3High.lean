import JSP773.TriC3Core
import JSP773.Cert.TriC0HighData

/-!
# `triple-high` (ρ ∈ (4/3, 3/2)): the kernel replay of the `infinity` / `noroot` checks

`lo = 4/3`, `hi = 3/2`, main class `(I, J) = (−1, 1)`, so `(ln, ld, hn, hd) = (4, 3, 3, 2)`.
`JSP773.Cert.TriC0HighData` supplies `certHigh`.

All three facts were evaluated in Python first (plan_C's discipline; the recomputation is
independent of `verify_931_triples.py`): the raw class polynomial has length `w + 1 = 18` with its
nonzero coefficients at indices 4…11, and its 18 Bernstein coefficients are all strictly positive.

The `jetsWF` replay is chunked along the seven `jets` blocks of the generated data module and
glued back by `jetsWF_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC3

open JSP773.TriC0

set_option maxRecDepth 20000 in
private theorem wfHigh0 : jetsWF 17 4 jetsHigh_0 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh1 : jetsWF 17 4 jetsHigh_1 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh2 : jetsWF 17 4 jetsHigh_2 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh3 : jetsWF 17 4 jetsHigh_3 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh4 : jetsWF 17 4 jetsHigh_4 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh5 : jetsWF 17 4 jetsHigh_5 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfHigh6 : jetsWF 17 4 jetsHigh_6 = true := by decide +kernel

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).**  Every `B_k` of `triple-high` is bihomogeneous of the
declared bidegree, weighted homogeneous of weight `17`, has labels in `[1, 4]`, and
`∏(ν−1)! ∣ 17!`. -/
theorem jetsWF_high : jetsWF certHigh.w certHigh.o certHigh.jets = true := by
  show jetsWF 17 4 (jetsHigh_0 ++ jetsHigh_1 ++ jetsHigh_2 ++ jetsHigh_3 ++ jetsHigh_4 ++
    jetsHigh_5 ++ jetsHigh_6) = true
  simp only [jetsWF_append, wfHigh0, wfHigh1, wfHigh2, wfHigh3, wfHigh4, wfHigh5, wfHigh6,
    Bool.and_self]

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).** -/
theorem certWF3_high : certWF3 certHigh = true := by
  rw [certWF3, jetsWF_high]
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Certificate (`decide +kernel`): `infinity`'s slack inequality** for all 2626 rows. -/
theorem slackOK_high : slackOK certHigh 4 3 3 2 (-1) 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Certificate (`decide +kernel`): `noroot`.**  The 18 Bernstein coefficients of the raw class
polynomial of `(−1, 1)` are all strictly positive. -/
theorem norootOK_high : norootOK certHigh 4 3 3 2 (-1) 1 = true := by decide +kernel

end JSP773.TriC3
