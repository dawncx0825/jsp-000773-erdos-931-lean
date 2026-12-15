import JSP773.TriC3Core
import JSP773.Cert.TriC0LowData

/-!
# `triple-low` (ρ ∈ (1, 5/4)): the kernel replay of the `infinity` / `noroot` checks

`lo = 1/1`, `hi = 5/4`, main class `(I, J) = (−1, 1)`, so `(ln, ld, hn, hd) = (1, 1, 5, 4)`.
`JSP773.Cert.TriC0LowData` supplies `certLow`.

Recomputed in Python first: the raw class polynomial has length `w + 1 = 20` with its nonzero
coefficients at indices 5…13, and its 20 Bernstein coefficients are all strictly negative.  Note
that the Bernstein route needs no content division, which the paper's mod-7 route does need here
(the content of `P` is divisible by 7 — in fact for all three ranges).

The `jetsWF` replay is chunked along the thirteen `jets` blocks of the generated data module and
glued back by `jetsWF_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC3

open JSP773.TriC0

set_option maxRecDepth 20000 in
private theorem wfLow0 : jetsWF 19 5 jetsLow_0 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow1 : jetsWF 19 5 jetsLow_1 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow2 : jetsWF 19 5 jetsLow_2 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow3 : jetsWF 19 5 jetsLow_3 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow4 : jetsWF 19 5 jetsLow_4 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow5 : jetsWF 19 5 jetsLow_5 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow6 : jetsWF 19 5 jetsLow_6 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow7 : jetsWF 19 5 jetsLow_7 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow8 : jetsWF 19 5 jetsLow_8 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow9 : jetsWF 19 5 jetsLow_9 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow10 : jetsWF 19 5 jetsLow_10 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow11 : jetsWF 19 5 jetsLow_11 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfLow12 : jetsWF 19 5 jetsLow_12 = true := by decide +kernel

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).**  Every `B_k` of `triple-low` is bihomogeneous of the
declared bidegree, weighted homogeneous of weight `19`, has labels in `[1, 5]`, and
`∏(ν−1)! ∣ 19!`. -/
theorem jetsWF_low : jetsWF certLow.w certLow.o certLow.jets = true := by
  show jetsWF 19 5 (jetsLow_0 ++ jetsLow_1 ++ jetsLow_2 ++ jetsLow_3 ++ jetsLow_4 ++ jetsLow_5 ++
    jetsLow_6 ++ jetsLow_7 ++ jetsLow_8 ++ jetsLow_9 ++ jetsLow_10 ++ jetsLow_11 ++
    jetsLow_12) = true
  simp only [jetsWF_append, wfLow0, wfLow1, wfLow2, wfLow3, wfLow4, wfLow5, wfLow6, wfLow7,
    wfLow8, wfLow9, wfLow10, wfLow11, wfLow12, Bool.and_self]

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).** -/
theorem certWF3_low : certWF3 certLow = true := by
  rw [certWF3, jetsWF_low]
  decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `infinity`'s slack inequality** for all 4267 rows. -/
theorem slackOK_low : slackOK certLow 1 1 5 4 (-1) 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `noroot`.**  The 20 Bernstein coefficients of the raw class
polynomial of `(−1, 1)` are all strictly negative. -/
theorem norootOK_low : norootOK certLow 1 1 5 4 (-1) 1 = true := by decide +kernel

end JSP773.TriC3
