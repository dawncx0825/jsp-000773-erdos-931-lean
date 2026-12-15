import JSP773.TriC3Core
import JSP773.Cert.TriC0MiddleData

/-!
# `triple-middle` (ρ ∈ [5/4, 4/3]): the kernel replay of `infinity` / `ends` / `noroot`

`lo = 5/4`, `hi = 4/3`, main class `(I, J) = (−1, 1)`, so `(ln, ld, hn, hd) = (5, 4, 4, 3)` — the
values `JSP773.TriC3` records for this range.  `JSP773.Cert.TriC0MiddleData` supplies `certMiddle`.
This is the range with **both endpoints closed**, so besides `slackOK` and `norootOK` it needs the
two `endsOK` facts: at each endpoint the classes that tie with `(−1, 1)` for the leading degree must
each sum to zero there.

All six facts were recomputed in Python first (plan_C's discipline; `tools_c/gen_tric4.py --check
middle`, independent of `verify_931_triples.py`):

* the raw class polynomial of `(−1, 1)` has length `w + 1 = 19`, nonzero coefficients at indices
  4…12, and its 19 Bernstein coefficients are all strictly negative (so `P ≠ 0` on the *closed*
  range, endpoints included);
* at `ρ = 5/4` the classes tying with `(−1, 1)` are exactly `(−21, 17)` and `(−11, 9)`, carried by
  4 and 79 rows, and both have vanishing class polynomial there;
* at `ρ = 4/3` they are exactly `(7, −5)` and `(15, −11)`, carried by 52 and 12 rows, both
  vanishing there.

The `jetsWF` replay is chunked along the eight `jets` blocks of the generated data module and glued
back by `jetsWF_append` (Cloud ruling of 2026-12-14).
-/

namespace JSP773.TriC3

open JSP773.TriC0

set_option maxRecDepth 20000 in
private theorem wfMiddle0 : jetsWF 18 4 jetsMiddle_0 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle1 : jetsWF 18 4 jetsMiddle_1 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle2 : jetsWF 18 4 jetsMiddle_2 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle3 : jetsWF 18 4 jetsMiddle_3 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle4 : jetsWF 18 4 jetsMiddle_4 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle5 : jetsWF 18 4 jetsMiddle_5 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle6 : jetsWF 18 4 jetsMiddle_6 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem wfMiddle7 : jetsWF 18 4 jetsMiddle_7 = true := by decide +kernel

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).**  Every `B_k` of `triple-middle` is bihomogeneous of the
declared bidegree, weighted homogeneous of weight `18`, has labels in `[1, 4]`, and
`∏(ν−1)! ∣ 18!`. -/
theorem jetsWF_middle : jetsWF certMiddle.w certMiddle.o certMiddle.jets = true := by
  show jetsWF 18 4 (jetsMiddle_0 ++ jetsMiddle_1 ++ jetsMiddle_2 ++ jetsMiddle_3 ++ jetsMiddle_4 ++
    jetsMiddle_5 ++ jetsMiddle_6 ++ jetsMiddle_7) = true
  simp only [jetsWF_append, wfMiddle0, wfMiddle1, wfMiddle2, wfMiddle3, wfMiddle4, wfMiddle5,
    wfMiddle6, wfMiddle7, Bool.and_self]

set_option maxRecDepth 20000 in
/-- **Certificate (`decide +kernel`).** -/
theorem certWF3_middle : certWF3 certMiddle = true := by
  rw [certWF3, jetsWF_middle]
  decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `infinity`'s slack inequality** for all 3956 rows. -/
theorem slackOK_middle : slackOK certMiddle 5 4 4 3 (-1) 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `noroot`.**  The 19 Bernstein coefficients of the raw class
polynomial of `(−1, 1)` are all strictly negative, so `P` has no zero on `[5/4, 4/3]`, the two
closed endpoints included. -/
theorem norootOK_middle : norootOK certMiddle 5 4 4 3 (-1) 1 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `ends` at `ρ = 5/4`.**  The only classes tying with `(−1, 1)`
there are `(−21, 17)` and `(−11, 9)`, and each sums to zero at `5/4`. -/
theorem endsOK_middle_lo : endsOK certMiddle (-1) 1 5 4 [(-21, 17), (-11, 9)] = true := by
  decide +kernel

set_option maxRecDepth 200000 in
/-- **Certificate (`decide +kernel`): `ends` at `ρ = 4/3`.**  The only classes tying with `(−1, 1)`
there are `(7, −5)` and `(15, −11)`, and each sums to zero at `4/3`. -/
theorem endsOK_middle_hi : endsOK certMiddle (-1) 1 4 3 [(7, -5), (15, -11)] = true := by
  decide +kernel

end JSP773.TriC3
