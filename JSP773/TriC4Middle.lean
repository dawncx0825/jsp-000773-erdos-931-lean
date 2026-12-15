import JSP773.TriC3Sound
import JSP773.Cert.TriC4Middle3

/-!
# Appendix C: `infinity` / `ends` / `noroot` on `triple-middle` (ρ ∈ [5/4, 4/3])

The `JSP773.TriC3` statements for the middle slope range; see `JSP773/TriC3.lean` for what they are
for and `JSP773/TriC3Low.lean` for the same face on `triple-low`.  This range is the one with **two
closed endpoints**, which is why it carries two facts the other two ranges do not need:
`middle_ends_lo` and `middle_ends_hi`.  `5/4 ≤ ρ` is `5 * m ≤ 4 * n` and `ρ ≤ 4/3` is
`3 * n ≤ 4 * m`; the case split of plan_C §2.3 hands this certificate the closed range and the
neighbouring ones the open ranges `(1, 5/4)` and `(4/3, 3/2)`.

`certWF3_middle` is the well-formedness premise; like `JSP773.TriC1.certWF` it is not cosmetic (see
`JSP773.TriC3Core.monoWF`), and it must be carried along by whoever uses `classPoly`.

The `marks` certificate of this range is `JSP773.TriC4.marks_middle`
(`JSP773/TriC4MarksMiddle.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC3

open JSP773.TriC0

/-- **plan_C §1.6, third bullet (task T11), `triple-middle`.**  Every certificate row's class
satisfies `i + j·ρ ≥ −1 + ρ` on the closed range `[5/4, 4/3]`, i.e. every term of `J` has order
`≥ (n − m) − w` at `∞` (and at `0` in the two-pole configuration). -/
theorem middle_slack {i j : ℤ} (hmem : (i, j) ∈ rowClasses certMiddle) {m n : ℤ} (hm : 0 < m)
    (hlo : 5 * m ≤ 4 * n) (hhi : 3 * n ≤ 4 * m) : n - m ≤ m * i + n * j :=
  slack_main slackOK_middle hmem hm hlo hhi

/-- **plan_C §1.6, third bullet (task T11), `triple-middle`.**  Inside the *open* range only the
main class `(−1, 1)` attains the bound.  At the two endpoints it does not: the classes listed by
`middle_ends_lo` / `middle_ends_hi` tie with it there, which is what those two facts are for. -/
theorem middle_slack_eq {i j : ℤ} (hmem : (i, j) ∈ rowClasses certMiddle) {m n : ℤ} (hm : 0 < m)
    (hlo : 5 * m < 4 * n) (hhi : 3 * n < 4 * m) (heq : m * i + n * j = n - m) :
    i = -1 ∧ j = 1 :=
  slack_eq slackOK_middle hmem hm hlo hhi (by linarith)

/-- **plan_C §3.5 (task T13), `triple-middle`.**  The leading-coefficient polynomial `P` has no
zero at any slope of the **closed** range `[5/4, 4/3]` — the Bernstein route covers the two
endpoints, so `noroot` needs no separate treatment there. -/
theorem middle_leading_ne_zero {m n : ℤ} (hm : 0 < m) (hlo : 5 * m ≤ 4 * n) (hhi : 3 * n ≤ 4 * m) :
    ph (classPoly certMiddle (-1) 1) m n ≠ 0 :=
  classPoly_ne_zero_of_norootOK norootOK_middle hm hlo hhi

/-- The same in the coefficient field: `P^h(m, n) ≠ 0` in any field of characteristic zero, hence
`P(ρ) ≠ 0` for `ρ = n/m`. -/
theorem middle_leading_ne_zero_field {F : Type*} [Field F] [CharZero F] {m n : ℤ} (hm : 0 < m)
    (hlo : 5 * m ≤ 4 * n) (hhi : 3 * n ≤ 4 * m) :
    phR (classPoly certMiddle (-1) 1) (m : F) (n : F) ≠ 0 :=
  phR_ne_zero (middle_leading_ne_zero hm hlo hhi)

/-- **plan_C §1.6, fourth bullet (task T13): the closed endpoint `ρ = 5/4`.**  Every class other
than `(−1, 1)` that ties for the leading degree at `5/4` contributes `0` there, so the leading
coefficient is still the one of the main class. -/
theorem middle_ends_lo {i j : ℤ} (hmem : (i, j) ∈ rowClasses certMiddle)
    (htie : 4 * (i - (-1)) + 5 * (j - 1) = 0) (hne : ¬(i = -1 ∧ j = 1)) :
    ph (classPoly certMiddle i j) 4 5 = 0 :=
  ends_sound endsOK_middle_lo hmem htie hne

/-- **plan_C §1.6, fourth bullet (task T13): the closed endpoint `ρ = 4/3`.** -/
theorem middle_ends_hi {i j : ℤ} (hmem : (i, j) ∈ rowClasses certMiddle)
    (htie : 3 * (i - (-1)) + 4 * (j - 1) = 0) (hne : ¬(i = -1 ∧ j = 1)) :
    ph (classPoly certMiddle i j) 3 4 = 0 :=
  ends_sound endsOK_middle_hi hmem htie hne

#print axioms certWF3_middle
#print axioms middle_slack
#print axioms middle_slack_eq
#print axioms middle_leading_ne_zero
#print axioms middle_leading_ne_zero_field
#print axioms middle_ends_lo
#print axioms middle_ends_hi

end JSP773.TriC3

end
