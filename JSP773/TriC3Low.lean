import JSP773.TriC3Sound
import JSP773.Cert.TriC3Low

/-!
# Appendix C: `infinity` / `noroot` on `triple-low` (ρ ∈ (1, 5/4))

The `JSP773.TriC3` statements for the first slope range; see that file for what they are for.
`1 < ρ` comes from power separation (`ρ ≠ 1` plus `m ≤ n`), `ρ < 5/4` is the range of this
certificate.  As for `triple-high`, the closed range is covered, so the endpoints need no separate
treatment on this side.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC3

open JSP773.TriC0

/-- **plan_C §1.6, third bullet (task T11), `triple-low`.** -/
theorem low_slack {i j : ℤ} (hmem : (i, j) ∈ rowClasses certLow) {m n : ℤ} (hm : 0 < m)
    (hlo : m ≤ n) (hhi : 4 * n ≤ 5 * m) : n - m ≤ m * i + n * j :=
  slack_main slackOK_low hmem hm (by linarith) hhi

/-- **plan_C §1.6, third bullet (task T11), `triple-low`.**  Inside the open range `(1, 5/4)` only
the main class `(−1, 1)` attains the bound. -/
theorem low_slack_eq {i j : ℤ} (hmem : (i, j) ∈ rowClasses certLow) {m n : ℤ} (hm : 0 < m)
    (hlo : m < n) (hhi : 4 * n < 5 * m) (heq : m * i + n * j = n - m) : i = -1 ∧ j = 1 :=
  slack_eq slackOK_low hmem hm (by linarith) hhi (by linarith)

/-- **plan_C §3.5 (task T13), `triple-low`.** -/
theorem low_leading_ne_zero {m n : ℤ} (hm : 0 < m) (hlo : m ≤ n) (hhi : 4 * n ≤ 5 * m) :
    ph (classPoly certLow (-1) 1) m n ≠ 0 :=
  classPoly_ne_zero_of_norootOK norootOK_low hm (by linarith) hhi

/-- The same in the coefficient field. -/
theorem low_leading_ne_zero_field {F : Type*} [Field F] [CharZero F] {m n : ℤ} (hm : 0 < m)
    (hlo : m ≤ n) (hhi : 4 * n ≤ 5 * m) :
    phR (classPoly certLow (-1) 1) (m : F) (n : F) ≠ 0 :=
  phR_ne_zero (low_leading_ne_zero hm hlo hhi)

#print axioms low_slack
#print axioms low_slack_eq
#print axioms low_leading_ne_zero
#print axioms low_leading_ne_zero_field

end JSP773.TriC3

end
