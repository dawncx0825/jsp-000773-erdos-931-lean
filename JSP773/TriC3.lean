import JSP773.TriC3Sound
import JSP773.Cert.TriC3High

/-!
# Appendix C (k = ℓ = 3): `infinity`, `ends`, `noroot` on the real certificates (T11–T13)

This is the consumer-facing face of `JSP773.TriC3Core` / `JSP773.TriC3Sound`: the soundness
theorems instantiated at the kernel-replayed certificate of one slope range.  A slope `ρ = n/m`
is carried as the pair of integers `(m, n)` with `m > 0`.

## What the main development (`JSP773.TriC2*`) gets

For `triple-high`, i.e. `ρ ∈ (4/3, 3/2)` — so `4m < 3n` and `2n < 3m`, the latter being Appendix A's
`(ℓ−1)n < km` for `k = ℓ = 3`:

* `high_slack` — every row of the certificate contributes a term of order `≥ (n−m) − w` at `∞`
  (and, in the two-pole configuration, at `0`): plan_C §1.6, third and last bullets.
* `high_slack_eq` — only the main class `(−1, 1)` attains that bound, so the leading coefficient
  of `J` is the one of plan_C §1.6, `λ μ⁻¹ (−2m)^w P(ρ)/w!`.
* `high_leading_ne_zero` / `high_leading_ne_zero_field` — `P(ρ) ≠ 0`, the last ingredient of the
  contradiction of plan_C §1.7.

`certWF3_high` is the well-formedness premise; like `JSP773.TriC1.certWF` it is not cosmetic (see
`JSP773.TriC3Core.monoWF`), and it must be carried along by whoever uses `classPoly`.

The same four statements for `triple-low` are in `JSP773.TriC3Low`.

**`triple-middle` (`ρ ∈ [5/4, 4/3]`, both endpoints closed).**  No `Cert` data module exists for it
yet (`JSP773.Cert.TriC0{Low,High}Data` are there, `…MiddleData` is not), so the replay below has no
middle counterpart.  Everything needed for it is already general:
`(ln, ld, hn, hd) = (5, 4, 4, 3)`, and the recomputation from `src/data/triple-middle.txt` (done in
Python for this task, independently of `verify_931_triples.py`) says that the three facts hold and
that the `others` argument of `endsOK` is

* at `ρ = 5/4`: `[(-21, 17), (-11, 9)]` — the classes tying with `(−1, 1)` there, carried by 4 and
  79 rows, both with vanishing class polynomial at `5/4`;
* at `ρ = 4/3`: `[(7, -5), (15, -11)]` — carried by 52 and 12 rows, both vanishing at `4/3`.

So once `certMiddle` exists, `endsOK certMiddle (-1) 1 5 4 [(-21,17), (-11,9)] = true` and
`endsOK certMiddle (-1) 1 4 3 [(7,-5), (15,-11)] = true` are the two `decide +kernel` facts, and
`ends_sound` turns them into "every tied non-main class contributes `0` at that endpoint".  The main
class itself is covered by `classPoly_ne_zero_of_norootOK`, whose range is closed.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC3

open JSP773.TriC0

/-- **plan_C §1.6, third bullet (task T11), `triple-high`.**  Every certificate row's class
satisfies `m·i + n·j ≥ n − m` on the closed range `[4/3, 3/2]`. -/
theorem high_slack {i j : ℤ} (hmem : (i, j) ∈ rowClasses certHigh) {m n : ℤ} (hm : 0 < m)
    (hlo : 4 * m ≤ 3 * n) (hhi : 2 * n ≤ 3 * m) : n - m ≤ m * i + n * j :=
  slack_main slackOK_high hmem hm hlo hhi

/-- **plan_C §1.6, third bullet (task T11), `triple-high`.**  Inside the *open* range only the main
class `(−1, 1)` attains the bound `n − m`. -/
theorem high_slack_eq {i j : ℤ} (hmem : (i, j) ∈ rowClasses certHigh) {m n : ℤ} (hm : 0 < m)
    (hlo : 4 * m < 3 * n) (hhi : 2 * n < 3 * m) (heq : m * i + n * j = n - m) :
    i = -1 ∧ j = 1 :=
  slack_eq slackOK_high hmem hm hlo hhi (by linarith)

/-- **plan_C §3.5 (task T13), `triple-high`.**  The leading-coefficient polynomial `P` has no zero
at any slope of the closed range `[4/3, 3/2]`. -/
theorem high_leading_ne_zero {m n : ℤ} (hm : 0 < m) (hlo : 4 * m ≤ 3 * n) (hhi : 2 * n ≤ 3 * m) :
    ph (classPoly certHigh (-1) 1) m n ≠ 0 :=
  classPoly_ne_zero_of_norootOK norootOK_high hm hlo hhi

/-- The same in the coefficient field: `P^h(m, n) ≠ 0` in any field of characteristic zero, hence
`P(ρ) ≠ 0` for `ρ = n/m` by `pev_eq_phR`. -/
theorem high_leading_ne_zero_field {F : Type*} [Field F] [CharZero F] {m n : ℤ} (hm : 0 < m)
    (hlo : 4 * m ≤ 3 * n) (hhi : 2 * n ≤ 3 * m) :
    phR (classPoly certHigh (-1) 1) (m : F) (n : F) ≠ 0 :=
  phR_ne_zero (high_leading_ne_zero hm hlo hhi)

#print axioms certWF3_high
#print axioms ph_classPoly
#print axioms ends_sound
#print axioms high_slack
#print axioms high_slack_eq
#print axioms high_leading_ne_zero
#print axioms high_leading_ne_zero_field

end JSP773.TriC3

end
