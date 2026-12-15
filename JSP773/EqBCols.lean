import JSP773.EqBPigeon
import JSP773.EqBRefl
import JSP773.EqBSelP
import JSP773.EqBSelQ
import JSP773.EqBSelK
import JSP773.EqBFinDim
import JSP773.EqBFinRel

/-!
# Appendix B §§3–4: assembling the column relation

**Assembly.** For every `k ≥ 7` and every admissible pair `(q, p)` of
B §1 there is a relation among the cubic-differential columns, valid at every level pair, with a
unique least-slack nonzero coefficient.

The case split (plan_B §1.3, "剩余范围"):
* `p ≥ 2k - 2`                      → `EqBSelP`;
* otherwise `h = 1` and `k ≤ q ≤ 2k - 4`, and then
  * `k ≥ 17`, `q = k`               → `EqBSelK`,
  * `k ≥ 17`, `q ≥ k + 1`           → `EqBSelQ`,
  * `7 ≤ k ≤ 16`, `(k, q) ∉ exc`    → `EqBFinDim`,
  * `7 ≤ k ≤ 16`, `(k, q) ∈ exc`    → `EqBFinRel` (already a relation).
The first four produce a `ColFam`, which `EqBPigeon` turns into a `ColRelRep`; `EqBRefl` then
extends every `ColRelRep` to a `ColRel`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- **B §§3–4.** The column relation exists in the whole admissible range. -/
theorem colRel_exists {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) : Nonempty (ColRel k q p) := by
  have hk1 : 1 ≤ k := by omega
  have hrep : Nonempty (ColRelRep k q p) := by
    rcases Nat.lt_or_ge p (2 * k - 2) with hp | hp
    · -- the remaining range: `h = 1`, `k ≤ q ≤ 2k - 4`
      have hh1 : h = 1 := by
        by_contra hne
        have h2 : 2 ≤ h := by omega
        have : (k - 1) * 2 ≤ (k - 1) * h := Nat.mul_le_mul le_rfl h2
        omega
      subst hh1
      have hq1 : k ≤ q := by omega
      have hq2 : q ≤ 2 * k - 4 := by omega
      have hp1 : p = q + 1 := hpq
      rcases Nat.lt_or_ge k 17 with hk17 | hk17
      · by_cases hmem : (k, q) ∈ exc
        · exact colRelRep_exceptional hp1 hmem
        · obtain ⟨A⟩ := colFam_finite hk (by omega) hq1 hq2 hp1 hmem
          exact colRelRep_of_colFam A
      · rcases Nat.eq_or_lt_of_le hq1 with hqk | hqk
        · obtain ⟨A⟩ := colFam_big_k_eq (q := q) (p := p) hk17 hqk.symm (by omega)
          exact colRelRep_of_colFam A
        · obtain ⟨A⟩ := colFam_big_k_q hk17 hp1 hqk hq2 hcop
          exact colRelRep_of_colFam A
    · obtain ⟨A⟩ := colFam_large_p hk hh hpq hq hcop hp
      exact colRelRep_of_colFam A
  obtain ⟨R⟩ := hrep
  exact colRel_of_colRelRep hk1 R

end JSP773.EqB
