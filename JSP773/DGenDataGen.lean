import JSP773.DTiesGen
import JSP773.DGenData

/-!
# Appendix D §4.2 (`w = 3`, `x = y = 1`): the cubic test, over `PeilinExcl`

`cubic_test_gen` is `DGenData.cubic_test` with the two degrees abstracted to `m`, `n` and the §1
exclusion taken as the hypothesis `PeilinExcl 𝕜 K L m n`.  `cubic_test_of_lone` recovers
`DGenData.cubic_test` verbatim; `cubic_test_two` is the Laurent instance.  The closed-form
inequality `Erows … < ccount …` that one `decide` settles is unchanged, so the whole certificate
layer of §4.1/§4.2 applies to the Laurent case with the same data.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem cubic_test_gen {K L m n u v q pp : ℕ} (hf : 1 ≤ m) (hg : 1 ≤ n)
    (hexcl : PeilinExcl 𝕜 K L m n)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * m ≤ n * ((L : ℤ) + 1))
    (hρH : (n : ℤ) * L < ((K : ℤ) + 1) * m)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : n * q = m * pp)
    (hq2 : 2 * L ≤ q)
    (hcard : Erows K L u v 3 1 1 < ccount K L u v) : False := by
  classical
  refine generic_test_gen (𝕜 := 𝕜) (Cols := genCols K L u v) (A := K) (B := L) (q := q) (pp := pp)
    hf hg (le_refl 1) (le_refl 1) (by norm_num) (by norm_num) hexcl
    (fun c hc => genCols_r_le hc) (fun c hc => genCols_a_lt hL0 hc)
    (fun c hc => genCols_b_lt hc) (fun c hc => genCols_parX hc) (fun c hc => genCols_parY hc)
    hL0 hρL hρH (fun c hc => genCols_lf hL0 hc) (fun c hc => genCols_rt hL0 hc)
    hq hpq hmn ?_ (fun c hc c' hc' h => genCols_Jdet hc hc' h) ?_
  · intro c hc c' hc'
    obtain ⟨p1, p2⟩ := genCols_Jof (K := K) (u := u) hc
    obtain ⟨p3, p4⟩ := genCols_Jof (K := K) (u := u) hc'
    have hq2' : 2 * (L : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    rw [abs_lt]
    omega
  · rw [card_genCols]
    exact hcard

/-- One-pole instance: recovers `DGenData.cubic_test`. -/
theorem cubic_test_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L u v q pp : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hq2 : 2 * L ≤ q)
    (hcard : Erows K L u v 3 1 1 < ccount K L u v) : False :=
  cubic_test_gen hf hg (peilinExcl_of_lone hf hg hlone) hL0 hρL hρH hq hpq hmn hq2 hcard

/-- Laurent instance of the §4.2 cubic test. -/
theorem cubic_test_two {F G : 𝕜[X]} {K L m n u v q pp : ℕ} (hf : 1 ≤ m) (hg : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0))
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * m ≤ n * ((L : ℤ) + 1))
    (hρH : (n : ℤ) * L < ((K : ℤ) + 1) * m)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : n * q = m * pp)
    (hq2 : 2 * L ≤ q)
    (hcard : Erows K L u v 3 1 1 < ccount K L u v) : False :=
  cubic_test_gen hf hg (peilinExcl_two hf hg hF hG hF0 hG0 hmatch) hL0 hρL hρH hq hpq hmn hq2 hcard

end JSP773.DSec1
