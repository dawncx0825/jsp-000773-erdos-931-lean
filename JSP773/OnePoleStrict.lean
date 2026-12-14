/-
Degree bounds in the one-pole situation (Appendix A): with `f = -F - 1`, `g = -G - 1`,
`(k - 1) deg F ≤ ℓ deg G`, and for `k > ℓ ≥ 3` also `(ℓ - 1) deg G < k deg F`.
-/
import JSP773.OnePoleEqual
import JSP773.StrictBound

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

attribute [local instance] Classical.decEq

lemma natDegree_neg_add_one (P : K[X]) : (-(P + C 1)).natDegree = P.natDegree := by
  rw [natDegree_neg, natDegree_add_C]

/-- The matching condition of `OnePoleData`, in terms of the marked sets of `-F-1`, `-G-1`. -/
lemma OnePoleData.symm_card {k ℓ : ℕ} (D : OnePoleData k ℓ) :
    ((Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) ℓ) ∪
      (Strict.marks (-(D.G + C 1)) ℓ \ Strict.marks (-(D.F + C 1)) k)).card ≤ 1 := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have hev : ∀ (P : K[X]) (τ : K), (-(P + C 1)).eval τ = -(P.eval τ) - 1 := fun P τ => by
    simp; ring
  have hf1 : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hF
  have hg1 : 1 ≤ (-(D.G + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hG
  have hmf : ∀ t, t ∈ Strict.marks (-(D.F + C 1)) k ↔ (numPoly k 0 0 D.F).eval t = 0 := by
    intro t
    rw [Strict.mem_marks hf1, numPoly_zero_iff, hev]
    rfl
  have hmg : ∀ t, t ∈ Strict.marks (-(D.G + C 1)) ℓ ↔ (numPoly ℓ 0 0 D.G).eval t = 0 := by
    intro t
    rw [Strict.mem_marks hg1, numPoly_zero_iff, hev]
    rfl
  have hsub : (((Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) ℓ) ∪
      (Strict.marks (-(D.G + C 1)) ℓ \ Strict.marks (-(D.F + C 1)) k) : Finset K) : Set K) ⊆
      xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G) := by
    intro t ht
    simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_diff,
      Finset.mem_coe] at ht
    simp only [xorZeros, Set.mem_ofPred_eq]
    rw [hmf, hmg] at ht
    tauto
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub D.matching.1).trans D.matching.2

/-- Appendix A, strict upper bound: `(ℓ - 1) deg G < k deg F` when `k > ℓ ≥ 3`. -/
theorem OnePoleData.strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ < k) (D : OnePoleData k ℓ) :
    (ℓ - 1) * D.G.natDegree < k * D.F.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have := Strict.strict_bound (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one])
    hℓ hk D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at this

/-- Lower bound: `(k - 1) deg F ≤ ℓ deg G`. -/
theorem OnePoleData.lower_degree_bound {k ℓ : ℕ} (D : OnePoleData k ℓ) :
    (k - 1) * D.F.natDegree ≤ ℓ * D.G.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have := Strict.lower_bound (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one])
    D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at this

end JSP773
