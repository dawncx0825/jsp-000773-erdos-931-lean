import JSP773.StrictBound

/-!
# Grids with arbitrary (distinct) levels

Peilin's Appendix D uses the levels `X_i = 2i - A`. This file redoes the multiplicity facts of
`StrictBound` for an arbitrary level function `xs`, injective on `range k`.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Fibre JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- `P(f) = ∏_{i<k} (f - x_i)`. -/
def gridP (xs : ℕ → 𝕜) (f : 𝕜[X]) (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (f - C (xs i))

/-- Points where `f` takes a grid value. -/
def marksP (xs : ℕ → 𝕜) (f : 𝕜[X]) (k : ℕ) : Finset 𝕜 := ((range k).image xs).biUnion (pts f)

/-- `P'(x_i) = ∏_{i' ≠ i} (x_i - x_{i'})`. -/
def dPg (xs : ℕ → 𝕜) (k i : ℕ) : 𝕜 := ∏ i' ∈ (range k).erase i, (xs i - xs i')

lemma mem_marksP {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k : ℕ} {t : 𝕜} :
    t ∈ marksP xs f k ↔ ∃ i < k, f.eval t = xs i := by
  simp only [marksP, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩; exact ⟨i, hi, (mem_pts hf).mp ht⟩
  · rintro ⟨i, hi, ht⟩; exact ⟨_, ⟨i, hi, rfl⟩, (mem_pts hf).mpr ht⟩

lemma gridP_ne_zero {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) : gridP xs f k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => sub_C_ne_zero hf _

lemma mult_gridP_sum {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridP xs f k) = ∑ i ∈ range k, rootMultiplicity t (f - C (xs i)) := by
  induction k with
  | zero => simp [gridP]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridP, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridP_ne_zero hf k) (sub_C_ne_zero hf _)

theorem mult_gridP {xs : ℕ → 𝕜} {k : ℕ} (hxs : Set.InjOn xs (range k : Set ℕ)) {f : 𝕜[X]}
    (hf : 1 ≤ f.natDegree) (t : 𝕜) :
    rootMultiplicity t (gridP xs f k) =
      if t ∈ marksP xs f k then rootMultiplicity t (derivative f) + 1 else 0 := by
  rw [mult_gridP_sum hf]
  simp_rw [mult_sub_C hf]
  split_ifs with hm
  · obtain ⟨i, hi, hti⟩ := (mem_marksP hf).mp hm
    rw [sum_eq_single i]
    · simp [hti]
    · intro b hb hbi
      rw [if_neg]
      rw [hti]; intro h
      exact hbi (hxs (by simpa using hb) (by simpa using hi) h.symm)
    · intro h; exact absurd (mem_range.mpr hi) h
  · refine sum_eq_zero fun i hi => ?_
    rw [if_neg]
    exact fun h => hm ((mem_marksP hf).mpr ⟨i, mem_range.mp hi, h⟩)

lemma natDegree_gridP {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) :
    (gridP xs f k).natDegree = k * f.natDegree := by
  rw [gridP, natDegree_prod _ _ fun i _ => sub_C_ne_zero hf _]
  simp only [natDegree_sub_C, sum_const, card_range, smul_eq_mul]

lemma gridP_split {xs : ℕ → 𝕜} {f : 𝕜[X]} {k i : ℕ} (hi : i < k) :
    gridP xs f k = (f - C (xs i)) * ∏ i' ∈ (range k).erase i, (f - C (xs i')) :=
  (mul_prod_erase _ (fun i' : ℕ => f - C (xs i')) (mem_range.mpr hi)).symm

lemma eval_restP {xs : ℕ → 𝕜} {f : 𝕜[X]} {k i : ℕ} {t : 𝕜} (h : f.eval t = xs i) :
    (∏ i' ∈ (range k).erase i, (f - C (xs i'))).eval t = dPg xs k i := by
  rw [eval_prod, dPg]; simp [h]

lemma dPg_ne_zero {xs : ℕ → 𝕜} {k i : ℕ} (hxs : Set.InjOn xs (range k : Set ℕ)) (hi : i < k) :
    dPg xs k i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i' hi' => sub_ne_zero.mpr fun h => ?_
  obtain ⟨hne, hi'k⟩ := mem_erase.mp hi'
  exact hne (hxs (by simpa using hi'k) (by simpa using hi) h.symm)

end JSP773.DSec1
