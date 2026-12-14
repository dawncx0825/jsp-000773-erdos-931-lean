import JSP773.DGrid

/-!
# The step-1 integer grid

Closed form for `dPg` on the grid `xs = fun n => (n : 𝕜)`, i.e. `{0, 1, …, k-1}`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- `∏_{j < n} ((n : 𝕜) - j) = n !`. -/
private lemma prod_range_sub_cast (n : ℕ) :
    ∏ j ∈ range n, ((n : 𝕜) - (j : 𝕜)) = (n.factorial : 𝕜) := by
  have hfac : (n.factorial : 𝕜) = ∏ j ∈ range n, ((j : 𝕜) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial n]
    push_cast
    rfl
  rw [hfac, ← Finset.prod_range_reflect (fun j => (n : 𝕜) - (j : 𝕜)) n]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 : (n - 1 - j) ≤ n := by omega
  have h2 : n - (n - 1 - j) = j + 1 := by omega
  rw [← Nat.cast_sub h1, h2]
  push_cast
  ring

/-- `∏_{i < i' < k} ((i : 𝕜) - i') = (-1)^(k-1-i) * (k-1-i)!`. -/
private lemma prod_Ico_sub_cast (k i : ℕ) :
    ∏ i' ∈ Ico (i + 1) k, ((i : 𝕜) - (i' : 𝕜))
      = (-1) ^ (k - 1 - i) * (((k - 1 - i).factorial : ℕ) : 𝕜) := by
  have hk : k - (i + 1) = k - 1 - i := by omega
  rw [Finset.prod_Ico_eq_prod_range (fun i' => ((i : 𝕜) - (i' : 𝕜))) (i + 1) k, hk]
  have hstep : ∀ m ∈ range (k - 1 - i), ((i : 𝕜) - ((i + 1 + m : ℕ) : 𝕜)) = -((m : 𝕜) + 1) := by
    intro m _
    push_cast
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_neg, Finset.card_range]
  congr 1
  have hfac : (((k - 1 - i).factorial : ℕ) : 𝕜) = ∏ j ∈ range (k - 1 - i), ((j : 𝕜) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial (k - 1 - i)]
    push_cast
    rfl
  rw [hfac]

private lemma erase_range_eq (k i : ℕ) (hi : i < k) :
    (range k).erase i = range i ∪ Ico (i + 1) k := by
  ext j
  simp only [mem_erase, mem_range, mem_union, mem_Ico]
  omega

/-- Closed form of `dPg` on the step-1 integer grid `{0,…,k-1}`. -/
theorem dPg_int (k i : ℕ) (hi : i < k) :
    dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i
      = (-1) ^ (k - 1 - i) * (i.factorial : 𝕜) * ((k - 1 - i).factorial : 𝕜) := by
  have hdisj : Disjoint (range i) (Ico (i + 1) k) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [mem_range] at ha
    rw [mem_Ico] at hb
    omega
  simp only [dPg]
  rw [erase_range_eq k i hi, Finset.prod_union hdisj, prod_range_sub_cast i,
    prod_Ico_sub_cast k i]
  ring

/-- `dPg` is nonzero on the integer grid. -/
theorem dPg_int_ne_zero (k i : ℕ) (hi : i < k) :
    dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i ≠ 0 := by
  rw [dPg_int k i hi]
  have h1 : ((i.factorial : ℕ) : 𝕜) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
  have h2 : (((k - 1 - i).factorial : ℕ) : 𝕜) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_pos (k - 1 - i)).ne'
  have h3 : ((-1 : 𝕜)) ^ (k - 1 - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero h3 h1) h2

/-- The ratio of consecutive `dPg` values on the step-1 grid. -/
theorem dPg_int_ratio (k i : ℕ) (hi : i + 1 < k) :
    ((i : 𝕜) - ((k : 𝕜) - 1)) * dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k (i + 1)
      = ((i : 𝕜) + 1) * dPg (𝕜 := 𝕜) (fun n => (n : 𝕜)) k i := by
  have hM : k - 1 - (i + 1) = k - 2 - i := by omega
  have hN : k - 1 - i = (k - 2 - i) + 1 := by omega
  have hkc : (k : 𝕜) = ((k - 2 - i : ℕ) : 𝕜) + (i : 𝕜) + 2 := by
    have h2 : k = (k - 2 - i) + i + 2 := by omega
    rw [show ((k : ℕ) : 𝕜) = (((k - 2 - i) + i + 2 : ℕ) : 𝕜) by rw [← h2]]
    push_cast
    ring
  rw [dPg_int k (i + 1) hi, dPg_int k i (by omega), hM, hN, hkc]
  simp only [Nat.factorial_succ, pow_succ]
  push_cast
  ring

end JSP773.DSec1
