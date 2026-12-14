import JSP773.DTwoPoleGrid
import JSP773.DTwoPoleBridge

/-!
# Two-pole case: changing the grid

`DTwoPoleGrid.hmatch_of_prod` produces the matching hypothesis on the step-1 grid
`glev i = -(i+1)`, the one `TwoPoleData` states. The rest of appendix D uses two other grids:

* Peilin's `pg K t = 2 t - K` (appendix D §4, the certificates), and
* the integer grid `fun n => (n : 𝕜)` (appendix D §2 and §3).

Both are reached from `glev` by an affine change of `F` that fixes `m` and the degree `2m`, and
keeps `F` nonvanishing at `0` (the value there is scaled, by `-2` and by `-1` respectively, since
`m ≥ 1` makes `X ^ m` vanish at `0`).  Neither the slack nor any hypothesis of
`no_unique_least_slack_two` changes:

* `toPg F m k = -2 F - (k+1) X^m` sends the level `-(i+1)` to `pg (k-1) i = 2 i - (k-1)`;
* `toInt F m = -F - X^m` sends the level `-(i+1)` to `(i : 𝕜)`.

The two `hmatch_*_of_prod` lemmas go from the structure's own product form to the grid in
question in one step.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-! ### Peilin's grid `pg` -/

/-- Affine change `f ↦ -2 f - (k+1)`: sends the `glev` levels `-(i+1)` to `pg (k-1) i`. -/
def toPg (F : 𝕜[X]) (m k : ℕ) : 𝕜[X] := C (-2 : 𝕜) * F - C ((k : 𝕜) + 1) * X ^ m

lemma eval_gridL_toPg (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL (pg (k - 1)) (toPg F m k) m k).eval τ = (-2 : 𝕜) ^ k * (gridL glev F m k).eval τ := by
  rw [gridL, gridL, eval_prod, eval_prod, show (-2 : 𝕜) ^ k = ∏ _i ∈ range k, (-2 : 𝕜) by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hk : 1 ≤ k := by have := mem_range.mp hi; omega
  simp only [toPg, pg, glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  push_cast [Nat.cast_sub hk]
  ring

lemma hmatch_pg {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (pg (k - 1)) (toPg F m k) m k).eval τ = 0 ↔
      (gridL (pg (ℓ - 1)) (toPg G n ℓ) n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_toPg, eval_gridL_toPg, mul_eq_zero, mul_eq_zero]
  simp only [pow_eq_zero_iff', neg_eq_zero, two_ne_zero, false_and, false_or]
  exact h τ hτ

lemma toPg_natDegree {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (toPg F m k).natDegree = 2 * m := by
  have h1 : (C (-2 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have h2 : (C ((k : 𝕜) + 1) * X ^ m).natDegree < (C (-2 : 𝕜) * F).natDegree := by
    rw [h1]; exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le m)) (by omega)
  rw [toPg, natDegree_sub_eq_left_of_natDegree_lt h2, h1]

lemma toPg_eval_zero {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) :
    (toPg F m k).eval 0 ≠ 0 := by
  simp [toPg, zero_pow (by omega : m ≠ 0), hF0]

/-- From the matching condition as `TwoPoleData` states it, straight to Peilin's grid. -/
lemma hmatch_pg_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) = 0) ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n) = 0))) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (pg (k - 1)) (toPg F m k) m k).eval τ = 0 ↔
      (gridL (pg (ℓ - 1)) (toPg G n ℓ) n ℓ).eval τ = 0) :=
  hmatch_pg (hmatch_of_prod h)

/-! ### The integer grid `fun n => (n : 𝕜)` -/

/-- Affine change `f ↦ -f - 1`: sends the `glev` levels `-(i+1)` to `(i : 𝕜)`. -/
def toInt (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := C (-1 : 𝕜) * F - X ^ m

lemma eval_gridL_toInt (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ
      = (-1 : 𝕜) ^ k * (gridL glev F m k).eval τ := by
  rw [gridL, gridL, eval_prod, eval_prod, show (-1 : 𝕜) ^ k = ∏ _i ∈ range k, (-1 : 𝕜) by simp,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [toInt, glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  ring

lemma hmatch_int {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ = 0 ↔
      (gridL (fun t : ℕ => (t : 𝕜)) (toInt G n) n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_toInt, eval_gridL_toInt, mul_eq_zero, mul_eq_zero]
  simp only [pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  exact h τ hτ

lemma toInt_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (toInt F m).natDegree = 2 * m := by
  have h1 : (C (-1 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have h2 : ((X : 𝕜[X]) ^ m).natDegree < (C (-1 : 𝕜) * F).natDegree := by
    rw [h1, natDegree_X_pow]; omega
  rw [toInt, natDegree_sub_eq_left_of_natDegree_lt h2, h1]

lemma toInt_eval_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) :
    (toInt F m).eval 0 ≠ 0 := by
  simp [toInt, zero_pow (by omega : m ≠ 0), hF0]

/-- From the matching condition as `TwoPoleData` states it, straight to the integer grid. -/
lemma hmatch_int_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) = 0) ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n) = 0))) :
    ∀ τ : 𝕜, τ ≠ 0 → ((gridL (fun t : ℕ => (t : 𝕜)) (toInt F m) m k).eval τ = 0 ↔
      (gridL (fun t : ℕ => (t : 𝕜)) (toInt G n) n ℓ).eval τ = 0) :=
  hmatch_int (hmatch_of_prod h)

/-- The integer grid is injective, as `no_unique_least_slack_two` needs. -/
lemma int_injOn (k : ℕ) : Set.InjOn (fun t : ℕ => (t : 𝕜)) (range k : Set ℕ) :=
  fun i _ j _ hij => Nat.cast_injective hij

end JSP773.DSec1
