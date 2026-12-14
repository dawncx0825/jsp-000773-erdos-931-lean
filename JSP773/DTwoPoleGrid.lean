import JSP773.DTwoPole

/-!
# The step-1 grid of the two-pole situation

`TwoPoleData` states the matching condition as

`∏_{i=1}^{k} (F(τ) + i τ^m) = 0 ↔ ∏_{j=1}^{ℓ} (G(τ) + j τ^n) = 0`  (for `τ ≠ 0`),

that is, the marks of `f = F/X^m` sit at the levels `f = -(i+1)`, `i < k`. This file translates
that statement into the `gridL` form used by `DTwoPole`, for the grid `glev i = -(i+1)`, so that
the main line can feed the structure's field straight into `no_unique_least_slack_two`.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The grid of the two-pole situation: `f = F/X^m` is marked at the levels `-(i+1)`, `i < k`. -/
def glev (i : ℕ) : 𝕜 := -((i : 𝕜) + 1)

lemma glev_injOn (k : ℕ) : Set.InjOn (glev (𝕜 := 𝕜)) (range k : Set ℕ) := by
  intro a _ b _ h
  simp only [glev, neg_inj, add_left_inj, Nat.cast_inj] at h
  exact h

lemma eval_gridL_glev (F : 𝕜[X]) (m k : ℕ) (τ : 𝕜) :
    (gridL glev F m k).eval τ = ∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m) := by
  induction k with
  | zero => simp [gridL]
  | succ k ih =>
    rw [gridL, prod_range_succ, eval_mul, ← gridL, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [glev, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    ring

/-- The matching condition of `TwoPoleData`, in the `gridL` form needed by
`no_unique_least_slack_two`. -/
theorem hmatch_of_prod {F G : 𝕜[X]} {k ℓ m n : ℕ}
    (h : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL glev F m k).eval τ = 0 ↔ (gridL glev G n ℓ).eval τ = 0) := by
  intro τ hτ
  rw [eval_gridL_glev, eval_gridL_glev]
  exact h τ hτ

end JSP773.DSec1
