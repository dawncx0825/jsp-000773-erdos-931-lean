import JSP773.DGlobal

/-!
# Appendix D §1: the linear equations behind condition (3)

Condition (3), `ord_{T = λ} S ≥ N`, is implied by the vanishing of the Euler-normalised derivative
rows `λ^s S^{(s)}(λ)/s! = ∑_r S_r binom(r, s) λ^r` for `s < N` (Peilin's matrix (6)).
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- The Euler-normalised derivative row `∑_{r ≤ w} S_r binom(r, s) λ^r`. -/
def rowval (w : ℕ) (S : 𝕜[X]) (μ : 𝕜) (s : ℕ) : 𝕜 :=
  ∑ r ∈ range (w + 1), S.coeff r * (r.choose s : 𝕜) * μ ^ r

lemma dvd_of_taylor_coeff {S : 𝕜[X]} {μ : 𝕜} {N : ℕ}
    (h : ∀ s < N, (taylor μ S).coeff s = 0) : (X - C μ) ^ N ∣ S := by
  obtain ⟨Q, hQ⟩ := (X_pow_dvd_iff).mpr h
  have := congrArg (taylor (-μ)) hQ
  rw [taylor_taylor, neg_add_cancel, taylor_zero', taylor_mul, taylor_X_pow, map_neg,
    ← sub_eq_add_neg, LinearMap.id_apply] at this
  rw [this]; exact dvd_mul_right _ _

lemma rowval_eq {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w) (μ : 𝕜) (s : ℕ) :
    rowval w S μ s = μ ^ s * (taylor μ S).coeff s := by
  rw [taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (w + 1) (by omega), mul_sum, rowval]
  refine sum_congr rfl fun r _ => ?_
  rw [eval_monomial]
  rcases lt_or_ge r s with hrs | hrs
  · simp [Nat.choose_eq_zero_of_lt hrs]
  · rw [show μ ^ r = μ ^ s * μ ^ (r - s) by rw [← pow_add, Nat.add_sub_cancel' hrs]]; ring

/-- Vanishing derivative rows give the multiplicity in condition (3). -/
theorem dvd_of_rowval {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w) {μ : 𝕜} (hμ : μ ≠ 0) {N : ℕ}
    (h : ∀ s < N, rowval w S μ s = 0) : (X - C μ) ^ N ∣ S := by
  refine dvd_of_taylor_coeff fun s hs => ?_
  have := h s hs
  rw [rowval_eq hS] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hμ)

/-- The capped rows (identity rows): all coefficients vanish, so every multiplicity holds. -/
theorem eq_zero_of_coeffs {w : ℕ} {S : 𝕜[X]} (hS : S.natDegree ≤ w)
    (h : ∀ r < w + 1, S.coeff r = 0) : S = 0 := by
  ext r
  rcases lt_or_ge r (w + 1) with hr | hr
  · exact h r hr
  · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)

end JSP773.DSec1
