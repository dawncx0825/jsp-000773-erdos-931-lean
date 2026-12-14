import JSP773.DOpX

/-!
# Appendix D §2: the coefficient at the raised exponent

One application of `Δ_X` raises the `X` exponent by at most `c = w + h - 1`. On a least-slack
group the exponent `a` is maximal in its column, because `expo` is increasing in `a` and a larger
`expo` would mean a smaller slack. So the contributions of all other rows to the coefficient at
`a + c` vanish — the row below contributes `kX_top = 0`, the rows further below lie past the top
of their factor, and the rows above are zero by maximality — and what is left is Peilin Liu's
displayed coefficient `α + (w - h A)`, with `α = a - k r` (`A = k - 1`). Likewise `Δ_Y` leaves
`β - (w + h) B` with `β = b + ℓ r`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The `T`-coefficients of `Δ_X R` are the row sums of the kernel. -/
lemma dxFam_coeff (R : ℕ → ℕ → 𝕜[X]) (Ag A w h a' b : ℕ) {r : ℕ} (hr : r ≤ w) :
    (dxFam R Ag A w h a' b).coeff r = ∑ a ∈ range A, kX Ag w h a r a' * (R a b).coeff r := by
  unfold dxFam
  rw [finsetSum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [finsetSum_coeff, sum_eq_single r]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro r₁ _ hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hmem

/-- The `T`-coefficients of `Δ_Y R` are the column sums of the kernel. -/
lemma dyFam_coeff (R : ℕ → ℕ → 𝕜[X]) (Bg B w h a b' : ℕ) {r : ℕ} (hr : r ≤ w) :
    (dyFam R Bg B w h a b').coeff r = ∑ b ∈ range B, kY Bg w h b r b' * (R a b).coeff r := by
  unfold dyFam
  rw [finsetSum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [finsetSum_coeff, sum_eq_single r]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro r₁ _ hne
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  · intro hmem
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hmem

/-- **Appendix D §2, the raised coefficient in `X`.** If `a` is maximal among the monomials of `R`
in column `(b, r)`, one application of `Δ_X` multiplies `R_{ab}[r]` by `α + (w - h A)`. -/
lemma dxFam_top (R : ℕ → ℕ → 𝕜[X]) {Ag A w h a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (haA : a < A) (hvanish : ∀ a₁, a < a₁ → (R a₁ b).coeff r = 0) :
    (dxFam R Ag A w h (w + h + a - 1) b).coeff r
      = (((a : 𝕜) - ((Ag : 𝕜) + 1) * r) + ((w : 𝕜) - h * Ag)) * (R a b).coeff r := by
  rw [dxFam_coeff R Ag A w h _ b hr, sum_eq_single a]
  · rw [kX_next hr (by omega)]
  · intro a₁ ha₁ hne
    rw [mem_range] at ha₁
    rcases Nat.lt_or_ge a a₁ with hgt | hle
    · rw [hvanish a₁ hgt, mul_zero]
    · have h1 : a₁ < a := by omega
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with he | hlt
      · rw [show w + h + a - 1 = w + h + a₁ from by omega, kX_top hr, zero_mul]
      · rw [kX_eq_zero_of_gt hr (by omega), zero_mul]
  · intro hmem
    exact absurd (mem_range.mpr haA) hmem

/-- **Appendix D §2, the raised coefficient in `Y`.** -/
lemma dyFam_top (R : ℕ → ℕ → 𝕜[X]) {Bg B w h a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hbB : b < B) (hvanish : ∀ b₁, b < b₁ → (R a b₁).coeff r = 0) :
    (dyFam R Bg B w h a (w + h + b - 1)).coeff r
      = (((b : 𝕜) + ((Bg : 𝕜) + 1) * r) - ((w : 𝕜) + h) * Bg) * (R a b).coeff r := by
  rw [dyFam_coeff R Bg B w h a _ hr, sum_eq_single b]
  · rw [kY_next (by omega) (by omega)]
  · intro b₁ hb₁ hne
    rw [mem_range] at hb₁
    rcases Nat.lt_or_ge b b₁ with hgt | hle
    · rw [hvanish b₁ hgt, mul_zero]
    · have h1 : b₁ < b := by omega
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with he | hlt
      · rw [show w + h + b - 1 = w + h + b₁ from by omega, kY_top (by omega), zero_mul]
      · rw [kY_eq_zero_of_gt (by omega) (by omega), zero_mul]
  · intro hmem
    exact absurd (mem_range.mpr hbB) hmem

/-! ### Iterating

Applying `Δ_X` `i` times raises the exponent to `a + i c` and multiplies the coefficient by
`∏_{t < i} (α + t c + K)`, the weight `JSP773.DSec1.shiftPoly` evaluates (slope one on the step-1
grid). Maximality of the exponent at every stage is a hypothesis here: in the application it comes
from positivity of all the new slacks.
-/

/-- `i` applications of `Δ_X`, along any family that steps by `Δ_X`. -/
lemma dx_iter_top {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h)
    {a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hmax : ∀ i, ∀ a₁, a + i * (w + h - 1) < a₁ → (F i a₁ b).coeff r = 0)
    (hA : ∀ i, a + i * (w + h - 1) < A i) :
    ∀ i, (F i (a + i * (w + h - 1)) b).coeff r
      = (∏ t ∈ range i, (((a : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * r)
          + ((w : 𝕜) - h * Ag))) * (F 0 a b).coeff r := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : a + (i + 1) * (w + h - 1) = w + h + (a + i * (w + h - 1)) - 1 := by
      rw [add_mul, one_mul]
      omega
    rw [hstep, hF i, dxFam_top (F i) hr hwh (hA i) (hmax i), ih, prod_range_succ]
    have hc : ((a + i * (w + h - 1) : ℕ) : 𝕜) = (a : 𝕜) + i * ((w : 𝕜) + h - 1) := by
      push_cast [Nat.cast_sub hwh]
      ring
    rw [hc]
    ring

/-- `j` applications of `Δ_Y`. -/
lemma dy_iter_top {F : ℕ → ℕ → ℕ → 𝕜[X]} {Bg w h : ℕ} {B : ℕ → ℕ}
    (hF : ∀ j, F (j + 1) = dyFam (F j) Bg (B j) w h)
    {a b r : ℕ} (hr : r ≤ w) (hwh : 1 ≤ w + h)
    (hmax : ∀ j, ∀ b₁, b + j * (w + h - 1) < b₁ → (F j a b₁).coeff r = 0)
    (hB : ∀ j, b + j * (w + h - 1) < B j) :
    ∀ j, (F j a (b + j * (w + h - 1))).coeff r
      = (∏ t ∈ range j, (((b : 𝕜) + t * ((w : 𝕜) + h - 1) + ((Bg : 𝕜) + 1) * r)
          - ((w : 𝕜) + h) * Bg)) * (F 0 a b).coeff r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : b + (j + 1) * (w + h - 1) = w + h + (b + j * (w + h - 1)) - 1 := by
      rw [add_mul, one_mul]
      omega
    rw [hstep, hF j, dyFam_top (F j) hr hwh (hB j) (hmax j), ih, prod_range_succ]
    have hc : ((b + j * (w + h - 1) : ℕ) : 𝕜) = (b : 𝕜) + j * ((w : 𝕜) + h - 1) := by
      push_cast [Nat.cast_sub hwh]
      ring
    rw [hc]
    ring

end JSP773.DSec1
