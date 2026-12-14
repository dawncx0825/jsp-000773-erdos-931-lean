import JSP773.DOpX
import JSP773.DWt
import JSP773.DGridInt

/-!
# Appendix D §2: the `X` operator preserves condition (3)

On the step-1 grid `{0, 1, …, k-1}` the pole of condition (3) at levels `(i, j)` with weights
`(e, d)` is

```
μ(i, j) = cA ⬝ e ⬝ P'(y_j) / (cB ⬝ d ⬝ P'(x_i)) .
```

Going from level `i` to level `i + 1` multiplies it by `P'(x_i)/P'(x_{i+1}) = (i - k + 1)/(i + 1)`
(`dPg_int_ratio`), which is exactly the regular factor `(X - A)/(X + 1)` of (7) evaluated at
`X = i`. That is what makes the translated summand of (7) still vanish at `T = μ(i, j)`: writing
`c₁ = i - (k-1)`, `c₂ = i + 1`, `μ₁ = μ(i, j)`, `μ₂ = μ(i+1, j)`, the translated deviation is

```
L = T (u + c₁) - μ₂ (u + c₂) = u (T - μ₂) + c₁ (T - μ₁) ,
```

so `L` has weighted order one at `T = μ₁` in the sense of `WtE`, and `L^N` has order `N`.

At the last level `i = k - 1` the factor `c₁` vanishes, so the translated summand is divisible by
`u^h`; that suffices because `e h ≥ w - e x - d y`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The pole of condition (3) at grid levels `(i, j)` with weights `(e, d)`. -/
def muP (cA cB : 𝕜) (k ℓ e d i j : ℕ) : 𝕜 :=
  cA * e * dPg (fun n : ℕ => (n : 𝕜)) ℓ j / (cB * d * dPg (fun n : ℕ => (n : 𝕜)) k i)

/-- **Condition (3)** for a coefficient family on the step-1 grids. -/
def Cond3 (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w x y : ℕ) : Prop :=
  ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
    (X - C (muP cA cB k ℓ e d i j)) ^ (w - (e * (x + a') + d * (y + b'))) ∣
      shift R (i : 𝕜) (j : 𝕜) A B a' b'

/-- Consecutive poles: `μ₂ c₂ = μ₁ c₁`. -/
lemma muP_mul_eq {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ e d i j : ℕ} (hd : 1 ≤ d) (hi : i + 1 < k) :
    muP cA cB k ℓ e d (i + 1) j * ((i : 𝕜) + 1)
      = muP cA cB k ℓ e d i j * ((i : 𝕜) - ((k : 𝕜) - 1)) := by
  have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 := dPg_int_ne_zero k i (by omega)
  have h2 : dPg (fun n : ℕ => (n : 𝕜)) k (i + 1) ≠ 0 := dPg_int_ne_zero k (i + 1) hi
  have hrat : ((i : 𝕜) - ((k : 𝕜) - 1)) * dPg (fun n : ℕ => (n : 𝕜)) k (i + 1)
      = ((i : 𝕜) + 1) * dPg (fun n : ℕ => (n : 𝕜)) k i := dPg_int_ratio k i hi
  have hDi : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h1
  have hDi1 : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k (i + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h2
  rw [muP, muP, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hDi1 hDi]
  linear_combination (-(cA * (e : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) ℓ j * cB * (d : 𝕜))) * hrat

/-- `u + 0 = u`. -/
lemma bu_zero : bu (0 : 𝕜) = (X : Biv 𝕜) := by simp [bu]

/-- The structure map `𝕜 → Biv 𝕜` is the double constant. -/
lemma algMap_biv (c : 𝕜) : algebraMap 𝕜 (Biv 𝕜) c = C (C c) := by
  simp [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

/-- The translated deviation, as a polynomial in `u` with coefficients in `T`. -/
def bL (μ₁ μ₂ c₁ : 𝕜) : Biv 𝕜 := X * C (X - C μ₂) + C (C c₁ * (X - C μ₁))

lemma bL_eq (μ₁ μ₂ c₁ c₂ : 𝕜) (hμ : μ₂ * c₂ = μ₁ * c₁) :
    bT * bu c₁ - C (C μ₂) * bu c₂ = bL μ₁ μ₂ c₁ := by
  have key : (C (C μ₂) : Biv 𝕜) * C (C c₂) = C (C μ₁) * C (C c₁) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hμ]
  simp only [bT, bu, bL, map_sub, map_mul]
  linear_combination -key

lemma WtE_bL (μ₁ μ₂ c₁ : 𝕜) {e : ℕ} (he : 1 ≤ e) : WtE (bL μ₁ μ₂ c₁) μ₁ 1 e := by
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hc : (bL μ₁ μ₂ c₁).coeff 0 = C c₁ * (X - C μ₁) := by
      simp [bL, Polynomial.mul_coeff_zero]
    rw [show e * 0 = 0 from by ring, Nat.sub_zero, pow_one, hc]
    exact dvd_mul_left _ _
  · have hpos : 0 < e * s := Nat.mul_pos (by omega) hs
    rw [show 1 - e * s = 0 from by omega, pow_zero]
    exact one_dvd _

/-! ### The two summands of (7) -/

/-- The subtracted summand `X^(w+h) R` keeps the weighted order. -/
lemma subtr_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ}
    (hT : Cond3 R cA cB k ℓ A B w x y) {i j e d b' h : ℕ}
    (hi : i < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (hb' : b' < B) :
    WtE (subtr (fun a' => shift R (i : 𝕜) (j : 𝕜) A B a' b') A w h (i : 𝕜))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  refine WtE_sum fun a' ha' => ?_
  rw [mem_range] at ha'
  have h1 : WtE (C (shift R (i : 𝕜) (j : 𝕜) A B a' b') : Biv 𝕜)
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * (y + b'))) e :=
    WtE_C (hT i hi j hj e d he hd a' ha' b' hb')
  refine WtE_mono (WtE_X_pow_mul
    (WtE_mul (WtE_zero (bu (i : 𝕜) ^ (w + h)) (muP cA cB k ℓ e d i j) e) h1) a') ?_
  have k1 : e * (x + a') = e * x + e * a' := by ring
  omega

/-- The translated summand, away from the last level. -/
lemma transl_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hT : Cond3 R cA cB k ℓ A B w x y)
    {i j e d b' h : ℕ} (hi : i + 1 < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (hb' : b' < B) :
    WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
          ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  have hcast : ((i + 1 : ℕ) : 𝕜) = (i : 𝕜) + 1 := by push_cast; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set μ₂ : 𝕜 := muP cA cB k ℓ e d (i + 1) j with hμ₂
  set c₁ : 𝕜 := (i : 𝕜) - ((k : 𝕜) - 1) with hc₁
  set c₂ : 𝕜 := (i : 𝕜) + 1 with hc₂
  have hLeq : bT * bu c₁ - C (C μ₂) * bu c₂ = bL μ₁ μ₂ c₁ :=
    bL_eq μ₁ μ₂ c₁ c₂ (muP_mul_eq hcB hd hi)
  refine WtE_sum fun a' ha' => ?_
  rw [mem_range] at ha'
  obtain ⟨q, hq⟩ := hT (i + 1) hi j hj e d he hd a' ha' b' hb'
  rw [hcast, ← hμ₂] at hq
  set N := w - (e * (x + a') + d * (y + b')) with hN
  set Sh := shift R c₂ (j : 𝕜) A B a' b' with hSh
  obtain ⟨m, hm⟩ : ∃ m, w = N + m := ⟨w - N, by omega⟩
  have hqd : q.natDegree ≤ m := by
    by_cases h0 : Sh = 0
    · have hq0 : q = 0 := by
        have h1 := hq
        rw [h0] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero μ₂))
      simp [hq0]
    · have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at h0
      have hdeg : Sh.natDegree = N + q.natDegree := by
        rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ₂)) hq0, natDegree_pow,
          natDegree_X_sub_C, mul_one]
      have hle := shift_natDegree_le hR c₂ (j : 𝕜) A B a' b'
      rw [← hSh] at hle
      omega
  have hhom : homA w Sh (bT * bu c₁) (bu c₂)
      = bL μ₁ μ₂ c₁ ^ N * homA m q (bT * bu c₁) (bu c₂) := by
    rw [hm, hq, homA_factor μ₂ hqd N, algMap_biv, hLeq]
  show WtE ((X : Biv 𝕜) ^ a' * (bu c₁ ^ h * homA w Sh (bT * bu c₁) (bu c₂))) μ₁ _ e
  rw [hhom]
  have hpow := WtE_pow (WtE_bL μ₁ μ₂ c₁ he) N
  rw [mul_one] at hpow
  have hz₁ : WtE (bu c₁ ^ h) μ₁ 0 e := WtE_zero _ _ _
  have hz₂ : WtE (homA m q (bT * bu c₁) (bu c₂)) μ₁ 0 e := WtE_zero _ _ _
  refine WtE_mono (WtE_X_pow_mul (WtE_mul hz₁ (WtE_mul hpow hz₂)) a') ?_
  have k1 : e * (x + a') = e * x + e * a' := by ring
  omega

/-- The translated summand at the last level, where `u^h` makes the required order vanish. -/
lemma transl_wtE_last (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) {k ℓ A B w x y : ℕ}
    {i j e d b' h : ℕ} (hik : i + 1 = k) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hlast : w ≤ e * (x + h) + d * y) :
    WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
          ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
  have hc₁ : ((i : 𝕜) - ((k : 𝕜) - 1)) = 0 := by
    have hk : (k : 𝕜) = (i : 𝕜) + 1 := by rw [← hik]; push_cast; ring
    rw [hk]; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set c₂ : 𝕜 := (i : 𝕜) + 1 with hc₂
  refine WtE_sum fun a' ha' => ?_
  set Sh := shift R c₂ (j : 𝕜) A B a' b' with hSh
  show WtE ((X : Biv 𝕜) ^ a' * (bu ((i : 𝕜) - ((k : 𝕜) - 1)) ^ h *
      homA w Sh (bT * bu ((i : 𝕜) - ((k : 𝕜) - 1))) (bu c₂))) μ₁ _ e
  rw [hc₁, bu_zero]
  have hre : (X : Biv 𝕜) ^ a' * ((X : Biv 𝕜) ^ h * homA w Sh (bT * (X : Biv 𝕜)) (bu c₂))
      = X ^ (a' + h) * homA w Sh (bT * (X : Biv 𝕜)) (bu c₂) := by
    rw [pow_add]; ring
  rw [hre]
  refine WtE_mono (WtE_X_pow_mul (WtE_zero (homA w Sh (bT * (X : Biv 𝕜)) (bu c₂)) μ₁ e)
    (a' + h)) ?_
  have k1 : e * (a' + h) = e * a' + e * h := by ring
  have k2 : e * (x + h) = e * x + e * h := by ring
  have k3 : d * (y + b') = d * y + d * b' := by ring
  omega

/-- **Appendix D §2, the `X` direction.** The finite difference `Δ_X` of (7) preserves
condition (3). -/
theorem dxFam_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y h Ag A'' : ℕ} (hAg : Ag + 1 = k)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hA'' : A + w + h ≤ A'')
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y)
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dxFam R Ag A w h) cA cB k ℓ A'' B w x y := by
  intro i hi j hj e d he hd a'' ha'' b' hb'
  have hAgc : ((Ag : ℕ) : 𝕜) = (k : 𝕜) - 1 := by
    have hk : (k : 𝕜) = (Ag : 𝕜) + 1 := by rw [← hAg]; push_cast; ring
    rw [hk]; ring
  have htr : WtE (transl (fun a' => shift R ((i : 𝕜) + 1) (j : 𝕜) A B a' b') A w h
        ((i : 𝕜) - ((k : 𝕜) - 1)) ((i : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * x + d * (y + b'))) e := by
    rcases Nat.lt_or_ge (i + 1) k with hlt | hge
    · exact transl_wtE hcB hR hT hlt hj he hd hb'
    · exact transl_wtE_last R cA cB (by omega) he hd (hlast e d he hd)
  have hsub := subtr_wtE hT hi hj he hd (h := h) hb'
  have hall := WtE_sub htr hsub a''
  rw [← bexp_coeff R hA'' (i : 𝕜) (j : 𝕜) a'' b', bexp_eq R hR, hAgc]
  refine dvd_trans (pow_dvd_pow _ ?_) hall
  have k1 : e * (x + a'') = e * x + e * a'' := by ring
  omega

/-- `Cond3` is literally the hypothesis `hT` of `no_unique_least_slack`, on the step-1 grids. -/
lemma cond3_iff {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ} :
    Cond3 R cA cB k ℓ A B w x y ↔
      (∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
        (X - C (cA * e * dPg (fun n : ℕ => (n : 𝕜)) ℓ j /
            (cB * d * dPg (fun n : ℕ => (n : 𝕜)) k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
          shift R ((fun n : ℕ => (n : 𝕜)) i) ((fun n : ℕ => (n : 𝕜)) j) A B a' b') :=
  Iff.rfl

/-- The last-level hypothesis of `dxFam_cond3` holds for Peilin Liu's choice `h = w - x - y`. -/
lemma hlast_of_sub (w x y : ℕ) (hxy : x + y ≤ w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + (w - x - y)) + d * y := by
  intro e d he hd
  have h1 : x + (w - x - y) = w - y := by omega
  rw [h1]
  calc w = (w - y) + y := by omega
    _ ≤ e * (w - y) + d * y :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ he) (Nat.le_mul_of_pos_left _ hd)

end JSP773.DSec1
