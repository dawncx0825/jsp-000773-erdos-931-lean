import JSP773.DPresX

/-!
# Appendix D §2: the `Y` operator preserves condition (3)

The mirror image of `JSP773.DSec1.dxFam_cond3`. The pole

```
μ(i, j) = cA ⬝ e ⬝ P'(y_j) / (cB ⬝ d ⬝ P'(x_i))
```

depends on `j` through the *numerator*, so going from level `j` to level `j + 1` multiplies it by
`P'(y_{j+1})/P'(y_j) = (j + 1)/(j - ℓ + 1)`, the *reciprocal* of the `X`-direction factor. Writing
`d₁ = j - (ℓ-1)`, `d₂ = j + 1`, `μ₁ = μ(i, j)`, `μ₂ = μ(i, j+1)`, that reads `μ₂ d₁ = μ₁ d₂`, and
the translated deviation is

```
L' = T (v + d₂) - μ₂ (v + d₁) = v (T - μ₂) + d₂ (T - μ₁) ,
```

i.e. `bL μ₁ μ₂ d₂` again. The weight carried by the `Y` index is `d`, not `e`, so every `WtE` here
is taken with weight `d`; at the last level `j = ℓ - 1` the factor `d₁` vanishes and the required
order drops to zero because `d h ≥ w - e x - d y`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Consecutive poles in the `Y` direction: `μ₂ d₁ = μ₁ d₂`. -/
lemma muP_mul_eqY {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ e d i j : ℕ} (hd : 1 ≤ d) (hi : i < k)
    (hj : j + 1 < ℓ) :
    muP cA cB k ℓ e d i (j + 1) * ((j : 𝕜) - ((ℓ : 𝕜) - 1))
      = muP cA cB k ℓ e d i j * ((j : 𝕜) + 1) := by
  have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 := dPg_int_ne_zero k i hi
  have hrat : ((j : 𝕜) - ((ℓ : 𝕜) - 1)) * dPg (fun n : ℕ => (n : 𝕜)) ℓ (j + 1)
      = ((j : 𝕜) + 1) * dPg (fun n : ℕ => (n : 𝕜)) ℓ j := dPg_int_ratio ℓ j hj
  have hD : cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcB hd0) h1
  rw [muP, muP, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hD hD]
  linear_combination (cA * (e : 𝕜) * (cB * (d : 𝕜) * dPg (fun n : ℕ => (n : 𝕜)) k i)) * hrat

/-! ### The two summands of (7) in the `Y` direction -/

/-- The subtracted summand `Y^(w+h) R` keeps the weighted order. -/
lemma subtrY_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} {k ℓ A B w x y : ℕ}
    (hT : Cond3 R cA cB k ℓ A B w x y) {i j e d a' h : ℕ}
    (hi : i < k) (hj : j < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (ha' : a' < A) :
    WtE (subtr (fun b' => shift R (i : 𝕜) (j : 𝕜) A B a' b') B w h (j : 𝕜))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  refine WtE_sum fun b' hb' => ?_
  rw [mem_range] at hb'
  have h1 : WtE (C (shift R (i : 𝕜) (j : 𝕜) A B a' b') : Biv 𝕜)
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * (y + b'))) d :=
    WtE_C (hT i hi j hj e d he hd a' ha' b' hb')
  refine WtE_mono (WtE_X_pow_mul
    (WtE_mul (WtE_zero (bu (j : 𝕜) ^ (w + h)) (muP cA cB k ℓ e d i j) d) h1) b') ?_
  have k1 : d * (y + b') = d * y + d * b' := by ring
  omega

/-- The translated summand, away from the last `Y` level. -/
lemma translY_wtE {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0) {k ℓ A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hT : Cond3 R cA cB k ℓ A B w x y)
    {i j e d a' h : ℕ} (hi : i < k) (hj : j + 1 < ℓ) (he : 1 ≤ e) (hd : 1 ≤ d) (ha' : a' < A) :
    WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
          ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  have hcast : ((j + 1 : ℕ) : 𝕜) = (j : 𝕜) + 1 := by push_cast; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set μ₂ : 𝕜 := muP cA cB k ℓ e d i (j + 1) with hμ₂
  set d₁ : 𝕜 := (j : 𝕜) - ((ℓ : 𝕜) - 1) with hd₁
  set d₂ : 𝕜 := (j : 𝕜) + 1 with hd₂
  have hLeq : bT * bu d₂ - C (C μ₂) * bu d₁ = bL μ₁ μ₂ d₂ :=
    bL_eq μ₁ μ₂ d₂ d₁ (muP_mul_eqY hcB hd hi hj)
  refine WtE_sum fun b' hb' => ?_
  rw [mem_range] at hb'
  obtain ⟨q, hq⟩ := hT i hi (j + 1) hj e d he hd a' ha' b' hb'
  rw [hcast, ← hμ₂] at hq
  set N := w - (e * (x + a') + d * (y + b')) with hN
  set Sh := shift R (i : 𝕜) d₂ A B a' b' with hSh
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
      have hle := shift_natDegree_le hR (i : 𝕜) d₂ A B a' b'
      rw [← hSh] at hle
      omega
  have hhom : homA w Sh (bT * bu d₂) (bu d₁)
      = bL μ₁ μ₂ d₂ ^ N * homA m q (bT * bu d₂) (bu d₁) := by
    rw [hm, hq, homA_factor μ₂ hqd N, algMap_biv, hLeq]
  show WtE ((X : Biv 𝕜) ^ b' * (bu d₁ ^ h * homA w Sh (bT * bu d₂) (bu d₁))) μ₁ _ d
  rw [hhom]
  have hpow := WtE_pow (WtE_bL μ₁ μ₂ d₂ hd) N
  rw [mul_one] at hpow
  have hz₁ : WtE (bu d₁ ^ h) μ₁ 0 d := WtE_zero _ _ _
  have hz₂ : WtE (homA m q (bT * bu d₂) (bu d₁)) μ₁ 0 d := WtE_zero _ _ _
  refine WtE_mono (WtE_X_pow_mul (WtE_mul hz₁ (WtE_mul hpow hz₂)) b') ?_
  have k1 : d * (y + b') = d * y + d * b' := by ring
  omega

/-- The translated summand at the last `Y` level, where `v^h` makes the required order vanish. -/
lemma translY_wtE_last (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) {k ℓ A B w x y : ℕ}
    {i j e d a' h : ℕ} (hjl : j + 1 = ℓ) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hlast : w ≤ e * x + d * (y + h)) :
    WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
          ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
  have hd₁ : ((j : 𝕜) - ((ℓ : 𝕜) - 1)) = 0 := by
    have hl : (ℓ : 𝕜) = (j : 𝕜) + 1 := by rw [← hjl]; push_cast; ring
    rw [hl]; ring
  set μ₁ : 𝕜 := muP cA cB k ℓ e d i j with hμ₁
  set d₂ : 𝕜 := (j : 𝕜) + 1 with hd₂
  refine WtE_sum fun b' hb' => ?_
  set Sh := shift R (i : 𝕜) d₂ A B a' b' with hSh
  show WtE ((X : Biv 𝕜) ^ b' * (bu ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ^ h *
      homA w Sh (bT * bu d₂) (bu ((j : 𝕜) - ((ℓ : 𝕜) - 1))))) μ₁ _ d
  rw [hd₁, bu_zero]
  have hre : (X : Biv 𝕜) ^ b' * ((X : Biv 𝕜) ^ h * homA w Sh (bT * bu d₂) (X : Biv 𝕜))
      = X ^ (b' + h) * homA w Sh (bT * bu d₂) (X : Biv 𝕜) := by
    rw [pow_add]; ring
  rw [hre]
  refine WtE_mono (WtE_X_pow_mul (WtE_zero (homA w Sh (bT * bu d₂) (X : Biv 𝕜)) μ₁ d)
    (b' + h)) ?_
  have k1 : d * (b' + h) = d * b' + d * h := by ring
  have k2 : d * (y + h) = d * y + d * h := by ring
  have k3 : e * (x + a') = e * x + e * a' := by ring
  omega

/-- **Appendix D §2, the `Y` direction.** The finite difference `Δ_Y` of (7) preserves
condition (3). -/
theorem dyFam_cond3 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y h Bg B'' : ℕ} (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hB'' : B + w + h ≤ B'')
    (hlast : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h))
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dyFam R Bg B w h) cA cB k ℓ A B'' w x y := by
  intro i hi j hj e d he hd a' ha' b'' hb''
  have hBgc : ((Bg : ℕ) : 𝕜) = (ℓ : 𝕜) - 1 := by
    have hl : (ℓ : 𝕜) = (Bg : 𝕜) + 1 := by rw [← hBg]; push_cast; ring
    rw [hl]; ring
  have htr : WtE (translY (fun b' => shift R (i : 𝕜) ((j : 𝕜) + 1) A B a' b') B w h
        ((j : 𝕜) - ((ℓ : 𝕜) - 1)) ((j : 𝕜) + 1))
      (muP cA cB k ℓ e d i j) (w - (e * (x + a') + d * y)) d := by
    rcases Nat.lt_or_ge (j + 1) ℓ with hlt | hge
    · exact translY_wtE hcB hR hT hi hlt he hd ha'
    · exact translY_wtE_last R cA cB (by omega) he hd (hlast e d he hd)
  have hsub := subtrY_wtE hT hi hj he hd (h := h) ha'
  have hall := WtE_sub htr hsub b''
  rw [← bexpY_coeff R hB'' (i : 𝕜) (j : 𝕜) a' b'', bexpY_eq R hR, hBgc]
  refine dvd_trans (pow_dvd_pow _ ?_) hall
  have k1 : d * (y + b'') = d * y + d * b'' := by ring
  omega

/-- The last-level hypothesis of `dyFam_cond3` holds for Peilin Liu's choice `h = w - x - y`. -/
lemma hlast_of_subY (w x y : ℕ) (hxy : x + y ≤ w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + (w - x - y)) := by
  intro e d he hd
  have h1 : y + (w - x - y) = w - x := by omega
  rw [h1]
  calc w = x + (w - x) := by omega
    _ ≤ e * x + d * (w - x) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ he) (Nat.le_mul_of_pos_left _ hd)

/-! ### One full step of §2

Both finite differences, taken with Peilin Liu's `h = w - x - y`, applied in turn. This is the form
§§3.1–3.2 iterate: a single step raises the two shift ranges to `A''` and `B''` and leaves
condition (3) in place, with the same `w`, `x`, `y` and the same pole.
-/

theorem step2 {R : ℕ → ℕ → 𝕜[X]} {cA cB : 𝕜} (hcB : cB ≠ 0)
    {k ℓ A B w x y Ag Bg A'' B'' : ℕ} (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxy : x + y ≤ w)
    (hA'' : A + w + (w - x - y) ≤ A'') (hB'' : B + w + (w - x - y) ≤ B'')
    (hT : Cond3 R cA cB k ℓ A B w x y) :
    Cond3 (dyFam (dxFam R Ag A w (w - x - y)) Bg B w (w - x - y)) cA cB k ℓ A'' B'' w x y :=
  dyFam_cond3 hcB hBg (fun a b => dxFam_natDegree_le R Ag A w (w - x - y) a b) hB''
    (hlast_of_subY w x y hxy)
    (dxFam_cond3 hcB hAg hR hA'' (hlast_of_sub w x y hxy) hT)

end JSP773.DSec1
