import JSP773.EqBAM1Wt

/-!
# Appendix A §4 for `k ≥ 13`: the uniform weights

Appendix A §4 ends with one weight system for all `k ≥ 13`, indexed by the distance
`a ↦ min a (k-1-a)` truncated at `4`:

  `A = (1, 2, 13/4, 9/2, 23/4)`, `B = (0, 1/4, 1/4, 1/4, 20/(k-4)²)`,
  `R = (2, 13/4, 9/2, 23/4, 23/4)`, `D = 1`.

The appendix verifies (1) only at `k = 13` and then argues the general case in prose
(four monotonicity sentences); plan_A flags that as a source gap.  This file closes it.  The whole
dependence on `k` is carried by five facts about `W_d = C(k-1, d)`:

* `W₀ = 1`, `W₁ = k-1 ≥ 12`;
* `2 W₂ = (k-2) W₁`, `3 W₃ = (k-3) W₂`, `4 W₄ = (k-4) W₃` (Pascal);
* `W₄ ≤ W_d` for `4 ≤ d ≤ (k-1)/2` (unimodality).

With those, (1) splits into: `b` deeper than `a` (`A_b ≥ R_a`, with equality `A_{e+1} = R_e`);
equal buckets (at `q = 1` the four inequalities `R_e ≤ A_e + B_e + D` are equalities, and `q ≥ 2`
uses `R_e ≤ 2 A_e`); `q ≥ 6` (the linear term alone); and `a` deeper than `b` with `q ≤ 5`, which is
seven explicit rational inequalities.  The deepest bucket uses the identity
`B₄ W₄² = (5/4) W₃²`, which is exactly A §4's `B₄(W₄/W_b)² = (5/4)(W₃/W_b)²`.

Inequality (2) becomes `9k/4 + 33/2 - 20(k-1)(k-8)/(k-4)² ≥ 2(k-1)`, which follows from
`(k-1)(k-8) ≤ (k-4)²`; dividing by `k-1` gives A §4's `9/4 + 75/(4(k-1)) - 20(k-8)/(k-4)²`.
-/

noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

/-! ### The weights -/

/-- `W_d = C(k-1, d)` as a rational number. -/
private def Wq (k d : ℕ) : ℚ := (((k - 1).choose d : ℕ) : ℚ)

/-- Distance of a grid level to the nearer endpoint. -/
private def dst (k a : ℕ) : ℕ := min a (k - 1 - a)

/-- The distance truncated at `4`. -/
private def bk (k a : ℕ) : ℕ := min (dst k a) 4

private def Aval : ℕ → ℚ := fun e =>
  if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 13 / 4 else if e = 3 then 9 / 2
  else 23 / 4

private def Rval : ℕ → ℚ := fun e =>
  if e = 0 then 2 else if e = 1 then 13 / 4 else if e = 2 then 9 / 2 else 23 / 4

private def Bval (k : ℕ) : ℕ → ℚ := fun e =>
  if e = 0 then 0 else if e ≤ 3 then 1 / 4 else 20 / ((k : ℚ) - 4) ^ 2

private lemma Aval_pos (e : ℕ) : 0 < Aval e := by
  rw [Aval]; split_ifs <;> norm_num

private lemma Aval_ge_one (e : ℕ) : 1 ≤ Aval e := by
  rw [Aval]; split_ifs <;> norm_num

private lemma Bval_nonneg {k : ℕ} (hk : 13 ≤ k) (e : ℕ) : 0 ≤ Bval k e := by
  have h4 : (0 : ℚ) < (k : ℚ) - 4 := by
    have : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  rw [Bval]; split_ifs <;> [norm_num; norm_num; positivity]

private lemma Rval_le_max (e : ℕ) : Rval e ≤ 23 / 4 := by
  rw [Rval]; split_ifs <;> norm_num

/-- `A_{e+1} = R_e`: a deeper `g`-level already covers the requirement. -/
private lemma Rval_le_Aval {e e' : ℕ} (h : e < e') (h' : e' ≤ 4) : Rval e ≤ Aval e' := by
  interval_cases e' <;> interval_cases e <;> norm_num [Rval, Aval]

/-- `R_e ≤ 2 A_e`, the equal-bucket case with `q ≥ 2`. -/
private lemma Rval_le_two_Aval {e : ℕ} (h : e ≤ 4) : Rval e ≤ 2 * Aval e := by
  interval_cases e <;> norm_num [Rval, Aval]

/-- `R_e ≤ A_e + B_e + D` (in fact an equality), the equal-bucket case with `q = 1`. -/
private lemma Rval_le_one {k e : ℕ} (h : e ≤ 3) : Rval e ≤ Aval e + Bval k e + 1 := by
  interval_cases e <;> norm_num [Rval, Aval, Bval]

/-! ### The binomial row -/

private lemma Wq_pos {k d : ℕ} (hd : d < k) : 0 < Wq k d := by
  have h : 0 < (k - 1).choose d := Nat.choose_pos (by omega)
  rw [Wq]; exact_mod_cast h

private lemma Wq_zero (k : ℕ) : Wq k 0 = 1 := by
  rw [Wq, Nat.choose_zero_right]; norm_num

/-- Pascal's rule in the form `(d+1) W_{d+1} = (k-1-d) W_d`. -/
private lemma Wq_step {k d : ℕ} (hd : d + 1 ≤ k - 1) :
    ((d : ℚ) + 1) * Wq k (d + 1) = ((k : ℚ) - 1 - d) * Wq k d := by
  have h := Nat.choose_succ_right_eq (k - 1) d
  have hc : (((k - 1).choose (d + 1) * (d + 1) : ℕ) : ℚ)
      = (((k - 1).choose d * (k - 1 - d) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub (show d ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega)] at hc
  rw [Wq, Wq]
  linarith [hc]

private lemma Wq_one {k : ℕ} (hk : 13 ≤ k) : Wq k 1 = (k : ℚ) - 1 := by
  have h := Wq_step (k := k) (d := 0) (by omega)
  rw [Wq_zero] at h
  push_cast at h
  linarith [h]

private lemma Wq_two {k : ℕ} (hk : 13 ≤ k) : 2 * Wq k 2 = ((k : ℚ) - 2) * Wq k 1 := by
  have h := Wq_step (k := k) (d := 1) (by omega)
  push_cast at h
  linarith [h]

private lemma Wq_three {k : ℕ} (hk : 13 ≤ k) : 3 * Wq k 3 = ((k : ℚ) - 3) * Wq k 2 := by
  have h := Wq_step (k := k) (d := 2) (by omega)
  push_cast at h
  linarith [h]

private lemma Wq_four {k : ℕ} (hk : 13 ≤ k) : 4 * Wq k 4 = ((k : ℚ) - 4) * Wq k 3 := by
  have h := Wq_step (k := k) (d := 3) (by omega)
  push_cast at h
  linarith [h]

/-- Unimodality of the binomial row below the middle. -/
private lemma choose_mono {N r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ N) :
    N.choose r ≤ N.choose s := by
  induction s with
  | zero => simp_all
  | succ s ih =>
      rcases Nat.lt_or_ge r (s + 1) with h | h
      · exact le_trans (ih (by omega) (by omega))
          (Nat.choose_le_succ_of_lt_half_left (by omega))
      · rw [show r = s + 1 by omega]

private lemma Wq_mono {k r s : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ k - 1) : Wq k r ≤ Wq k s := by
  have h := choose_mono (N := k - 1) hrs hs
  rw [Wq, Wq]; exact_mod_cast h

/-- The level weight is the distance weight. -/
private lemma wt_eq_Wq {k a : ℕ} (ha : a < k) : wt k a = Wq k (dst k a) := by
  rw [wt, Wq, dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

private lemma dst_le_half {k a : ℕ} (ha : a < k) : 2 * dst k a ≤ k - 1 := by
  rw [dst]; omega

private lemma dst_lt {k a : ℕ} (ha : a < k) : dst k a < k := by rw [dst]; omega

private lemma Aval0 : Aval 0 = 1 := by norm_num [Aval]
private lemma Aval1 : Aval 1 = 2 := by norm_num [Aval]
private lemma Aval2 : Aval 2 = 13 / 4 := by norm_num [Aval]
private lemma Aval3 : Aval 3 = 9 / 2 := by norm_num [Aval]
private lemma Aval4 : Aval 4 = 23 / 4 := by norm_num [Aval]
private lemma Rval1 : Rval 1 = 13 / 4 := by norm_num [Rval]
private lemma Rval2 : Rval 2 = 9 / 2 := by norm_num [Rval]
private lemma Rval4 : Rval 4 = 23 / 4 := by norm_num [Rval]
private lemma Bval_mid {k e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) : Bval k e = 1 / 4 := by
  rw [Bval]; rw [if_neg (by omega), if_pos h2]
private lemma Bval_four {k : ℕ} : Bval k 4 = 20 / ((k : ℚ) - 4) ^ 2 := by
  rw [Bval]; norm_num

/-- `C(k-1, a) = C(k-1, dist a)`. -/
private lemma choose_eq_dst {k a : ℕ} (ha : a < k) :
    (k - 1).choose a = (k - 1).choose (dst k a) := by
  rw [dst]
  rcases le_or_gt a (k - 1 - a) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.choose_symm (by omega)]

/-! ### The seven explicit inequalities of the `a` deeper than `b`, `q ≤ 5` case -/

/-- Replacing the ratio by a lower bound. -/
private lemma ratio_step {Rv Av Bv x y ρ : ℚ} {q : ℕ} (hq : 1 ≤ q)
    (hy : 0 < y) (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ) (hxy : ρ * y ≤ x)
    (h : Rv ≤ Av * q + Bv * (ρ / q) ^ 2) :
    Rv ≤ Av * q + Bv * (x / ((q : ℚ) * y)) ^ 2 := by
  have hQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hpos : (0 : ℚ) < (q : ℚ) * y := by positivity
  have e1 : ρ / (q : ℚ) = (ρ * y) / ((q : ℚ) * y) := by field_simp
  have e2 : (ρ * y) / ((q : ℚ) * y) ≤ x / ((q : ℚ) * y) := by gcongr
  have e3 : (ρ / (q : ℚ)) ^ 2 ≤ (x / ((q : ℚ) * y)) ^ 2 := by
    rw [e1]; exact pow_le_pow_left₀ (by positivity) e2 2
  nlinarith [mul_le_mul_of_nonneg_left e3 hBv]

private lemma base_10 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (13 / 4 : ℚ) ≤ 1 * q + 1 / 4 * ((12 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_20 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 1 * q + 1 / 4 * ((66 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_21 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (9 / 2 : ℚ) ≤ 2 * q + 1 / 4 * ((11 / 2 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

private lemma base_30 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 1 * q + c * ((220 : ℚ) / q) ^ 2 := by
  have hsq : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → (0 : ℚ) ≤ ((220 : ℚ) / r) ^ 2 := by
    intro r _ _; positivity
  interval_cases q <;> nlinarith [hc]

private lemma base_31 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 2 * q + c * ((55 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

private lemma base_32 {c : ℚ} (hc : 1 / 4 ≤ c) {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 13 / 4 * q + c * ((10 / 3 : ℚ) / q) ^ 2 := by
  interval_cases q <;> nlinarith [hc]

private lemma base_43 {q : ℕ} (hq : 1 ≤ q) (hq5 : q ≤ 5) :
    (23 / 4 : ℚ) ≤ 9 / 2 * q + 5 / 4 * ((1 : ℚ) / q) ^ 2 := by
  interval_cases q <;> norm_num

/-! ### Inequality (1) of A §4, for every `k ≥ 13` -/

/-- The deepest bucket: `B₄ (W_a/(q W_b))² ≥ (5/4) (W₃/(q W_b))²`, using `4 W₄ = (k-4) W₃`. -/
private lemma deep_bound {k : ℕ} (hk : 13 ≤ k) {x y : ℚ} {q : ℕ} (hq : 1 ≤ q)
    (hy : 0 < y) (hx : Wq k 4 ≤ x) :
    (5 / 4 : ℚ) * (Wq k 3 / ((q : ℚ) * y)) ^ 2 ≤ Bval k 4 * (x / ((q : ℚ) * y)) ^ 2 := by
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk4 : (0 : ℚ) < (k : ℚ) - 4 := by linarith
  have hne : ((k : ℚ) - 4) ≠ 0 := ne_of_gt hk4
  have hQ : (0 : ℚ) < (q : ℚ) := by
    have : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have h4 : 4 * Wq k 4 = ((k : ℚ) - 4) * Wq k 3 := Wq_four hk
  have hW4pos : 0 < Wq k 4 := Wq_pos (k := k) (d := 4) (by omega)
  have hBp : 0 ≤ Bval k 4 := Bval_nonneg hk 4
  have step1 : Bval k 4 * Wq k 4 ^ 2 = 5 / 4 * Wq k 3 ^ 2 := by
    have hW4 : Wq k 4 = ((k : ℚ) - 4) * Wq k 3 / 4 := by linarith
    rw [Bval_four, hW4]
    field_simp
    ring
  have hx2 : Wq k 4 ^ 2 ≤ x ^ 2 := by nlinarith [hx, hW4pos]
  have step2 : Bval k 4 * Wq k 4 ^ 2 ≤ Bval k 4 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 hBp
  have hd : (0 : ℚ) < ((q : ℚ) * y) ^ 2 := by positivity
  have e1 : (5 / 4 : ℚ) * (Wq k 3 / ((q : ℚ) * y)) ^ 2
      = (5 / 4 * Wq k 3 ^ 2) / ((q : ℚ) * y) ^ 2 := by rw [div_pow]; ring
  have e2 : Bval k 4 * (x / ((q : ℚ) * y)) ^ 2 = (Bval k 4 * x ^ 2) / ((q : ℚ) * y) ^ 2 := by
    rw [div_pow]; ring
  rw [e1, e2, ← sub_nonneg, div_sub_div_same]
  exact div_nonneg (by linarith) hd.le

/-- **Inequality (1) of Appendix A §4 for all `k ≥ 13`.** -/
private lemma unif_one {k : ℕ} (hk : 13 ≤ k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      Rval (bk k a) ≤ Aval (bk k b) * q
        + Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (1 : ℚ) else 0) := by
  intro a ha b hb q hq
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hQ1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  have hxa : wt k a = Wq k (dst k a) := wt_eq_Wq ha
  have hxb : wt k b = Wq k (dst k b) := wt_eq_Wq hb
  have hWapos : 0 < Wq k (dst k a) := Wq_pos (dst_lt ha)
  have hWbpos : 0 < Wq k (dst k b) := Wq_pos (dst_lt hb)
  have hBnn : 0 ≤ Bval k (bk k a) := Bval_nonneg hk _
  have hind : (0 : ℚ) ≤ (if (k - 1).choose a = q * (k - 1).choose b then (1 : ℚ) else 0) := by
    split_ifs <;> norm_num
  have hsq : (0 : ℚ) ≤ Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2 :=
    mul_nonneg hBnn (sq_nonneg _)
  have hbka : bk k a ≤ 4 := min_le_right _ _
  have hbkb : bk k b ≤ 4 := min_le_right _ _
  have hdsa : bk k a ≤ 3 → dst k a = bk k a := by intro h; simp only [bk] at h ⊢; omega
  have hdsb : bk k b ≤ 3 → dst k b = bk k b := by intro h; simp only [bk] at h ⊢; omega
  have hdsa4 : bk k a = 4 → 4 ≤ dst k a := by intro h; simp only [bk] at h; omega
  -- the binomial row
  have hw0 : Wq k 0 = 1 := Wq_zero k
  have hw1 : Wq k 1 = (k : ℚ) - 1 := Wq_one hk
  have hw2 : 2 * Wq k 2 = ((k : ℚ) - 2) * Wq k 1 := Wq_two hk
  have hw3 : 3 * Wq k 3 = ((k : ℚ) - 3) * Wq k 2 := Wq_three hk
  have hp1 : (12 : ℚ) ≤ Wq k 1 := by rw [hw1]; linarith
  have hp2 : (66 : ℚ) ≤ Wq k 2 := by nlinarith [hw2, hp1]
  have hp3 : (220 : ℚ) ≤ Wq k 3 := by nlinarith [hw3, hp2]
  have hr21 : (11 / 2 : ℚ) * Wq k 1 ≤ Wq k 2 := by nlinarith [hw2, hp1]
  have hr32 : (10 / 3 : ℚ) * Wq k 2 ≤ Wq k 3 := by nlinarith [hw3, hp2]
  have hr31 : (55 / 3 : ℚ) * Wq k 1 ≤ Wq k 3 := by
    have := mul_le_mul_of_nonneg_left hr21 (show (0 : ℚ) ≤ 10 / 3 by norm_num)
    linarith [hr32]
  rcases lt_trichotomy (bk k a) (bk k b) with hcase | hcase | hcase
  · -- the `g`-level is deeper: `A_b ≥ R_a`
    have h1 : Rval (bk k a) ≤ Aval (bk k b) := Rval_le_Aval hcase hbkb
    have h2 : Aval (bk k b) ≤ Aval (bk k b) * q := by nlinarith [Aval_pos (bk k b)]
    linarith
  · -- equal buckets
    rcases Nat.lt_or_ge (bk k a) 4 with hlt | hge
    · have hea3 : bk k a ≤ 3 := by omega
      have heb3 : bk k b ≤ 3 := by omega
      have hda := hdsa hea3
      have hdb := hdsb heb3
      rcases Nat.lt_or_ge 1 q with hq2 | hq1
      · -- `q ≥ 2`: the linear term suffices
        have hQ2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq2
        have h1 : Rval (bk k a) ≤ 2 * Aval (bk k a) := Rval_le_two_Aval hbka
        have h2 : 2 * Aval (bk k a) ≤ Aval (bk k b) * q := by
          rw [← hcase]; nlinarith [Aval_pos (bk k a)]
        linarith
      · -- `q = 1`: the four equalities `R_e = A_e + B_e + D`
        have hq1' : q = 1 := by omega
        subst hq1'
        have hchoose : (k - 1).choose a = 1 * (k - 1).choose b := by
          rw [choose_eq_dst ha, choose_eq_dst hb, hda, hdb, hcase, one_mul]
        have hwab : wt k a = wt k b := by rw [hxa, hxb, hda, hdb, hcase]
        have hwbne : wt k b ≠ 0 := by rw [hxb]; exact ne_of_gt hWbpos
        have hratio : (wt k a / (((1 : ℕ) : ℚ) * wt k b)) ^ 2 = 1 := by
          rw [hwab, Nat.cast_one, one_mul, div_self hwbne, one_pow]
        rw [if_pos hchoose, hratio, mul_one]
        have hle := Rval_le_one (k := k) (e := bk k a) hea3
        rw [← hcase]
        push_cast
        linarith [hle]
    · -- the deepest bucket on both sides: `R₄ = A₄`
      have he4 : bk k a = 4 := by omega
      have he4' : bk k b = 4 := by omega
      have h1 : Rval (bk k a) ≤ Aval (bk k b) := by rw [he4, he4', Rval4, Aval4]
      have h2 : Aval (bk k b) ≤ Aval (bk k b) * q := by nlinarith [Aval_pos (bk k b)]
      linarith
  · -- the `f`-level is deeper
    have heb3 : bk k b ≤ 3 := by omega
    have hdb := hdsb heb3
    have hybpos : 0 < Wq k (bk k b) := by rw [← hdb]; exact hWbpos
    rcases le_or_gt q 5 with hq5 | hq6
    · have key : Rval (bk k a) ≤ Aval (bk k b) * q
          + Bval k (bk k a) * (wt k a / ((q : ℚ) * wt k b)) ^ 2 := by
        rw [hxa, hxb, hdb]
        have heb : bk k b = 0 ∨ bk k b = 1 ∨ bk k b = 2 ∨ bk k b = 3 := by omega
        have hea : bk k a = 1 ∨ bk k a = 2 ∨ bk k a = 3 ∨ bk k a = 4 := by omega
        rcases hea with hea | hea | hea | hea
        · -- `a` at distance 1, so `b` at distance 0
          have heb0 : bk k b = 0 := by omega
          rw [hdsa (by omega), hea, heb0, Rval1, Aval0, Bval_mid (by omega) (by omega)]
          exact ratio_step (ρ := 12) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
            (by rw [hw0]; linarith [hp1]) (base_10 hq hq5)
        · -- `a` at distance 2
          rw [hdsa (by omega), hea, Rval2, Bval_mid (by omega) (by omega)]
          rcases heb with heb | heb | heb | heb
          · rw [heb, Aval0]
            exact ratio_step (ρ := 66) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
              (by rw [hw0]; linarith [hp2]) (base_20 hq hq5)
          · rw [heb, Aval1]
            exact ratio_step (ρ := 11 / 2) hq (by linarith [hp1]) (by norm_num) (by norm_num)
              (by linarith [hr21]) (base_21 hq hq5)
          · omega
          · omega
        · -- `a` at distance 3
          rw [hdsa (by omega), hea, show Rval 3 = (23 / 4 : ℚ) by norm_num [Rval],
            Bval_mid (by omega) (by omega)]
          rcases heb with heb | heb | heb | heb
          · rw [heb, Aval0]
            exact ratio_step (ρ := 220) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
              (by rw [hw0]; linarith [hp3]) (base_30 (by norm_num) hq hq5)
          · rw [heb, Aval1]
            exact ratio_step (ρ := 55 / 3) hq (by linarith [hp1]) (by norm_num) (by norm_num)
              (by linarith [hr31]) (base_31 (by norm_num) hq hq5)
          · rw [heb, Aval2]
            exact ratio_step (ρ := 10 / 3) hq (by linarith [hp2]) (by norm_num) (by norm_num)
              (by linarith [hr32]) (base_32 (by norm_num) hq hq5)
          · omega
        · -- `a` in the deepest bucket: use `B₄ W₄² = (5/4) W₃²`
          have hmono : Wq k 4 ≤ Wq k (dst k a) := Wq_mono (hdsa4 hea) (dst_le_half ha)
          have hdeep := deep_bound hk (x := Wq k (dst k a)) (y := Wq k (bk k b)) hq hybpos hmono
          have hbase : Rval 4 ≤ Aval (bk k b) * q
              + 5 / 4 * (Wq k 3 / ((q : ℚ) * Wq k (bk k b))) ^ 2 := by
            rw [Rval4]
            rcases heb with heb | heb | heb | heb
            · rw [heb, Aval0]
              exact ratio_step (ρ := 220) hq (by rw [hw0]; norm_num) (by norm_num) (by norm_num)
                (by rw [hw0]; linarith [hp3]) (base_30 (by norm_num) hq hq5)
            · rw [heb, Aval1]
              exact ratio_step (ρ := 55 / 3) hq (by linarith [hp1]) (by norm_num) (by norm_num)
                (by linarith [hr31]) (base_31 (by norm_num) hq hq5)
            · rw [heb, Aval2]
              exact ratio_step (ρ := 10 / 3) hq (by linarith [hp2]) (by norm_num) (by norm_num)
                (by linarith [hr32]) (base_32 (by norm_num) hq hq5)
            · rw [heb, Aval3]
              exact ratio_step (ρ := 1) hq (by linarith [hp3]) (by norm_num) (by norm_num)
                (by linarith) (base_43 hq hq5)
          rw [hea]
          linarith [hbase, hdeep]
      linarith
    · -- `q ≥ 6`: the linear term alone
      have hQ6 : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
      have h1 : Rval (bk k a) ≤ 23 / 4 := Rval_le_max _
      have h2 : (23 / 4 : ℚ) ≤ Aval (bk k b) * q := by nlinarith [Aval_ge_one (bk k b)]
      linarith

/-! ### Inequality (2) of A §4, for every `k ≥ 13` -/

/-- A level-indexed weight that only depends on the bucket sums to `k·v 4` minus the eight
boundary corrections. -/
private lemma sum_bucket {k : ℕ} (hk : 13 ≤ k) (v : ℕ → ℚ) :
    ∑ a ∈ range k, v (bk k a)
      = (k : ℚ) * v 4 - ((v 4 - v 0) + (v 4 - v 1) + (v 4 - v 2) + (v 4 - v 3)) * 2 := by
  have hb0 : bk k 0 = 0 := by simp only [bk, dst]; omega
  have hb1 : bk k 1 = 1 := by simp only [bk, dst]; omega
  have hb2 : bk k 2 = 2 := by simp only [bk, dst]; omega
  have hb3 : bk k 3 = 3 := by simp only [bk, dst]; omega
  have hc0 : bk k (k - 1) = 0 := by simp only [bk, dst]; omega
  have hc1 : bk k (k - 2) = 1 := by simp only [bk, dst]; omega
  have hc2 : bk k (k - 3) = 2 := by simp only [bk, dst]; omega
  have hc3 : bk k (k - 4) = 3 := by simp only [bk, dst]; omega
  have hmid : ∀ a, 4 ≤ a → a + 5 ≤ k → bk k a = 4 := by
    intro a h1 h2; simp only [bk, dst]; omega
  have hsum : ∑ a ∈ range k, v (bk k a)
      = (k : ℚ) * v 4 - ∑ a ∈ range k, (v 4 - v (bk k a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  congr 1
  have hsplit : ∑ a ∈ range k, (v 4 - v (bk k a))
      = (∑ a ∈ Finset.Ico 0 4, (v 4 - v (bk k a)))
        + (∑ a ∈ Finset.Ico 4 (k - 4), (v 4 - v (bk k a)))
        + (∑ a ∈ Finset.Ico (k - 4) k, (v 4 - v (bk k a))) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun a => v 4 - v (bk k a)) (show (0 : ℕ) ≤ 4 by omega)
        (show (4 : ℕ) ≤ k by omega),
      ← Finset.sum_Ico_consecutive (fun a => v 4 - v (bk k a)) (show (4 : ℕ) ≤ k - 4 by omega)
        (show k - 4 ≤ k by omega)]
    ring
  have hfirst : ∑ a ∈ Finset.Ico 0 4, (v 4 - v (bk k a))
      = (v 4 - v (bk k 0)) + (v 4 - v (bk k 1)) + (v 4 - v (bk k 2)) + (v 4 - v (bk k 3)) := by
    rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hzero : ∑ a ∈ Finset.Ico 4 (k - 4), (v 4 - v (bk k a)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    rw [hmid x hx.1 (by omega)]
    ring
  have hlast : ∑ a ∈ Finset.Ico (k - 4) k, (v 4 - v (bk k a))
      = (v 4 - v (bk k (k - 4))) + (v 4 - v (bk k (k - 3))) + (v 4 - v (bk k (k - 2)))
        + (v 4 - v (bk k (k - 1))) := by
    have h1 : Finset.Ico (k - 4) k = {k - 4, k - 3, k - 2, k - 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  rw [hsplit, hfirst, hzero, hlast, hb0, hb1, hb2, hb3, hc0, hc1, hc2, hc3]
  ring

/-- **Inequality (2) of Appendix A §4 for all `k ≥ 13`**: it reduces to `(k-1)(k-8) ≤ (k-4)²`. -/
private lemma unif_two {k : ℕ} (hk : 13 ≤ k) :
    2 * (1 : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * ((∑ a ∈ range k, Rval (bk k a)) - ∑ a ∈ range k, Bval k (bk k a))
        - (k : ℚ) * ∑ b ∈ range k, Aval (bk k b) := by
  have hkQ : (13 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk4 : (0 : ℚ) < (k : ℚ) - 4 := by linarith
  have hT : (0 : ℚ) < ((k : ℚ) - 4) ^ 2 := by positivity
  have eA : ∑ b ∈ range k, Aval (bk k b) = (k : ℚ) * (23 / 4) - 49 / 2 := by
    rw [sum_bucket hk Aval, Aval0, Aval1, Aval2, Aval3, Aval4]; ring
  have eR : ∑ a ∈ range k, Rval (bk k a) = (k : ℚ) * (23 / 4) - 15 := by
    rw [sum_bucket hk Rval, Rval4, show Rval 0 = (2 : ℚ) by norm_num [Rval], Rval1, Rval2,
      show Rval 3 = (23 / 4 : ℚ) by norm_num [Rval]]
    ring
  have eB : ∑ a ∈ range k, Bval k (bk k a)
      = (k : ℚ) * (20 / ((k : ℚ) - 4) ^ 2)
        - ((20 / ((k : ℚ) - 4) ^ 2) + ((20 / ((k : ℚ) - 4) ^ 2) - 1 / 4) * 3) * 2 := by
    rw [sum_bucket hk (Bval k), Bval_four, show Bval k 0 = (0 : ℚ) by rw [Bval]; norm_num,
      Bval_mid (k := k) (e := 1) (by omega) (by omega),
      Bval_mid (k := k) (e := 2) (by omega) (by omega),
      Bval_mid (k := k) (e := 3) (by omega) (by omega)]
    ring
  have hkey : ((k : ℚ) - 1) * ((k : ℚ) - 8) * (20 / ((k : ℚ) - 4) ^ 2) ≤ 20 := by
    have h1 : ((k : ℚ) - 1) * ((k : ℚ) - 8) ≤ ((k : ℚ) - 4) ^ 2 := by nlinarith
    have h2 : ((k : ℚ) - 1) * ((k : ℚ) - 8) * (20 / ((k : ℚ) - 4) ^ 2)
        = 20 * (((k : ℚ) - 1) * ((k : ℚ) - 8)) / ((k : ℚ) - 4) ^ 2 := by ring
    rw [h2, div_le_iff₀ hT]
    nlinarith [h1]
  rw [eA, eR, eB]
  nlinarith [hkey, hkQ]

/-- **Appendix A §4**, the uniform weights: the extremal configuration is impossible for
`k ≥ 13`. -/
theorem false_uniform {ι : Type*} {k m n : ℕ} (C : Cfg ι k m n) (hk : 13 ≤ k) : False :=
  C.false_of_weights (fun b => Aval (bk k b)) (fun a => Bval k (bk k a))
    (fun a => Rval (bk k a)) 1 (fun b _ => Aval_pos _) (fun a _ => Bval_nonneg hk _)
    (by norm_num) (unif_one hk) (unif_two hk)

end Cfg

end JSP773.EqBA1
