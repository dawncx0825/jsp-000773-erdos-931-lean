import JSP773.Interface

/-!
# Rational functions: derivative, order at a point, order at infinity

Shared infrastructure for Appendices B and C (and the two-pole parts of Appendix A).
Everything is over an arbitrary field `F`; hypotheses `[CharZero F]`, `[IsAlgClosed F]` are added
only where needed.

* `RF.deriv h` : the derivative `d/dX` of `h : RatFunc F`.
* `RF.ordAt τ h : ℤ` : order of vanishing at `τ` (negative = pole); junk value `0` at `h = 0`.
* `RF.ordInf h : ℤ` : order of vanishing at `∞`, i.e. `- h.intDegree`; junk value `0` at `h = 0`.
* `RF.OrdGE τ n h` : `h = 0 ∨ n ≤ ordAt τ h`; `RF.InfGE n h` : `h = 0 ∨ n ≤ ordInf h`.
  These filtrations are closed under `+`, `*`, and `deriv` (shifting by `-1` at finite points and
  by `+1` at infinity).
* `RF.eq_zero_of_orders` : regular away from `δ`, pole of order `≤ e` at `δ`, zero of order `> e`
  at `∞` ⟹ zero.
-/

noncomputable section

namespace JSP773.RF

open Polynomial

variable {F : Type*} [Field F]

/-- The polynomial `p` as a rational function. -/
abbrev ofPoly (p : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) p

/-- `d/dX` on `RatFunc F`. -/
def deriv (h : RatFunc F) : RatFunc F :=
  ofPoly (derivative h.num * h.denom - h.num * derivative h.denom) / ofPoly h.denom ^ 2

/-! ### Private helpers (not part of the frozen interface) -/

private theorem ofPoly_ne_zero {p : F[X]} (hp : p ≠ 0) : ofPoly p ≠ (0 : RatFunc F) :=
  RatFunc.algebraMap_ne_zero hp

private theorem ofPoly_denom_ne_zero (f : RatFunc F) : ofPoly f.denom ≠ (0 : RatFunc F) :=
  RatFunc.algebraMap_ne_zero f.denom_ne_zero

private theorem ofPoly_zero : ofPoly (0 : F[X]) = (0 : RatFunc F) := map_zero _

private theorem ofPoly_one : ofPoly (1 : F[X]) = (1 : RatFunc F) := map_one _

private theorem ofPoly_add (p q : F[X]) : ofPoly (p + q) = ofPoly p + ofPoly q := map_add _ _ _

private theorem ofPoly_sub (p q : F[X]) : ofPoly (p - q) = ofPoly p - ofPoly q := map_sub _ _ _

private theorem ofPoly_mul (p q : F[X]) : ofPoly (p * q) = ofPoly p * ofPoly q := map_mul _ _ _

private theorem ofPoly_neg (p : F[X]) : ofPoly (-p) = -ofPoly p := map_neg _ _

private theorem ofPoly_pow (p : F[X]) (n : ℕ) : ofPoly (p ^ n) = ofPoly p ^ n := map_pow _ _ _

private theorem ofPoly_C (c : F) : ofPoly (Polynomial.C c) = (RatFunc.C c : RatFunc F) :=
  RatFunc.algebraMap_C c

private theorem ofPoly_X : ofPoly (Polynomial.X : F[X]) = (RatFunc.X : RatFunc F) :=
  RatFunc.algebraMap_X

private theorem exists_repr (f : RatFunc F) : ∃ p q : F[X], q ≠ 0 ∧ f = ofPoly p / ofPoly q :=
  ⟨f.num, f.denom, f.denom_ne_zero, (RatFunc.num_div_denom f).symm⟩

private theorem X_sub_C_eq (τ : F) :
    (RatFunc.X - RatFunc.C τ : RatFunc F) = ofPoly (Polynomial.X - Polynomial.C τ) := by
  rw [ofPoly_sub, ofPoly_X, ofPoly_C]

private theorem X_sub_C_ne_zero' (τ : F) : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := by
  rw [X_sub_C_eq]; exact ofPoly_ne_zero (Polynomial.X_sub_C_ne_zero τ)

private theorem add_eq_div (f g : RatFunc F) :
    f + g = ofPoly (f.num * g.denom + f.denom * g.num) / ofPoly (f.denom * g.denom) :=
  (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).mp
    (RatFunc.num_denom_add f g)

private theorem mul_eq_div (f g : RatFunc F) :
    f * g = ofPoly (f.num * g.num) / ofPoly (f.denom * g.denom) :=
  (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).mp
    (RatFunc.num_denom_mul f g)

theorem deriv_div (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
    deriv (ofPoly p / ofPoly q) =
      ofPoly (derivative p * q - p * derivative q) / ofPoly q ^ 2 := by
  set f : RatFunc F := ofPoly p / ofPoly q with hf
  have H : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have H' := congrArg Polynomial.derivative H
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at H'
  rw [deriv, div_eq_div_iff (pow_ne_zero 2 (ofPoly_denom_ne_zero f))
      (pow_ne_zero 2 (ofPoly_ne_zero hq)),
    ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  refine congrArg (algebraMap F[X] (RatFunc F)) ?_
  linear_combination (f.denom * q) * H'
    - (derivative f.denom * q + f.denom * derivative q) * H

theorem deriv_ofPoly (p : F[X]) : deriv (ofPoly p) = ofPoly (derivative p) := by
  have h := deriv_div p (q := (1 : F[X])) one_ne_zero
  simpa using h

@[simp] theorem deriv_zero : deriv (0 : RatFunc F) = 0 := by
  simpa using deriv_ofPoly (0 : F[X])

@[simp] theorem deriv_one : deriv (1 : RatFunc F) = 0 := by
  simpa using deriv_ofPoly (1 : F[X])

@[simp] theorem deriv_C (c : F) : deriv (RatFunc.C c) = 0 := by
  have h := deriv_ofPoly (Polynomial.C c)
  rw [ofPoly_C, Polynomial.derivative_C, ofPoly_zero] at h
  exact h

@[simp] theorem deriv_X : deriv (RatFunc.X : RatFunc F) = 1 := by
  have h := deriv_ofPoly (Polynomial.X : F[X])
  rw [ofPoly_X, Polynomial.derivative_X, ofPoly_one] at h
  exact h

theorem deriv_add (f g : RatFunc F) : deriv (f + g) = deriv f + deriv g := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  obtain ⟨c, d, hd, rfl⟩ := exists_repr g
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  have hd' : ofPoly d ≠ (0 : RatFunc F) := ofPoly_ne_zero hd
  rw [div_add_div _ _ hb' hd']
  simp only [← map_mul, ← map_add]
  rw [deriv_div _ (mul_ne_zero hb hd), deriv_div _ hb, deriv_div _ hd]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp
  ring

theorem deriv_neg (f : RatFunc F) : deriv (-f) = -deriv f := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  rw [← neg_div]
  simp only [← map_neg]
  rw [deriv_div _ hb, deriv_div _ hb, ← neg_div]
  simp only [map_neg, map_sub, map_mul, neg_mul]
  ring_nf

theorem deriv_sub (f g : RatFunc F) : deriv (f - g) = deriv f - deriv g := by
  rw [sub_eq_add_neg, deriv_add, deriv_neg, sub_eq_add_neg]

theorem deriv_mul (f g : RatFunc F) : deriv (f * g) = deriv f * g + f * deriv g := by
  obtain ⟨a, b, hb, rfl⟩ := exists_repr f
  obtain ⟨c, d, hd, rfl⟩ := exists_repr g
  have hb' : ofPoly b ≠ (0 : RatFunc F) := ofPoly_ne_zero hb
  have hd' : ofPoly d ≠ (0 : RatFunc F) := ofPoly_ne_zero hd
  rw [div_mul_div_comm]
  simp only [← map_mul]
  rw [deriv_div _ (mul_ne_zero hb hd), deriv_div _ hb, deriv_div _ hd]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp
  ring

theorem deriv_C_mul (c : F) (f : RatFunc F) : deriv (RatFunc.C c * f) = RatFunc.C c * deriv f := by
  rw [deriv_mul, deriv_C, zero_mul, zero_add]

theorem deriv_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc F) :
    deriv (∑ i ∈ s, f i) = ∑ i ∈ s, deriv (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, deriv_add, ih]

theorem deriv_pow (f : RatFunc F) (n : ℕ) :
    deriv (f ^ n) = (n : RatFunc F) * f ^ (n - 1) * deriv f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, deriv_mul, ih]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hfm : f ^ (m - 1) * f = f ^ m := by
        rw [← pow_succ]
        congr 1
        omega
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination ((m : RatFunc F) * deriv f) * hfm

theorem deriv_inv (f : RatFunc F) : deriv f⁻¹ = -deriv f / f ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hinv : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
    have h : deriv f * f⁻¹ + f * deriv f⁻¹ = 0 := by
      rw [← deriv_mul, hinv, deriv_one]
    rw [eq_div_iff (pow_ne_zero 2 hf)]
    linear_combination f * h - deriv f * hinv

theorem deriv_div' (f g : RatFunc F) (hg : g ≠ 0) :
    deriv (f / g) = (deriv f * g - f * deriv g) / g ^ 2 := by
  rw [div_eq_mul_inv, deriv_mul, deriv_inv]
  field_simp
  ring

theorem deriv_zpow (f : RatFunc F) (hf : f ≠ 0) (n : ℤ) :
    deriv (f ^ n) = (n : RatFunc F) * f ^ (n - 1) * deriv f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [zpow_natCast, deriv_pow]
      have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [h1, zpow_natCast]
      simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hp1 : f ^ ((k : ℕ) + 1) ≠ 0 := pow_ne_zero _ hf
      have hp2 : f ^ ((k : ℕ) + 2) ≠ 0 := pow_ne_zero _ hf
      rw [zpow_neg, zpow_natCast, deriv_inv, deriv_pow]
      have h2 : -((k + 1 : ℕ) : ℤ) - 1 = -(((k + 2 : ℕ) : ℤ)) := by push_cast; ring
      rw [h2, zpow_neg, zpow_natCast]
      simp only [Nat.add_sub_cancel]
      rw [div_eq_iff (pow_ne_zero 2 hp1)]
      field_simp
      push_cast
      ring

/-- The derivative as an `F`-derivation. -/
def derivation : Derivation F (RatFunc F) (RatFunc F) where
  toFun := deriv
  map_add' := deriv_add
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply, RatFunc.smul_eq_C_mul]
    exact deriv_C_mul c f
  map_one_eq_zero' := deriv_one
  leibniz' := by
    intro f g
    simp only [smul_eq_mul]
    show deriv (f * g) = f * deriv g + g * deriv f
    rw [deriv_mul]
    ring

@[simp] theorem derivation_apply (h : RatFunc F) : derivation h = deriv h := rfl

/-! ### Order at a finite point -/

/-- Order of vanishing at `τ`; equals `0` for `h = 0`. -/
def ordAt (τ : F) (h : RatFunc F) : ℤ :=
  (h.num.rootMultiplicity τ : ℤ) - (h.denom.rootMultiplicity τ : ℤ)

/-! Private helpers on `rootMultiplicity`. -/

private theorem rm_one (τ : F) : (1 : F[X]).rootMultiplicity τ = 0 :=
  Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])

private theorem rm_neg (τ : F) (p : F[X]) : (-p).rootMultiplicity τ = p.rootMultiplicity τ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine le_antisymm ?_ ?_
  · exact (Polynomial.le_rootMultiplicity_iff hp).2
      (dvd_neg.1 (Polynomial.pow_rootMultiplicity_dvd (-p) τ))
  · exact (Polynomial.le_rootMultiplicity_iff (neg_ne_zero.2 hp)).2
      (dvd_neg.2 (Polynomial.pow_rootMultiplicity_dvd p τ))

private theorem rm_pow (τ : F) {p : F[X]} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).rootMultiplicity τ = n * p.rootMultiplicity τ := by
  induction n with
  | zero => simp [rm_one]
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih]
    ring

private theorem rm_add_ge (τ : F) {P Q : F[X]} (hPQ : P + Q ≠ 0) :
    min (P.rootMultiplicity τ) (Q.rootMultiplicity τ) ≤ (P + Q).rootMultiplicity τ := by
  refine (Polynomial.le_rootMultiplicity_iff hPQ).2 (dvd_add ?_ ?_)
  · exact dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (Polynomial.pow_rootMultiplicity_dvd P τ)
  · exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (Polynomial.pow_rootMultiplicity_dvd Q τ)

private theorem rm_add_eq_of_lt (τ : F) {P Q : F[X]} (hP : P ≠ 0)
    (h : P.rootMultiplicity τ < Q.rootMultiplicity τ) :
    P + Q ≠ 0 ∧ (P + Q).rootMultiplicity τ = P.rootMultiplicity τ := by
  have hPQ : P + Q ≠ 0 := by
    intro h0
    have hQ : Q = -P := by linear_combination h0
    rw [hQ, rm_neg] at h
    exact lt_irrefl _ h
  refine ⟨hPQ, le_antisymm ?_ ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 : (Polynomial.X - Polynomial.C τ) ^ (P.rootMultiplicity τ + 1) ∣ P + Q :=
      dvd_trans (pow_dvd_pow _ hc) (Polynomial.pow_rootMultiplicity_dvd _ τ)
    have h2 : (Polynomial.X - Polynomial.C τ) ^ (P.rootMultiplicity τ + 1) ∣ Q :=
      dvd_trans (pow_dvd_pow _ h) (Polynomial.pow_rootMultiplicity_dvd _ τ)
    exact Polynomial.pow_rootMultiplicity_not_dvd hP τ (by simpa using dvd_sub h1 h2)
  · have := rm_add_ge τ hPQ
    omega

private theorem rm_num_or_denom_eq_zero (f : RatFunc F) (τ : F) (hf : f ≠ 0) :
    f.num.rootMultiplicity τ = 0 ∨ f.denom.rootMultiplicity τ = 0 := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  have hda : (Polynomial.X - Polynomial.C τ) ∣ f.num := by
    rw [Polynomial.dvd_iff_isRoot]
    exact (Polynomial.rootMultiplicity_pos (RatFunc.num_ne_zero hf)).1 (Nat.pos_of_ne_zero h1)
  have hdb : (Polynomial.X - Polynomial.C τ) ∣ f.denom := by
    rw [Polynomial.dvd_iff_isRoot]
    exact (Polynomial.rootMultiplicity_pos f.denom_ne_zero).1 (Nat.pos_of_ne_zero h2)
  exact Polynomial.not_isUnit_X_sub_C τ ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hda hdb)

theorem ordAt_div_poly (τ : F) {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordAt τ (ofPoly p / ofPoly q) = (p.rootMultiplicity τ : ℤ) - (q.rootMultiplicity τ : ℤ) := by
  set f : RatFunc F := ofPoly p / ofPoly q with hf
  have hfne : f ≠ 0 := div_ne_zero (ofPoly_ne_zero hp) (ofPoly_ne_zero hq)
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hden : f.denom ≠ 0 := f.denom_ne_zero
  have H : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have H2 := congrArg (Polynomial.rootMultiplicity τ) H
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnum hq),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hden)] at H2
  unfold ordAt
  omega

private theorem ordAt_zero' (τ : F) : ordAt τ (0 : RatFunc F) = 0 := by
  unfold ordAt
  simp [rm_one]

private theorem ordAt_one' (τ : F) : ordAt τ (1 : RatFunc F) = 0 := by
  unfold ordAt
  simp [rm_one]

theorem ordAt_ofPoly (τ : F) {p : F[X]} (hp : p ≠ 0) :
    ordAt τ (ofPoly p) = (p.rootMultiplicity τ : ℤ) := by
  have h : (ofPoly p : RatFunc F) = ofPoly p / ofPoly (1 : F[X]) := by simp
  rw [h, ordAt_div_poly τ hp one_ne_zero, rm_one]
  simp

theorem ordAt_C (τ : F) {c : F} (hc : c ≠ 0) : ordAt τ (RatFunc.C c) = 0 := by
  have h : (RatFunc.C c : RatFunc F) = ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, ordAt_ofPoly τ (Polynomial.C_ne_zero.mpr hc),
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hc])]
  simp

theorem ordAt_X_sub_C (τ : F) : ordAt τ (RatFunc.X - RatFunc.C τ) = 1 := by
  rw [X_sub_C_eq, ordAt_ofPoly τ (Polynomial.X_sub_C_ne_zero τ),
    Polynomial.rootMultiplicity_X_sub_C_self]
  simp

theorem ordAt_X_sub_C_ne {τ σ : F} (h : τ ≠ σ) : ordAt τ (RatFunc.X - RatFunc.C σ) = 0 := by
  rw [X_sub_C_eq, ordAt_ofPoly τ (Polynomial.X_sub_C_ne_zero σ),
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, h])]
  simp

theorem ordAt_mul (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt τ (f * g) = ordAt τ f + ordAt τ g := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  rw [mul_eq_div f g, ordAt_div_poly τ (mul_ne_zero ha hc) (mul_ne_zero hb hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero ha hc),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
  unfold ordAt
  push_cast
  ring

theorem ordAt_inv (τ : F) (f : RatFunc F) : ordAt τ f⁻¹ = -ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [inv_zero, ordAt_zero']
    simp
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [inv_div, ordAt_div_poly τ f.denom_ne_zero ha]
    unfold ordAt
    ring

theorem ordAt_div (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordAt τ (f / g) = ordAt τ f - ordAt τ g := by
  rw [div_eq_mul_inv, ordAt_mul τ hf (inv_ne_zero hg), ordAt_inv]
  ring

theorem ordAt_pow (τ : F) (f : RatFunc F) (n : ℕ) : ordAt τ (f ^ n) = n * ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ordAt_one']
    · rw [zero_pow hn.ne', ordAt_zero']
      ring
  · induction n with
    | zero => simp [ordAt_one']
    | succ m ih =>
      rw [pow_succ, ordAt_mul τ (pow_ne_zero m hf) hf, ih]
      push_cast
      ring

theorem ordAt_zpow (τ : F) (f : RatFunc F) (n : ℤ) : ordAt τ (f ^ n) = n * ordAt τ f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ordAt_pow]
  · rw [zpow_neg, zpow_natCast, ordAt_inv, ordAt_pow]
    ring

theorem ordAt_neg (τ : F) (f : RatFunc F) : ordAt τ (-f) = ordAt τ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [neg_zero]
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    conv_lhs => rw [← RatFunc.num_div_denom f, ← neg_div]
    rw [← map_neg, ordAt_div_poly τ (neg_ne_zero.2 ha) f.denom_ne_zero, rm_neg]
    rfl

theorem ordAt_add_ge (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordAt τ f) (ordAt τ g) ≤ ordAt τ (f + g) := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hrep := add_eq_div f g
  have hnum : f.num * g.denom + f.denom * g.num ≠ 0 := by
    intro h0
    rw [h0, ofPoly_zero, zero_div] at hrep
    exact hfg hrep
  have hmin := rm_add_ge τ (P := f.num * g.denom) (Q := f.denom * g.num) hnum
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hc)] at hmin
  rw [hrep, ordAt_div_poly τ hnum (mul_ne_zero hb hd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
  unfold ordAt
  omega

theorem ordAt_add_eq_of_lt (τ : F) {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ordAt τ f < ordAt τ g) : f + g ≠ 0 ∧ ordAt τ (f + g) = ordAt τ f := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hc : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hrep := add_eq_div f g
  have hlt : (f.num * g.denom).rootMultiplicity τ < (f.denom * g.num).rootMultiplicity τ := by
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb hc)]
    unfold ordAt at h
    omega
  obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (mul_ne_zero ha hd) hlt
  constructor
  · rw [hrep]
    exact div_ne_zero (ofPoly_ne_zero hne) (ofPoly_ne_zero (mul_ne_zero hb hd))
  · rw [hrep, ordAt_div_poly τ hne (mul_ne_zero hb hd), heq,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hb hd)]
    unfold ordAt
    push_cast
    ring

/-- Only finitely many points have nonzero order. -/
theorem finite_ordAt_ne_zero (f : RatFunc F) : {τ : F | ordAt τ f ≠ 0}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · have h : {τ : F | ordAt τ (0 : RatFunc F) ≠ 0} = ∅ := by
      ext τ
      simp [ordAt_zero']
    rw [h]
    exact Set.finite_empty
  · have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hb : f.denom ≠ 0 := f.denom_ne_zero
    refine Set.Finite.subset ((Polynomial.finite_setOfPred_isRoot ha).union
      (Polynomial.finite_setOfPred_isRoot hb)) ?_
    intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
    exact hτ (by
      unfold ordAt
      rw [Polynomial.rootMultiplicity_eq_zero hcon.1, Polynomial.rootMultiplicity_eq_zero hcon.2]
      simp)

/-- `h = 0` or the order at `τ` is at least `n`. -/
def OrdGE (τ : F) (n : ℤ) (h : RatFunc F) : Prop := h = 0 ∨ n ≤ ordAt τ h

theorem OrdGE.mono {τ : F} {n n' : ℤ} {h : RatFunc F} (hh : OrdGE τ n h) (hn : n' ≤ n) :
    OrdGE τ n' h := by
  rcases hh with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (le_trans hn h0)

theorem OrdGE.add {τ : F} {n : ℤ} {f g : RatFunc F} (hf : OrdGE τ n f) (hg : OrdGE τ n g) :
    OrdGE τ n (f + g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hgne
  · simpa using hf
  rcases eq_or_ne (f + g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 := hf.resolve_left hfne
  have h2 := hg.resolve_left hgne
  have h3 := ordAt_add_ge τ hfne hgne h0
  omega

theorem OrdGE.neg {τ : F} {n : ℤ} {f : RatFunc F} (hf : OrdGE τ n f) : OrdGE τ n (-f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_neg]; exact hf.resolve_left hfne)

theorem OrdGE.sub {τ : F} {n : ℤ} {f g : RatFunc F} (hf : OrdGE τ n f) (hg : OrdGE τ n g) :
    OrdGE τ n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem OrdGE.sum {ι : Type*} {τ : F} {n : ℤ} {s : Finset ι} {f : ι → RatFunc F}
    (hf : ∀ i ∈ s, OrdGE τ n (f i)) : OrdGE τ n (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

theorem OrdGE.mul {τ : F} {a b : ℤ} {f g : RatFunc F} (hf : OrdGE τ a f) (hg : OrdGE τ b g) :
    OrdGE τ (a + b) (f * g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne g 0 with rfl | hgne
  · exact Or.inl (by simp)
  refine Or.inr ?_
  rw [ordAt_mul τ hfne hgne]
  exact add_le_add (hf.resolve_left hfne) (hg.resolve_left hgne)

theorem OrdGE.pow {τ : F} {a : ℤ} {f : RatFunc F} (hf : OrdGE τ a f) (n : ℕ) :
    OrdGE τ (n * a) (f ^ n) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (by simp [ordAt_one'])
    · exact Or.inl (zero_pow hn.ne')
  · refine Or.inr ?_
    rw [ordAt_pow]
    exact mul_le_mul_of_nonneg_left (hf.resolve_left hfne) (Int.natCast_nonneg n)

theorem OrdGE.C (τ : F) (c : F) : OrdGE τ 0 (RatFunc.C c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_C τ hc])

theorem OrdGE.ofPoly (τ : F) (p : F[X]) : OrdGE τ 0 (ofPoly p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordAt_ofPoly τ hp]; exact Int.natCast_nonneg _)

/-- Differentiation lowers the order at a finite point by at most one. -/
theorem OrdGE.of_deriv {τ : F} {n : ℤ} {f : RatFunc F} (hf : OrdGE τ n f) :
    OrdGE τ (n - 1) (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  have hdvd : (Polynomial.X - Polynomial.C τ) ^
      (f.num.rootMultiplicity τ + f.denom.rootMultiplicity τ - 1)
      ∣ derivative f.num * f.denom - f.num * derivative f.denom := by
    refine dvd_sub ?_ ?_
    · refine dvd_trans (pow_dvd_pow _ (by omega : f.num.rootMultiplicity τ
        + f.denom.rootMultiplicity τ - 1 ≤ (f.num.rootMultiplicity τ - 1)
          + f.denom.rootMultiplicity τ)) ?_
      rw [pow_add]
      exact mul_dvd_mul
        (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
          (Polynomial.pow_rootMultiplicity_dvd f.num τ))
        (Polynomial.pow_rootMultiplicity_dvd f.denom τ)
    · refine dvd_trans (pow_dvd_pow _ (by omega : f.num.rootMultiplicity τ
        + f.denom.rootMultiplicity τ - 1 ≤ f.num.rootMultiplicity τ
          + (f.denom.rootMultiplicity τ - 1))) ?_
      rw [pow_add]
      exact mul_dvd_mul (Polynomial.pow_rootMultiplicity_dvd f.num τ)
        (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
          (Polynomial.pow_rootMultiplicity_dvd f.denom τ))
  have hle := (Polynomial.le_rootMultiplicity_iff hP).2 hdvd
  rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), rm_pow τ hb 2]
  unfold ordAt at hord
  omega

/-- A function regular at `τ` has a derivative regular at `τ`. -/
theorem OrdGE.deriv_regular {τ : F} {f : RatFunc F} (hf : OrdGE τ 0 f) : OrdGE τ 0 (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hb0 : f.denom.rootMultiplicity τ = 0 := by
    rcases rm_num_or_denom_eq_zero f τ hfne with h | h
    · unfold ordAt at hord; omega
    · exact h
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), rm_pow τ hb 2, hb0]
  simp

open scoped IsDomain in
private theorem derivative_ne_zero_of_isRoot [CharZero F] {τ : F} {p : F[X]} (hp : p ≠ 0)
    (hroot : p.IsRoot τ) : derivative p ≠ 0 := by
  rw [Ne, Polynomial.derivative_eq_zero]
  intro h0
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  rw [hC, Polynomial.IsRoot, Polynomial.eval_C] at hroot
  exact hp (by rw [hC, hroot, map_zero])

/-- In characteristic zero a nonzero order drops by exactly one. -/
theorem ordAt_deriv [CharZero F] (τ : F) {f : RatFunc F} (hf : f ≠ 0) (h : ordAt τ f ≠ 0) :
    deriv f ≠ 0 ∧ ordAt τ (deriv f) = ordAt τ f - 1 := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have h' : f.num.rootMultiplicity τ ≠ f.denom.rootMultiplicity τ := by
    unfold ordAt at h
    omega
  have key : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 ∧
      (derivative f.num * f.denom - f.num * derivative f.denom).rootMultiplicity τ
        = f.num.rootMultiplicity τ + f.denom.rootMultiplicity τ - 1 := by
    rcases rm_num_or_denom_eq_zero f τ hf with hα | hβ
    · have hβpos : 0 < f.denom.rootMultiplicity τ := by omega
      have hbroot : f.denom.IsRoot τ := (Polynomial.rootMultiplicity_pos hb).1 hβpos
      have hbd : derivative f.denom ≠ 0 := derivative_ne_zero_of_isRoot hb hbroot
      have hmul : (f.num * derivative f.denom).rootMultiplicity τ
          = f.denom.rootMultiplicity τ - 1 := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hbd), hα,
          Polynomial.derivative_rootMultiplicity_of_root hbroot]
        omega
      rcases eq_or_ne (derivative f.num) 0 with h0 | h0
      · rw [h0, zero_mul, zero_sub]
        exact ⟨neg_ne_zero.2 (mul_ne_zero ha hbd), by rw [rm_neg, hmul, hα]; omega⟩
      · have hlt : (-(f.num * derivative f.denom)).rootMultiplicity τ
            < (derivative f.num * f.denom).rootMultiplicity τ := by
          rw [rm_neg, Polynomial.rootMultiplicity_mul (mul_ne_zero h0 hb), hmul]
          omega
        obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (neg_ne_zero.2 (mul_ne_zero ha hbd)) hlt
        rw [show -(f.num * derivative f.denom) + derivative f.num * f.denom
            = derivative f.num * f.denom - f.num * derivative f.denom from by ring] at hne heq
        exact ⟨hne, by rw [heq, rm_neg, hmul, hα]; omega⟩
    · have hαpos : 0 < f.num.rootMultiplicity τ := by omega
      have haroot : f.num.IsRoot τ := (Polynomial.rootMultiplicity_pos ha).1 hαpos
      have had : derivative f.num ≠ 0 := derivative_ne_zero_of_isRoot ha haroot
      have hmul : (derivative f.num * f.denom).rootMultiplicity τ
          = f.num.rootMultiplicity τ - 1 := by
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero had hb), hβ,
          Polynomial.derivative_rootMultiplicity_of_root haroot]
        omega
      rcases eq_or_ne (derivative f.denom) 0 with h0 | h0
      · rw [h0, mul_zero, sub_zero]
        exact ⟨mul_ne_zero had hb, by rw [hmul, hβ]; omega⟩
      · have hlt : (derivative f.num * f.denom).rootMultiplicity τ
            < (-(f.num * derivative f.denom)).rootMultiplicity τ := by
          rw [rm_neg, Polynomial.rootMultiplicity_mul (mul_ne_zero ha h0), hmul]
          omega
        obtain ⟨hne, heq⟩ := rm_add_eq_of_lt τ (mul_ne_zero had hb) hlt
        rw [show derivative f.num * f.denom + -(f.num * derivative f.denom)
            = derivative f.num * f.denom - f.num * derivative f.denom from by ring] at hne heq
        exact ⟨hne, by rw [heq, hmul, hβ]; omega⟩
  obtain ⟨hP, hrm⟩ := key
  have hdrep : deriv f
      = ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  refine ⟨?_, ?_⟩
  · rw [hdrep]
    exact div_ne_zero (ofPoly_ne_zero hP) (ofPoly_ne_zero (pow_ne_zero 2 hb))
  · rw [hdrep, ordAt_div_poly τ hP (pow_ne_zero 2 hb), hrm, rm_pow τ hb 2]
    unfold ordAt
    omega

private theorem exists_uniformizer (τ : F) {f : RatFunc F} (hf : f ≠ 0) :
    ∃ g : RatFunc F, g ≠ 0 ∧ ordAt τ g = 0 ∧
      f = (RatFunc.X - RatFunc.C τ) ^ (ordAt τ f) * g := by
  have hu : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' τ
  have hup : ((RatFunc.X - RatFunc.C τ : RatFunc F)) ^ (ordAt τ f) ≠ 0 := zpow_ne_zero _ hu
  refine ⟨f / (RatFunc.X - RatFunc.C τ) ^ (ordAt τ f), div_ne_zero hf hup, ?_, ?_⟩
  · rw [ordAt_div τ hf hup, ordAt_zpow, ordAt_X_sub_C]
    ring
  · rw [mul_comm, div_mul_cancel₀ _ hup]

/-- Principal part of the logarithmic derivative: `f'/f - ord_τ(f)/(X - τ)` is regular at `τ`. -/
theorem OrdGE.logDeriv (τ : F) {f : RatFunc F} (hf : f ≠ 0) :
    OrdGE τ 0 (deriv f / f - RatFunc.C ((ordAt τ f : ℤ) : F) / (RatFunc.X - RatFunc.C τ)) := by
  obtain ⟨g, hg, hg0, hrep⟩ := exists_uniformizer τ hf
  set k : ℤ := ordAt τ f with hk
  have hu : (RatFunc.X - RatFunc.C τ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' τ
  have hup : ((RatFunc.X - RatFunc.C τ : RatFunc F)) ^ k ≠ 0 := zpow_ne_zero _ hu
  have hCcast : (RatFunc.C ((k : ℤ) : F) : RatFunc F) = ((k : ℤ) : RatFunc F) := by
    rw [← map_intCast (RatFunc.C (K := F)) k]
  have hderiv_u : deriv (RatFunc.X - RatFunc.C τ : RatFunc F) = 1 := by
    rw [deriv_sub, deriv_X, deriv_C, sub_zero]
  have hfd : deriv f
      = ((k : ℤ) : RatFunc F)
          * (RatFunc.X - RatFunc.C τ) ^ (k - 1) * g
        + (RatFunc.X - RatFunc.C τ) ^ k * deriv g := by
    conv_lhs => rw [hrep]
    rw [deriv_mul, deriv_zpow _ hu, hderiv_u, mul_one]
  have hval : deriv f / f - RatFunc.C ((k : ℤ) : F) / (RatFunc.X - RatFunc.C τ)
      = deriv g / g := by
    rw [hfd, hCcast, zpow_sub₀ hu, zpow_one]
    conv_lhs => rw [hrep]
    field_simp
    ring
  rw [hval]
  rcases eq_or_ne (deriv g) 0 with h0 | h0
  · exact Or.inl (by rw [h0, zero_div])
  · refine Or.inr ?_
    rw [ordAt_div τ h0 hg, hg0, sub_zero]
    exact (OrdGE.deriv_regular (τ := τ) (f := g) (Or.inr hg0.ge)).resolve_left h0

/-- Value at a regular point: `c` is the value of `f` at `τ` iff `f - c` vanishes at `τ`. -/
theorem ordAt_ofPoly_sub_C_pos {τ c : F} {p : F[X]} (hp : p ≠ Polynomial.C c) :
    0 < ordAt τ (ofPoly p - RatFunc.C c) ↔ p.eval τ = c := by
  have h1 : (ofPoly p - RatFunc.C c : RatFunc F) = ofPoly (p - Polynomial.C c) := by
    rw [ofPoly_sub, ofPoly_C]
  have h2 : p - Polynomial.C c ≠ 0 := sub_ne_zero.mpr hp
  rw [h1, ordAt_ofPoly τ h2]
  constructor
  · intro hlt
    have hpos : 0 < (p - Polynomial.C c).rootMultiplicity τ := by exact_mod_cast hlt
    have hroot := (Polynomial.rootMultiplicity_pos h2).1 hpos
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hroot
    exact hroot
  · intro hev
    have hroot : (p - Polynomial.C c).IsRoot τ := by
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hev, sub_self]
    exact_mod_cast (Polynomial.rootMultiplicity_pos h2).2 hroot

/-! ### Order at infinity -/

/-- Order of vanishing at `∞`; equals `0` for `h = 0`. -/
def ordInf (h : RatFunc F) : ℤ := -h.intDegree

theorem ordInf_ofPoly (p : F[X]) : ordInf (ofPoly p) = -(p.natDegree : ℤ) := by
  rw [ordInf, RatFunc.intDegree_polynomial]

theorem ordInf_div_poly {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordInf (ofPoly p / ofPoly q) = (q.natDegree : ℤ) - (p.natDegree : ℤ) := by
  rw [ordInf, RatFunc.intDegree_div (ofPoly_ne_zero hp) (ofPoly_ne_zero hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  ring

theorem ordInf_mul {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f * g) = ordInf f + ordInf g := by
  rw [ordInf, ordInf, ordInf, RatFunc.intDegree_mul hf hg]
  ring

theorem ordInf_inv (f : RatFunc F) : ordInf f⁻¹ = -ordInf f := by
  rw [ordInf, ordInf, RatFunc.intDegree_inv]

theorem ordInf_div {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f / g) = ordInf f - ordInf g := by
  rw [div_eq_mul_inv, ordInf_mul hf (inv_ne_zero hg), ordInf_inv]
  ring

private theorem ordInf_zero' : ordInf (0 : RatFunc F) = 0 := by
  rw [ordInf, RatFunc.intDegree_zero, neg_zero]

private theorem ordInf_one' : ordInf (1 : RatFunc F) = 0 := by
  rw [ordInf, RatFunc.intDegree_one, neg_zero]

theorem ordInf_pow (f : RatFunc F) (n : ℕ) : ordInf (f ^ n) = n * ordInf f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ordInf_one']
    · rw [zero_pow hn.ne', ordInf_zero']
      ring
  · induction n with
    | zero => simp [ordInf_one']
    | succ m ih =>
      rw [pow_succ, ordInf_mul (pow_ne_zero m hf) hf, ih]
      push_cast
      ring

private theorem ordInf_zpow' {f : RatFunc F} (_hf : f ≠ 0) (n : ℤ) :
    ordInf (f ^ n) = n * ordInf f := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ordInf_pow]
  · rw [zpow_neg, zpow_natCast, ordInf_inv, ordInf_pow]
    ring

theorem ordInf_neg (f : RatFunc F) : ordInf (-f) = ordInf f := by
  rw [ordInf, ordInf, RatFunc.intDegree_neg]

theorem ordInf_add_ge {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (ordInf f) (ordInf g) ≤ ordInf (f + g) := by
  have h := RatFunc.intDegree_add_le hg hfg
  unfold ordInf
  omega

theorem ordInf_add_eq_of_lt {f g : RatFunc F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ordInf f < ordInf g) : f + g ≠ 0 ∧ ordInf (f + g) = ordInf f := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have hgf : g = -f := by linear_combination h0
    rw [hgf, ordInf_neg] at h
    exact lt_irrefl _ h
  refine ⟨hfg, ?_⟩
  have h1 := RatFunc.intDegree_add_le hg hfg
  have h2 : (f + g) + (-g) = f := by ring
  have h3 := RatFunc.intDegree_add_le (neg_ne_zero.2 hg) (by rw [h2]; exact hf)
  rw [h2, RatFunc.intDegree_neg] at h3
  unfold ordInf at h ⊢
  omega

/-- `h = 0` or the order at `∞` is at least `n`. -/
def InfGE (n : ℤ) (h : RatFunc F) : Prop := h = 0 ∨ n ≤ ordInf h

theorem InfGE.mono {n n' : ℤ} {h : RatFunc F} (hh : InfGE n h) (hn : n' ≤ n) : InfGE n' h := by
  rcases hh with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (le_trans hn h0)

theorem InfGE.add {n : ℤ} {f g : RatFunc F} (hf : InfGE n f) (hg : InfGE n g) :
    InfGE n (f + g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hgne
  · simpa using hf
  rcases eq_or_ne (f + g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have h1 := hf.resolve_left hfne
  have h2 := hg.resolve_left hgne
  have h3 := ordInf_add_ge hfne hgne h0
  omega

theorem InfGE.neg {n : ℤ} {f : RatFunc F} (hf : InfGE n f) : InfGE n (-f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [ordInf_neg]; exact hf.resolve_left hfne)

theorem InfGE.sub {n : ℤ} {f g : RatFunc F} (hf : InfGE n f) (hg : InfGE n g) :
    InfGE n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem InfGE.sum {ι : Type*} {n : ℤ} {s : Finset ι} {f : ι → RatFunc F}
    (hf : ∀ i ∈ s, InfGE n (f i)) : InfGE n (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

theorem InfGE.mul {a b : ℤ} {f g : RatFunc F} (hf : InfGE a f) (hg : InfGE b g) :
    InfGE (a + b) (f * g) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne g 0 with rfl | hgne
  · exact Or.inl (by simp)
  refine Or.inr ?_
  rw [ordInf_mul hfne hgne]
  exact add_le_add (hf.resolve_left hfne) (hg.resolve_left hgne)

theorem InfGE.pow {a : ℤ} {f : RatFunc F} (hf : InfGE a f) (n : ℕ) : InfGE (n * a) (f ^ n) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inr (by simp [ordInf_one'])
    · exact Or.inl (zero_pow hn.ne')
  · refine Or.inr ?_
    rw [ordInf_pow]
    exact mul_le_mul_of_nonneg_left (hf.resolve_left hfne) (Int.natCast_nonneg n)

/-- Differentiation raises the order at infinity by at least one. -/
theorem InfGE.of_deriv {n : ℤ} {f : RatFunc F} (hf : InfGE n f) : InfGE (n + 1) (deriv f) := by
  rcases eq_or_ne f 0 with rfl | hfne
  · exact Or.inl (by simp)
  rcases eq_or_ne (deriv f) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hord := hf.resolve_left hfne
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hfne
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro hc
    exact h0 (by rw [deriv, hc, ofPoly_zero, zero_div])
  have hdrep : deriv f
      = JSP773.RF.ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / JSP773.RF.ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  have hw : Polynomial.wronskian f.denom f.num
      = derivative f.num * f.denom - f.num * derivative f.denom := by
    unfold Polynomial.wronskian
    ring
  have hlt : (derivative f.num * f.denom - f.num * derivative f.denom).natDegree
      < f.denom.natDegree + f.num.natDegree := by
    have hh := Polynomial.natDegree_wronskian_lt_add (a := f.denom) (b := f.num) (by rw [hw]; exact hP)
    rwa [hw] at hh
  rw [hdrep, ordInf_div_poly hP (pow_ne_zero 2 hb), Polynomial.natDegree_pow]
  unfold ordInf RatFunc.intDegree at hord
  omega

open scoped IsDomain in
private theorem coeff_derivative_mul_eq [CharZero F] (a b : F[X]) :
    (derivative a * b).coeff (a.natDegree + b.natDegree - 1)
      = a.leadingCoeff * (a.natDegree : F) * b.leadingCoeff := by
  rcases Nat.eq_zero_or_pos a.natDegree with hA | hA
  · rw [Polynomial.derivative_eq_zero.2 hA, zero_mul, Polynomial.coeff_zero, hA]
    simp
  · have h1 : (derivative a).natDegree = a.natDegree - 1 := Polynomial.natDegree_derivative a
    have h2 : a.natDegree - 1 + b.natDegree = a.natDegree + b.natDegree - 1 := by omega
    rw [← h2, ← h1, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff_derivative]

open scoped IsDomain in
private theorem coeff_mul_derivative_eq [CharZero F] (a b : F[X]) :
    (a * derivative b).coeff (a.natDegree + b.natDegree - 1)
      = a.leadingCoeff * (b.natDegree : F) * b.leadingCoeff := by
  rcases Nat.eq_zero_or_pos b.natDegree with hB | hB
  · rw [Polynomial.derivative_eq_zero.2 hB, mul_zero, Polynomial.coeff_zero, hB]
    simp
  · have h1 : (derivative b).natDegree = b.natDegree - 1 := Polynomial.natDegree_derivative b
    have h2 : a.natDegree + (b.natDegree - 1) = a.natDegree + b.natDegree - 1 := by omega
    rw [← h2, ← h1, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff_derivative]
    ring

/-- In characteristic zero a nonzero order at infinity rises by exactly one. -/
theorem ordInf_deriv [CharZero F] {f : RatFunc F} (hf : f ≠ 0) (h : ordInf f ≠ 0) :
    deriv f ≠ 0 ∧ ordInf (deriv f) = ordInf f + 1 := by
  have ha : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hb : f.denom ≠ 0 := f.denom_ne_zero
  have hAB : f.num.natDegree ≠ f.denom.natDegree := by
    intro heq
    apply h
    unfold ordInf RatFunc.intDegree
    rw [heq]
    ring
  have hcoeff : (derivative f.num * f.denom - f.num * derivative f.denom).coeff
        (f.num.natDegree + f.denom.natDegree - 1)
      = ((f.num.natDegree : F) - (f.denom.natDegree : F))
        * (f.num.leadingCoeff * f.denom.leadingCoeff) := by
    rw [Polynomial.coeff_sub, coeff_derivative_mul_eq, coeff_mul_derivative_eq]
    ring
  have hne : ((f.num.natDegree : F) - (f.denom.natDegree : F))
      * (f.num.leadingCoeff * f.denom.leadingCoeff) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (mul_ne_zero
      (Polynomial.leadingCoeff_ne_zero.mpr ha) (Polynomial.leadingCoeff_ne_zero.mpr hb))
    exact fun hc => hAB (Nat.cast_injective hc)
  have hP : derivative f.num * f.denom - f.num * derivative f.denom ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hne hcoeff.symm
  have hle : f.num.natDegree + f.denom.natDegree - 1
      ≤ (derivative f.num * f.denom - f.num * derivative f.denom).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hne)
  have hw : Polynomial.wronskian f.denom f.num
      = derivative f.num * f.denom - f.num * derivative f.denom := by
    unfold Polynomial.wronskian
    ring
  have hlt : (derivative f.num * f.denom - f.num * derivative f.denom).natDegree
      < f.denom.natDegree + f.num.natDegree := by
    have hh := Polynomial.natDegree_wronskian_lt_add (a := f.denom) (b := f.num)
      (by rw [hw]; exact hP)
    rwa [hw] at hh
  have hdrep : deriv f
      = ofPoly (derivative f.num * f.denom - f.num * derivative f.denom)
        / ofPoly (f.denom ^ 2) := by
    rw [deriv, ofPoly_pow]
  refine ⟨?_, ?_⟩
  · rw [hdrep]
    exact div_ne_zero (ofPoly_ne_zero hP) (ofPoly_ne_zero (pow_ne_zero 2 hb))
  · rw [hdrep, ordInf_div_poly hP (pow_ne_zero 2 hb), Polynomial.natDegree_pow]
    unfold ordInf RatFunc.intDegree
    omega

/-! ### Global statements -/

/-- A rational function regular at every finite point is a polynomial. -/
theorem exists_ofPoly_of_regular [IsAlgClosed F] {h : RatFunc F} (hreg : ∀ τ, OrdGE τ 0 h) :
    ∃ p : F[X], h = ofPoly p := by
  rcases eq_or_ne h 0 with rfl | hne
  · exact ⟨0, by simp⟩
  have hb : h.denom.natDegree = 0 := by
    by_contra hdeg
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root h.denom
      (fun hd => hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd)))
    have hpos : 0 < h.denom.rootMultiplicity τ :=
      (Polynomial.rootMultiplicity_pos h.denom_ne_zero).2 hτ
    have hord := (hreg τ).resolve_left hne
    rcases rm_num_or_denom_eq_zero h τ hne with h1 | h1
    · unfold ordAt at hord; omega
    · omega
  have hden1 : h.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom h) hb
  refine ⟨h.num, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [hden1, map_one, div_one]

private theorem ordInf_X_sub_C' (δ : F) : ordInf (RatFunc.X - RatFunc.C δ : RatFunc F) = -1 := by
  rw [X_sub_C_eq, ordInf_ofPoly, Polynomial.natDegree_X_sub_C]
  simp

private theorem eq_zero_of_orders_aux [IsAlgClosed F] (h : RatFunc F) (δ : F) (a : ℤ)
    (hfin : ∀ τ, τ ≠ δ → OrdGE τ 0 h) (hδ : OrdGE δ (-a) h) (hinf : InfGE (a + 1) h) :
    h = 0 := by
  by_contra hne
  have hu : (RatFunc.X - RatFunc.C δ : RatFunc F) ≠ 0 := X_sub_C_ne_zero' δ
  have hup : ((RatFunc.X - RatFunc.C δ : RatFunc F)) ^ a ≠ 0 := zpow_ne_zero _ hu
  have hg : h * (RatFunc.X - RatFunc.C δ) ^ a ≠ 0 := mul_ne_zero hne hup
  have hreg : ∀ τ, OrdGE τ 0 (h * (RatFunc.X - RatFunc.C δ) ^ a) := by
    intro τ
    refine Or.inr ?_
    rw [ordAt_mul τ hne hup, ordAt_zpow]
    rcases eq_or_ne τ δ with rfl | hτ
    · rw [ordAt_X_sub_C]
      have := hδ.resolve_left hne
      omega
    · rw [ordAt_X_sub_C_ne hτ]
      have := (hfin τ hτ).resolve_left hne
      omega
  obtain ⟨p, hp⟩ := exists_ofPoly_of_regular hreg
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, ofPoly_zero] at hp
    exact hg hp
  have hginf : ordInf (h * (RatFunc.X - RatFunc.C δ) ^ a) = ordInf h - a := by
    rw [ordInf_mul hne hup, ordInf_zpow' hu, ordInf_X_sub_C']
    ring
  have h1 := hinf.resolve_left hne
  rw [hp, ordInf_ofPoly] at hginf
  omega

/-- Regular away from `δ`, pole of order at most `e` at `δ`, vanishing to order `> e` at `∞`:
the function is zero. -/
theorem eq_zero_of_orders [IsAlgClosed F] (h : RatFunc F) (δ : F) (e : ℕ)
    (hfin : ∀ τ, τ ≠ δ → OrdGE τ 0 h) (hδ : OrdGE δ (-(e : ℤ)) h)
    (hinf : InfGE ((e : ℤ) + 1) h) : h = 0 := by
  exact eq_zero_of_orders_aux h δ (e : ℤ) hfin hδ hinf

/-- Two-pole version: regular away from `0`, with `ord_0 h ≥ -a` and `ord_∞ h ≥ a + 1`. -/
theorem eq_zero_of_orders_two [IsAlgClosed F] (h : RatFunc F) (a : ℤ)
    (hfin : ∀ τ, τ ≠ 0 → OrdGE τ 0 h) (h0 : OrdGE 0 (-a) h) (hinf : InfGE (a + 1) h) :
    h = 0 := by
  exact eq_zero_of_orders_aux h 0 a hfin h0 hinf

end JSP773.RF
