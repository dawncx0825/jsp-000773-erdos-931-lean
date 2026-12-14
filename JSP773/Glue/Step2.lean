import JSP773.Glue.Basic

/-! # Step 2 (Lüroth): reduce to `K(f, g) = K(t)` -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

noncomputable section

/-- `u` is regular at the point `P` of `P¹` (`none = ∞`) with value `c`. -/
private def At : Option K → RatFunc K → K → Prop
  | some τ, u, c => ¬ IsPole u τ ∧ val u τ = c
  | none, u, c => RegInf u ∧ valInf u = c

private lemma rep_key {u : RatFunc K} {a b : K[X]} (hb : b ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) :
    a * u.denom = u.num * b := by
  have hd : algebraMap K[X] (RatFunc K) u.denom ≠ 0 := by
    simpa using u.denom_ne_zero
  have hb' : algebraMap K[X] (RatFunc K) b ≠ 0 := by simpa using hb
  have h1 := (RatFunc.num_div_denom u).trans hu
  rw [div_eq_div_iff hd hb'] at h1
  have h2 : algebraMap K[X] (RatFunc K) (a * u.denom) = algebraMap K[X] (RatFunc K) (u.num * b) := by
    rw [map_mul, map_mul, h1]
  exact RatFunc.algebraMap_injective K h2

private lemma coprime_eval {u : RatFunc K} {τ : K} (h1 : u.num.eval τ = 0)
    (h2 : u.denom.eval τ = 0) : False := by
  obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom u
  have := congrArg (Polynomial.eval τ) hst
  simp [h1, h2] at this

private lemma at_some_of_rep {u : RatFunc K} {a b : K[X]} {τ : K} (hb : b.eval τ ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) :
    At (some τ) u (a.eval τ / b.eval τ) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have key := congrArg (Polynomial.eval τ) (rep_key hb0 hu)
  simp only [eval_mul] at key
  have hd : u.denom.eval τ ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at key
    exact coprime_eval ((mul_eq_zero.mp key.symm).resolve_right hb) hd
  refine ⟨hd, ?_⟩
  unfold val
  rw [div_eq_div_iff hd hb]
  linear_combination -key

private lemma at_none_of_rep {u : RatFunc K} {a b : K[X]} (hb : b ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b)
    (hdeg : a.natDegree ≤ b.natDegree) :
    At none u (a.coeff b.natDegree / b.leadingCoeff) := by
  have key := rep_key hb hu
  have hd0 : u.denom ≠ 0 := u.denom_ne_zero
  have hreg : u.num.natDegree ≤ u.denom.natDegree := by
    by_cases ha : a = 0
    · have : u.num = 0 := by
        rw [ha, zero_mul] at key
        exact (mul_eq_zero.mp key.symm).resolve_right hb
      simp [this]
    · have hn : u.num ≠ 0 := by
        rintro hn
        rw [hn, zero_mul] at key
        exact (mul_ne_zero ha hd0) key
      have := congrArg Polynomial.natDegree key
      rw [natDegree_mul ha hd0, natDegree_mul hn hb] at this
      omega
  refine ⟨hreg, ?_⟩
  have h1 := coeff_mul_add_eq_of_natDegree_le hdeg (le_refl u.denom.natDegree)
  have h2 := coeff_mul_add_eq_of_natDegree_le hreg (le_refl b.natDegree)
  rw [key, add_comm, h2] at h1
  unfold valInf
  have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
  have hl2 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  rw [div_eq_div_iff hl1 hl2]
  simp only [Polynomial.leadingCoeff]
  simp only [Polynomial.coeff_natDegree] at h1
  simp only [Polynomial.leadingCoeff] at h1 ⊢
  linear_combination h1

private lemma at_unique {P : Option K} {u : RatFunc K} {c d : K} (h1 : At P u c) (h2 : At P u d) :
    c = d := by
  cases P with
  | none => exact h1.2.symm.trans h2.2
  | some τ => exact h1.2.symm.trans h2.2

private lemma self_rep (u : RatFunc K) :
    u = algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom :=
  (RatFunc.num_div_denom u).symm

private lemma algMap_ne_zero {b : K[X]} (hb : b ≠ 0) : algebraMap K[X] (RatFunc K) b ≠ 0 := by
  simpa using hb

private lemma at_C (P : Option K) (c : K) : At P (RatFunc.C c) c := by
  have hu : RatFunc.C c = algebraMap K[X] (RatFunc K) (Polynomial.C c) /
      algebraMap K[X] (RatFunc K) 1 := by simp
  cases P with
  | some τ =>
    have := at_some_of_rep (τ := τ) (b := 1) (by simp) hu
    simpa using this
  | none =>
    have := at_none_of_rep (b := 1) one_ne_zero hu (by simp)
    simpa using this

private lemma at_one (P : Option K) : At P 1 1 := by
  simpa using at_C P 1

private lemma at_zero (P : Option K) : At P 0 0 := by
  simpa using at_C P 0

private lemma at_add {P : Option K} {u v : RatFunc K} {c d : K} (hu : At P u c) (hv : At P v d) :
    At P (u + v) (c + d) := by
  have hud := algMap_ne_zero u.denom_ne_zero
  have hvd := algMap_ne_zero v.denom_ne_zero
  have hrep : u + v = algebraMap K[X] (RatFunc K) (u.num * v.denom + u.denom * v.num) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [self_rep u, self_rep v]
    rw [div_add_div _ _ hud hvd]
    simp only [map_mul, map_add]
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold IsPole at hu1 hv1
    have := at_some_of_rep (τ := τ) (b := u.denom * v.denom)
      (by simp [hu1, hv1]) hrep
    convert this using 1
    unfold val
    simp only [eval_mul, eval_add]
    field_simp
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold RegInf at hu1 hv1
    have hb : u.denom * v.denom ≠ 0 := mul_ne_zero u.denom_ne_zero v.denom_ne_zero
    have hnd : (u.denom * v.denom).natDegree = u.denom.natDegree + v.denom.natDegree :=
      natDegree_mul u.denom_ne_zero v.denom_ne_zero
    have := at_none_of_rep hb hrep (by
      rw [hnd]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega))
    convert this using 1
    rw [hnd, coeff_add, coeff_mul_add_eq_of_natDegree_le hu1 le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl hv1, leadingCoeff_mul]
    unfold valInf
    have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
    have hl2 : v.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr v.denom_ne_zero
    simp only [Polynomial.coeff_natDegree]
    field_simp

private lemma at_mul {P : Option K} {u v : RatFunc K} {c d : K} (hu : At P u c) (hv : At P v d) :
    At P (u * v) (c * d) := by
  have hrep : u * v = algebraMap K[X] (RatFunc K) (u.num * v.num) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [self_rep u, self_rep v]
    rw [div_mul_div_comm]
    simp only [map_mul]
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold IsPole at hu1 hv1
    have := at_some_of_rep (τ := τ) (b := u.denom * v.denom)
      (by simp [hu1, hv1]) hrep
    convert this using 1
    unfold val
    simp only [eval_mul]
    field_simp
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold RegInf at hu1 hv1
    have hb : u.denom * v.denom ≠ 0 := mul_ne_zero u.denom_ne_zero v.denom_ne_zero
    have hnd : (u.denom * v.denom).natDegree = u.denom.natDegree + v.denom.natDegree :=
      natDegree_mul u.denom_ne_zero v.denom_ne_zero
    have := at_none_of_rep hb hrep (by
      rw [hnd]
      exact natDegree_mul_le.trans (by omega))
    convert this using 1
    rw [hnd, coeff_mul_add_eq_of_natDegree_le hu1 hv1, leadingCoeff_mul]
    unfold valInf
    have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
    have hl2 : v.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr v.denom_ne_zero
    field_simp

private lemma inv_rep (u : RatFunc K) :
    u⁻¹ = algebraMap K[X] (RatFunc K) u.denom / algebraMap K[X] (RatFunc K) u.num := by
  conv_lhs => rw [self_rep u]
  rw [inv_div]

private lemma at_inv {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (hc : c ≠ 0) :
    At P u⁻¹ c⁻¹ := by
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    unfold val at hc
    have hn : u.num.eval τ ≠ 0 := fun h => hc (by rw [h, zero_div])
    have := at_some_of_rep hn (inv_rep u)
    convert this using 1
    unfold val
    rw [inv_div]
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    unfold RegInf at hu1
    unfold valInf at hc
    have hn : u.num.coeff u.denom.natDegree ≠ 0 := fun h => hc (by rw [h, zero_div])
    have hdeg : u.num.natDegree = u.denom.natDegree :=
      le_antisymm hu1 (le_natDegree_of_ne_zero hn)
    have hn0 : u.num ≠ 0 := by rintro h; simp [h] at hn
    have := at_none_of_rep hn0 (inv_rep u) hdeg.ge
    convert this using 1
    unfold valInf
    rw [inv_div, hdeg, Polynomial.coeff_natDegree, ← hdeg, Polynomial.coeff_natDegree]

private lemma at_pow {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (n : ℕ) :
    At P (u ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using at_one P
  | succ n ih => rw [pow_succ, pow_succ]; exact at_mul ih hu

/-- `u` has a pole at `P`. -/
private def Pole (P : Option K) (u : RatFunc K) : Prop := u ≠ 0 ∧ At P u⁻¹ 0

private lemma not_at_of_pole {P : Option K} {u : RatFunc K} {c : K} (h1 : At P u c)
    (h2 : Pole P u) : False := by
  have h3 := at_mul h1 h2.2
  rw [mul_inv_cancel₀ h2.1, mul_zero] at h3
  exact zero_ne_one (at_unique h3 (at_one P))

private lemma pole_of_isPole {u : RatFunc K} {τ : K} (h : IsPole u τ) : Pole (some τ) u := by
  have hn : u.num.eval τ ≠ 0 := fun hn => coprime_eval hn h
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at hn
  refine ⟨fun h0 => hn0 (by simp [h0]), ?_⟩
  have := at_some_of_rep hn (inv_rep u)
  unfold IsPole at h
  rwa [h, zero_div] at this

private lemma pole_of_not_regInf {u : RatFunc K} (h : ¬ RegInf u) : Pole none u := by
  unfold RegInf at h
  push Not at h
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at h
  refine ⟨fun h0 => hn0 (by simp [h0]), ?_⟩
  have := at_none_of_rep hn0 (inv_rep u) h.le
  rwa [coeff_eq_zero_of_natDegree_lt h, zero_div] at this

private lemma at_or_pole (P : Option K) (u : RatFunc K) : (∃ c, At P u c) ∨ Pole P u := by
  cases P with
  | some τ =>
    by_cases h : IsPole u τ
    · exact Or.inr (pole_of_isPole h)
    · exact Or.inl ⟨_, h, rfl⟩
  | none =>
    by_cases h : RegInf u
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr (pole_of_not_regInf h)

private lemma at_aeval {P : Option K} {h : RatFunc K} {w : K} (hh : At P h w) (p : K[X]) :
    At P (aeval h p) (p.eval w) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa using at_C P a
  | add p q hp hq =>
    rw [map_add, eval_add]; exact at_add hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]
    exact at_mul ih hh

/-- Composition `u ∘ h`. -/
private def comp (h u : RatFunc K) : RatFunc K := aeval h u.num / aeval h u.denom

private lemma at_ne_zero {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (hc : c ≠ 0) :
    u ≠ 0 := by
  rintro rfl
  exact hc (at_unique hu (at_zero P))

private lemma comp_at_fin {P : Option K} {h u : RatFunc K} {w c : K} (hh : At P h w)
    (hu : At (some w) u c) : At P (comp h u) c := by
  obtain ⟨hu1, rfl⟩ := hu
  have := at_mul (at_aeval hh u.num) (at_inv (at_aeval hh u.denom) hu1)
  rwa [← div_eq_mul_inv, ← div_eq_mul_inv] at this

private lemma comp_pole_fin {P : Option K} {h u : RatFunc K} {w : K} (hh : At P h w)
    (hu : IsPole u w) (h0 : comp h u ≠ 0) : Pole P (comp h u) := by
  refine ⟨h0, ?_⟩
  have hn : u.num.eval w ≠ 0 := fun hn => coprime_eval hn hu
  have := at_mul (at_aeval hh u.denom) (at_inv (at_aeval hh u.num) hn)
  unfold IsPole at hu
  rw [hu, zero_mul, ← div_eq_mul_inv] at this
  unfold comp
  rwa [inv_div]

private lemma aeval_reverse {h : RatFunc K} (hh : h ≠ 0) (a : K[X]) :
    aeval h a = aeval h⁻¹ a.reverse * h ^ a.natDegree := by
  let _ := invertibleOfNonzero hh
  have := eval₂_reverse_mul_pow (algebraMap K (RatFunc K)) h a
  simp only [invOf_eq_inv] at this
  rw [aeval_def, aeval_def, this]

private lemma at_aeval_reverse {P : Option K} {h : RatFunc K} (hh : Pole P h) (a : K[X]) :
    At P (aeval h⁻¹ a.reverse) a.leadingCoeff := by
  have := at_aeval hh.2 a.reverse
  rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at this

private lemma alg1 (A B h : RatFunc K) (hh : h ≠ 0) (hB : B ≠ 0) (m j : ℕ) :
    A * h ^ m / (B * h ^ (m + j)) = A * B⁻¹ * h⁻¹ ^ j := by
  rw [inv_pow, pow_add]
  field_simp

private lemma alg2 (A B h : RatFunc K) (hh : h ≠ 0) (hA : A ≠ 0) (n j : ℕ) :
    (A * h ^ (n + j) / (B * h ^ n))⁻¹ = B * A⁻¹ * h⁻¹ ^ j := by
  rw [inv_pow, pow_add, inv_div]
  field_simp

private lemma comp_at_inf {P : Option K} {h u : RatFunc K} {c : K} (hh : Pole P h)
    (hu : At none u c) : At P (comp h u) c := by
  obtain ⟨hu1, rfl⟩ := hu
  unfold RegInf at hu1
  have hA := at_aeval_reverse hh u.num
  have hB := at_aeval_reverse hh u.denom
  have hl : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
  have hB0 := at_ne_zero hB hl
  have key : comp h u = aeval h⁻¹ u.num.reverse * (aeval h⁻¹ u.denom.reverse)⁻¹ *
      h⁻¹ ^ (u.denom.natDegree - u.num.natDegree) := by
    unfold comp
    rw [aeval_reverse hh.1 u.num, aeval_reverse hh.1 u.denom]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hu1
    rw [hj, Nat.add_sub_cancel_left]
    exact alg1 _ _ _ hh.1 hB0 _ _
  rw [key]
  have := at_mul (at_mul hA (at_inv hB hl)) (at_pow hh.2 (u.denom.natDegree - u.num.natDegree))
  convert this using 1
  unfold valInf
  rcases hu1.eq_or_lt with h1 | h1
  · rw [← h1]; simp [div_eq_mul_inv]
  · rw [coeff_eq_zero_of_natDegree_lt h1, zero_pow (by omega)]; simp

private lemma comp_pole_inf {P : Option K} {h u : RatFunc K} (hh : Pole P h)
    (hu : ¬ RegInf u) (h0 : comp h u ≠ 0) : Pole P (comp h u) := by
  refine ⟨h0, ?_⟩
  unfold RegInf at hu
  push Not at hu
  have hA := at_aeval_reverse hh u.num
  have hB := at_aeval_reverse hh u.denom
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at hu
  have hl : u.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn0
  have hA0 := at_ne_zero hA hl
  have key : (comp h u)⁻¹ = aeval h⁻¹ u.denom.reverse * (aeval h⁻¹ u.num.reverse)⁻¹ *
      h⁻¹ ^ (u.num.natDegree - u.denom.natDegree) := by
    unfold comp
    rw [aeval_reverse hh.1 u.num, aeval_reverse hh.1 u.denom]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hu.le
    rw [hj, Nat.add_sub_cancel_left]
    exact alg2 _ _ _ hh.1 hA0 _ _
  rw [key]
  have := at_mul (at_mul hB (at_inv hA hl)) (at_pow hh.2 (u.num.natDegree - u.denom.natDegree))
  rwa [zero_pow (by omega), mul_zero] at this

/-- `h` takes the value `Q ∈ P¹` at `P ∈ P¹`. -/
private def AtO (P : Option K) (h : RatFunc K) : Option K → Prop
  | some w => At P h w
  | none => Pole P h

private lemma atO_unique {P Q Q' : Option K} {h : RatFunc K} (h1 : AtO P h Q) (h2 : AtO P h Q') :
    Q = Q' := by
  cases Q with
  | some w =>
    cases Q' with
    | some w' => exact congrArg some (at_unique h1 h2)
    | none => exact (not_at_of_pole h1 h2).elim
  | none =>
    cases Q' with
    | some w' => exact (not_at_of_pole h2 h1).elim
    | none => rfl

private lemma exists_atO (P : Option K) (h : RatFunc K) : ∃ Q, AtO P h Q := by
  rcases at_or_pole P h with ⟨c, hc⟩ | hp
  · exact ⟨some c, hc⟩
  · exact ⟨none, hp⟩

private lemma comp_iff {P Q : Option K} {h u : RatFunc K} (hh : AtO P h Q)
    (h0 : u ≠ 0 → comp h u ≠ 0) (c : K) : At Q u c ↔ At P (comp h u) c := by
  have fwd : ∀ c, At Q u c → At P (comp h u) c := by
    intro c hc
    cases Q with
    | some w => exact comp_at_fin hh hc
    | none => exact comp_at_inf hh hc
  refine ⟨fwd c, fun hc => ?_⟩
  rcases at_or_pole Q u with ⟨c', hc'⟩ | hp
  · rwa [at_unique hc (fwd c' hc')]
  · exfalso
    refine not_at_of_pole hc ?_
    cases Q with
    | some w =>
      refine comp_pole_fin hh ?_ (h0 hp.1)
      by_contra hnp
      exact not_at_of_pole (show At (some w) u (val u w) from ⟨hnp, rfl⟩) hp
    | none =>
      refine comp_pole_inf hh ?_ (h0 hp.1)
      intro hr
      exact not_at_of_pole (show At none u (valInf u) from ⟨hr, rfl⟩) hp

private lemma eq_C_of_num_denom {h : RatFunc K} {c : K} (h1 : h.num = Polynomial.C c)
    (h2 : h.denom = 1) : h = RatFunc.C c := by
  rw [self_rep h, h1, h2]; simp

private lemma exists_pre {h : RatFunc K} (hnc : ∀ c, h ≠ RatFunc.C c) (Q : Option K) :
    ∃ P, AtO P h Q := by
  cases Q with
  | some w =>
    by_cases hr : (h.num - Polynomial.C w * h.denom).degree = 0
    · obtain ⟨c, hc⟩ : ∃ c, h.num - Polynomial.C w * h.denom = Polynomial.C c :=
        ⟨_, eq_C_of_degree_eq_zero hr⟩
      have hnum : h.num = Polynomial.C w * h.denom + Polynomial.C c := by
        rw [← hc]; ring
      have hnd : h.denom.natDegree ≠ 0 := by
        intro hnd
        have hd1 : h.denom = 1 := (h.monic_denom.natDegree_eq_zero).mp hnd
        refine hnc (w + c) (eq_C_of_num_denom ?_ hd1)
        rw [hnum, hd1]; simp
      refine ⟨none, ?_, ?_⟩
      · unfold RegInf
        rw [hnum]
        refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
        simp
      · unfold valInf
        have hl : h.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h.denom_ne_zero
        rw [hnum, coeff_add, coeff_C_mul, coeff_C_of_ne_zero hnd, add_zero, coeff_natDegree]
        field_simp
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hr
      rw [IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero] at hτ
      have hd : h.denom.eval τ ≠ 0 := by
        intro hd
        rw [hd, mul_zero] at hτ
        exact coprime_eval hτ hd
      refine ⟨some τ, hd, ?_⟩
      unfold val
      rw [hτ]; field_simp
  | none =>
    by_cases hr : h.denom.degree = 0
    · have hd1 : h.denom = 1 :=
        (h.monic_denom.natDegree_eq_zero).mp (natDegree_eq_of_degree_eq_some hr)
      refine ⟨none, pole_of_not_regInf ?_⟩
      intro hreg
      unfold RegInf at hreg
      rw [hd1, natDegree_one, Nat.le_zero] at hreg
      exact hnc _ (eq_C_of_num_denom (eq_C_of_natDegree_eq_zero hreg) hd1)
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hr
      exact ⟨some τ, pole_of_isPole hτ⟩

/-- Bad points on `P¹`. -/
private def BadP (k ℓ : ℕ) (f g : RatFunc K) (P : Option K) : Prop :=
  (¬ ∃ c, At P f c) ∨ (¬ ∃ c, At P g c) ∨
    ¬ ((∃ i ∈ Finset.Icc 1 k, At P f (-(i : K))) ↔ (∃ i ∈ Finset.Icc 1 ℓ, At P g (-(i : K))))

private lemma badP_some (k ℓ : ℕ) (f g : RatFunc K) (τ : K) :
    BadP k ℓ f g (some τ) ↔ τ ∈ Bad k ℓ f g := by
  simp only [BadP, At, Bad, Marked, Set.mem_ofPred_eq, exists_and_left, exists_eq', and_true,
    not_not]
  by_cases h1 : IsPole f τ <;> by_cases h2 : IsPole g τ <;> simp [h1, h2]

private lemma badP_none (k ℓ : ℕ) (f g : RatFunc K) :
    BadP k ℓ f g none ↔ ¬ GoodInf k ℓ f g := by
  simp only [BadP, At, GoodInf, MarkedInf, exists_and_left, exists_eq', and_true]
  by_cases h1 : RegInf f <;> by_cases h2 : RegInf g <;> simp [h1, h2]

private lemma algHom_eq_comp (ψ : RatFunc K →ₐ[K] RatFunc K) (u : RatFunc K) :
    ψ u = comp (ψ RatFunc.X) u := by
  have h1 : ∀ p : K[X], ψ (algebraMap K[X] (RatFunc K) p) = aeval (ψ RatFunc.X) p := by
    intro p
    rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_algHom_apply]
  conv_lhs => rw [self_rep u]
  rw [map_div₀, h1, h1, comp]

theorem exists_curve_gen {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : Normal k ℓ) :
    ∃ C : Curve k ℓ, Gen C.f C.g := by
  obtain ⟨f, g, bad_fin, bad_card, inf, vals⟩ := N
  have hfE : f ∈ IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hgE : g ∈ IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hE : IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) ≠ ⊥ := by
    intro hE
    rw [hE] at hfE hgE
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hfE
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hgE
    refine vals (Set.Subsingleton.finite ?_)
    rintro q ⟨-, -, τ, -, h1, h2, h3, h4⟩ q' ⟨-, -, τ', -, h1', h2', h3', h4'⟩
    have e1 := at_unique (show At (some τ) _ _ from ⟨h1, h3⟩) (at_C (some τ) a)
    have e2 := at_unique (show At (some τ) _ _ from ⟨h2, h4⟩) (at_C (some τ) b)
    have e1' := at_unique (show At (some τ') _ _ from ⟨h1', h3'⟩) (at_C (some τ') a)
    have e2' := at_unique (show At (some τ') _ _ from ⟨h2', h4'⟩) (at_C (some τ') b)
    exact Prod.ext (Nat.cast_injective (R := K) (e1.trans e1'.symm))
      (Nat.cast_injective (R := K) (e2.trans e2'.symm))
  set E := IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) with hEdef
  let e := RatFunc.Luroth.algEquiv hE
  let ψ : RatFunc K →ₐ[K] RatFunc K := E.val.comp (e : RatFunc K →ₐ[K] E)
  set h := ψ RatFunc.X with hh
  have hgen : h = RatFunc.Luroth.generator E := by
    simp [hh, ψ, e]
  have hnc : ∀ c, h ≠ RatFunc.C c := fun c hc =>
    RatFunc.Luroth.generator_ne_C hE ⟨c, hgen ▸ hc⟩
  have hψ : ∀ u, ψ u = comp h u := algHom_eq_comp ψ
  have h0 : ∀ u, u ≠ 0 → comp h u ≠ 0 := fun u hu => by
    rw [← hψ]; exact (map_ne_zero ψ).mpr hu
  let f' : RatFunc K := e.symm ⟨f, hfE⟩
  let g' : RatFunc K := e.symm ⟨g, hgE⟩
  have hf' : comp h f' = f := by rw [← hψ]; simp [ψ, f']
  have hg' : comp h g' = g := by rw [← hψ]; simp [ψ, g']
  have hF : ∀ {P Q}, AtO P h Q → ∀ c, At Q f' c ↔ At P f c := fun hPQ c => by
    rw [← hf']; exact comp_iff hPQ (h0 f') c
  have hG : ∀ {P Q}, AtO P h Q → ∀ c, At Q g' c ↔ At P g c := fun hPQ c => by
    rw [← hg']; exact comp_iff hPQ (h0 g') c
  have hbad : ∀ {P Q}, AtO P h Q → (BadP k ℓ f' g' Q ↔ BadP k ℓ f g P) := fun hPQ => by
    simp only [BadP, hF hPQ, hG hPQ]
  -- generation
  have hGen : Gen f' g' := by
    unfold Gen
    apply IntermediateField.map_injective ψ
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map]
    have himg : ψ '' ({f', g'} : Set (RatFunc K)) = {f, g} := by
      rw [Set.image_pair, hψ, hψ, hf', hg']
    rw [himg]
    have : ψ.fieldRange = E := by
      ext x
      rw [AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp [ψ]⟩
    rw [this]
  -- values
  have hvals : (Values k ℓ f' g' Set.univ).Infinite := by
    intro hfin
    refine vals ((hfin.union (Set.Subsingleton.finite (s := {q : ℕ × ℕ |
      (q.1 : K) = valInf f' ∧ (q.2 : K) = valInf g'}) ?_)).subset ?_)
    · rintro q ⟨h1, h2⟩ q' ⟨h1', h2'⟩
      exact Prod.ext (Nat.cast_injective (R := K) (h1.trans h1'.symm))
        (Nat.cast_injective (R := K) (h2.trans h2'.symm))
    · rintro q ⟨hq1, hq2, τ, -, h1, h2, h3, h4⟩
      obtain ⟨Q, hQ⟩ := exists_atO (some τ) h
      have a1 := (hF hQ _).mpr (show At (some τ) f _ from ⟨h1, h3⟩)
      have a2 := (hG hQ _).mpr (show At (some τ) g _ from ⟨h2, h4⟩)
      cases Q with
      | some w => exact Or.inl ⟨hq1, hq2, w, trivial, a1.1, a2.1, a1.2, a2.2⟩
      | none => exact Or.inr ⟨a1.2.symm, a2.2.symm⟩
  -- bad points
  choose pre hpre using exists_pre hnc
  have hinj : Function.Injective pre := fun Q Q' hQQ =>
    atO_unique (hpre Q) (hQQ ▸ hpre Q')
  have hmaps : ∀ Q ∈ {Q | BadP k ℓ f' g' Q}, pre Q ∈ some '' Bad k ℓ f g := by
    intro Q hQ
    have hb := (hbad (hpre Q)).mp hQ
    cases hP : pre Q with
    | none => rw [hP] at hb; exact ((badP_none k ℓ f g).mp hb inf).elim
    | some τ => rw [hP] at hb; exact ⟨τ, (badP_some k ℓ f g τ).mp hb, rfl⟩
  have himgfin : (some '' Bad k ℓ f g).Finite := bad_fin.image _
  have hSfin : {Q | BadP k ℓ f' g' Q}.Finite :=
    Set.Finite.of_injOn hmaps hinj.injOn himgfin
  have hScard : {Q | BadP k ℓ f' g' Q}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard_of_injOn pre hmaps hinj.injOn himgfin).trans ?_
    rw [Set.ncard_image_of_injective _ (Option.some_injective K)]
    exact bad_card
  have hsub : some '' Bad k ℓ f' g' ⊆ {Q | BadP k ℓ f' g' Q} := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact (badP_some k ℓ f' g' τ).mpr hτ
  have hbf : (Bad k ℓ f' g').Finite :=
    (hSfin.subset hsub).of_finite_image (Option.some_injective K).injOn
  have hcount : badCount k ℓ f' g' ≤ 2 := by
    refine le_trans ?_ hScard
    unfold badCount
    rw [← Set.ncard_image_of_injective _ (Option.some_injective K)]
    split_ifs with hgi
    · exact Set.ncard_le_ncard hsub hSfin
    · have hnone : none ∈ {Q | BadP k ℓ f' g' Q} := (badP_none k ℓ f' g').mpr hgi
      have hnot : (none : Option K) ∉ some '' Bad k ℓ f' g' := by simp
      rw [← Set.ncard_insert_of_notMem hnot (hbf.image _)]
      exact Set.ncard_le_ncard (Set.insert_subset hnone hsub) hSfin
  exact ⟨⟨f', g', hbf, hcount, hvals⟩, hGen⟩

end

end JSP773.Glue
