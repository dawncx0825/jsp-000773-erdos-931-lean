import Mathlib

/-!
# JSP-773, two-pole equal orders: the squared fibre trace (material, Lemma 3)

For `D` of degree `2m` with `D(0) ≠ 0` and `L` of degree `≤ 2m`, the sum of `(L(t)/t^m)^2` over the
roots (with multiplicity) of `D - z X^m` is a polynomial in `z` of degree `≤ 2` whose `z²`-coefficient
is `m * (L_{2m}^2 / D_{2m}^2 + L_0^2 / D_0^2)`.  We only export the paired difference.
-/

noncomputable section

open Polynomial Finset

namespace JSP773.TwoPoleEq

variable {K : Type*} [Field K]

/-- Newton's identities for a multiset. -/
theorem newton_ms (s : Multiset K) (d : ℕ) (hd : 0 < d) :
    (s.map (· ^ d)).sum = (-1) ^ (d + 1) * d * s.esymm d -
      ∑ r ∈ Ioo 0 d, (-1) ^ r * s.esymm r * (s.map (· ^ (d - r))).sum := by
  classical
  set x : Fin s.toList.length → K := s.toList.get with hxdef
  have hx : (univ : Finset (Fin s.toList.length)).val.map x = s := by
    rw [Fin.univ_val_map, hxdef, List.ofFn_get, Multiset.coe_toList]
  have hps : ∀ n, MvPolynomial.aeval x (MvPolynomial.psum (Fin s.toList.length) K n)
      = (s.map (· ^ n)).sum := by
    intro n
    have : (s.map (· ^ n)).sum = ∑ i, x i ^ n := by
      conv_lhs => rw [← hx]
      rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
    rw [this]; simp [MvPolynomial.psum]
  have hes : ∀ n, MvPolynomial.aeval x (MvPolynomial.esymm (Fin s.toList.length) K n)
      = s.esymm n := by
    intro n; rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hx]
  have h := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin s.toList.length) K d hd)
  rw [hps] at h
  rw [h]
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, hes, map_sum, hps]
  congr 1
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i ∈ Set.Ioo 0 d then (-1 : K) ^ i * s.esymm i * (s.map (· ^ j)).sum else 0)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext r; simp only [mem_filter, mem_range, Set.mem_Ioo, mem_Ioo]; omega
  · intro r _; rfl

/-! ### Layers -/

/-- The layer polynomial `D - z X^m`. -/
def lay (D : K[X]) (m : ℕ) (z : K) : K[X] := D - C z * X ^ m

theorem lay_coeff (D : K[X]) (m : ℕ) (z : K) (i : ℕ) :
    (lay D m z).coeff i = D.coeff i - if i = m then z else 0 := by
  simp [lay, coeff_C_mul, coeff_X_pow]

theorem lay_natDegree {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    (lay D m z).natDegree = 2 * m := by
  rw [lay, natDegree_sub_eq_left_of_natDegree_lt, hD]
  exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le z m) (by omega)

theorem lay_leadingCoeff {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    (lay D m z).leadingCoeff = D.coeff (2 * m) := by
  rw [leadingCoeff, lay_natDegree hm hD, lay_coeff]; simp; omega


variable [IsAlgClosed K] in
theorem lay_card {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (z : K) :
    Multiset.card (lay D m z).roots = 2 * m := by
  rw [IsAlgClosed.card_roots_eq_natDegree, lay_natDegree hm hD]

variable [IsAlgClosed K] in
theorem lay_esymm {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) {j : ℕ} (hj : j ≤ 2 * m) :
    (lay D m z).roots.esymm j =
      (-1) ^ j / D.coeff (2 * m) * (D.coeff (2 * m - j) - if j = m then z else 0) := by
  have h := coeff_eq_esymm_roots_of_card (p := lay D m z) (k := 2 * m - j)
    (by rw [IsAlgClosed.card_roots_eq_natDegree]) (by rw [lay_natDegree hm hD]; omega)
  rw [lay_natDegree hm hD, lay_leadingCoeff hm hD, lay_coeff,
    show 2 * m - (2 * m - j) = j by omega] at h
  have hj' : (2 * m - j = m) ↔ (j = m) := by omega
  simp only [hj'] at h
  rw [h]
  have h1 : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have e : (-1 : K) ^ j / D.coeff (2 * m) * (D.coeff (2 * m) * (-1) ^ j * (lay D m z).roots.esymm j)
      = ((-1) ^ j * (-1) ^ j) * (lay D m z).roots.esymm j * (D.coeff (2 * m) / D.coeff (2 * m)) := by
    ring
  rw [e, h1, div_self hDN]; ring

/-! ### Power sums as polynomials in `z` -/

/-- `esymm_j` of the layer roots, as a polynomial in `z`. -/
def E (D : K[X]) (m j : ℕ) : K[X] :=
  C ((-1) ^ j / D.coeff (2 * m)) * (C (D.coeff (2 * m - j)) - if j = m then X else 0)

variable [IsAlgClosed K] in
theorem eval_E {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) {j : ℕ} (hj : j ≤ 2 * m) :
    (E D m j).eval z = (lay D m z).roots.esymm j := by
  rw [lay_esymm hm hD hDN z hj, E]
  split_ifs <;> simp

theorem natDegree_E (D : K[X]) (m j : ℕ) : (E D m j).natDegree ≤ if j = m then 1 else 0 := by
  unfold E
  refine (natDegree_C_mul_le _ _).trans ?_
  split_ifs
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp

/-- Power sums of the layer roots, as polynomials in `z`, by Newton's recursion. -/
def S (D : K[X]) (m : ℕ) : ℕ → K[X]
  | d => C ((-1 : K) ^ (d + 1) * (d : K)) * E D m d -
      ∑ r ∈ (Ioo 0 d).attach, C ((-1 : K) ^ (r : ℕ)) * E D m r * S D m (d - r)
decreasing_by
  have := r.2; simp only [mem_Ioo] at this; omega

theorem S_eq (D : K[X]) (m d : ℕ) : S D m d = C ((-1 : K) ^ (d + 1) * (d : K)) * E D m d -
      ∑ r ∈ Ioo 0 d, C ((-1 : K) ^ r) * E D m r * S D m (d - r) := by
  rw [S, Finset.sum_attach (Ioo 0 d) (fun r => C ((-1 : K) ^ r) * E D m r * S D m (d - r))]

variable [IsAlgClosed K] in
theorem eval_S {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hDN : D.coeff (2 * m) ≠ 0) (z : K) :
    ∀ d, 1 ≤ d → d ≤ 2 * m → (S D m d).eval z = ((lay D m z).roots.map (· ^ d)).sum := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h1 h2
    rw [newton_ms _ d (by omega), S_eq, eval_sub, eval_mul, eval_C, eval_E hm hD hDN z h2,
      eval_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [mem_Ioo] at hr
    rw [eval_mul, eval_mul, eval_C, eval_E hm hD hDN z (by omega), ih (d - r) (by omega)
      (by omega) (by omega)]

theorem natDegree_S {D : K[X]} {m : ℕ} (hm : 1 ≤ m) : ∀ d, (S D m d).natDegree ≤ d / m := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hE : ∀ j, (E D m j).natDegree ≤ j / m := fun j => (natDegree_E D m j).trans (by
      split_ifs with h
      · subst h; rw [Nat.div_self (by omega)]
      · exact Nat.zero_le _)
    rw [S_eq]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hE d)) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    rw [mem_Ioo] at hr
    refine (natDegree_mul_le).trans ?_
    refine le_trans (add_le_add ((natDegree_C_mul_le _ _).trans (hE r)) (ih (d - r) (by omega))) ?_
    calc r / m + (d - r) / m ≤ (r + (d - r)) / m := Nat.div_add_div_le_add_div
      _ = d / m := by rw [Nat.add_sub_cancel' (by omega)]

theorem natDegree_S_le_one {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d < 2 * m) :
    (S D m d).natDegree ≤ 1 :=
  (natDegree_S hm d).trans (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).2
    (by linarith)))

theorem natDegree_S_le_two {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d ≤ 2 * m) :
    (S D m d).natDegree ≤ 2 :=
  (natDegree_S hm d).trans ((Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by nlinarith))

theorem coeff_one_S_m {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hDN : D.coeff (2 * m) ≠ 0) :
    (S D m m).coeff 1 = m / D.coeff (2 * m) := by
  rw [S_eq, coeff_sub, finsetSum_coeff]
  have h0 : ∑ r ∈ Ioo 0 m, (C ((-1 : K) ^ r) * E D m r * S D m (m - r)).coeff 1 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [mem_Ioo] at hr
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have h1 := (natDegree_C_mul_le ((-1 : K) ^ r) (E D m r)).trans (natDegree_E D m r)
    have h2 := natDegree_S (D := D) hm (m - r)
    rw [if_neg (by omega)] at h1
    rw [Nat.div_eq_of_lt (by omega)] at h2
    omega
  rw [h0, sub_zero, coeff_C_mul, E, coeff_C_mul, if_pos rfl, coeff_sub, coeff_C, coeff_X_one]
  simp only [one_ne_zero, if_false]
  have h1 : ((-1 : K) ^ (m + 1)) * (-1) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
  rw [show (-1 : K) ^ (m + 1) * ↑m * ((-1) ^ m / D.coeff (2 * m) * (0 - 1))
    = -((-1) ^ (m + 1) * (-1) ^ m) * (↑m / D.coeff (2 * m)) by ring, h1]; ring

theorem coeff_two_S_two_m {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K]
    (hDN : D.coeff (2 * m) ≠ 0) :
    (S D m (2 * m)).coeff 2 = m / D.coeff (2 * m) ^ 2 := by
  rw [S_eq, coeff_sub, finsetSum_coeff]
  have hE2 : (C ((-1 : K) ^ (2 * m + 1) * ↑(2 * m)) * E D m (2 * m)).coeff 2 = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have := (natDegree_C_mul_le ((-1 : K) ^ (2 * m + 1) * ↑(2 * m)) _).trans (natDegree_E D m (2 * m))
    rw [if_neg (by omega)] at this; omega
  rw [hE2, zero_sub, Finset.sum_eq_single_of_mem m (by rw [mem_Ioo]; omega)]
  · -- the r = m term
    have hEm : (C ((-1 : K) ^ m) * E D m m).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_E D m m).trans (by simp))
    have hSm : (S D m m).natDegree ≤ 1 := natDegree_S_le_one hm (by omega)
    have hc := coeff_mul_add_eq_of_natDegree_le hEm hSm
    rw [show (1 : ℕ) + 1 = 2 from rfl] at hc
    rw [show 2 * m - m = m by omega, hc, coeff_one_S_m hm hDN, coeff_C_mul, E, coeff_C_mul,
      if_pos rfl, coeff_sub, coeff_C, coeff_X_one]
    simp only [one_ne_zero, if_false]
    have h1 : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    rw [show -((-1 : K) ^ m * ((-1) ^ m / D.coeff (2 * m) * (0 - 1)) * (↑m / D.coeff (2 * m)))
      = ((-1) ^ m * (-1) ^ m) * (↑m / D.coeff (2 * m) ^ 2) by ring, h1, one_mul]
  · intro r hr hrm
    rw [mem_Ioo] at hr
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    have h1 := (natDegree_C_mul_le ((-1 : K) ^ r) (E D m r)).trans (natDegree_E D m r)
    rw [if_neg hrm] at h1
    have h2 := natDegree_S_le_one (D := D) hm (d := 2 * m - r) (by omega)
    omega


/-! ### Reversal: the inverse roots are the roots of the reflected layer -/

theorem reflect_prod_X_sub_C (s : Multiset K) :
    reflect (Multiset.card s) ((s.map fun a => X - C a).prod) =
      (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hdeg : ((s.map fun a => X - C a).prod).natDegree ≤ Multiset.card s := by
      rw [natDegree_multiset_prod_of_monic _ (by simp [monic_X_sub_C])]; simp
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      reflect_mul (X - C a) _ (natDegree_X_sub_C_le a) hdeg, ih, Multiset.map_cons,
      Multiset.prod_cons]
    congr 1
    rw [reflect_sub, show (X : K[X]) = X ^ 1 by simp, reflect_monomial, reflect_C, revAt_le (le_refl 1)]
    simp

theorem roots_prod_one_sub (s : Multiset K) (h0 : (0 : K) ∉ s) :
    ((s.map fun a => 1 - C a * X).prod).roots = s.map (·⁻¹) := by
  have e : (s.map fun a => 1 - C a * X) = s.map fun a => C (-a) * (X - C a⁻¹) := by
    apply Multiset.map_congr rfl
    intro a ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have e1 : C (-a) * (X - C a⁻¹) = -(C a * X) + C (a * a⁻¹) := by
      simp only [C_neg, C_mul]; ring
    rw [e1, mul_inv_cancel₀ ha0, C_1]; ring
  have hc : (s.map fun a => C (-a)).prod = C ((s.map fun a => -a).prod) := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  have hne : (s.map fun a => -a).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff]; simp only [Multiset.mem_map, neg_eq_zero, exists_eq_right]
    exact h0
  rw [e, Multiset.prod_map_mul, hc, roots_C_mul _ hne,
    show (s.map fun a => X - C a⁻¹) = (s.map (·⁻¹)).map fun a => X - C a by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

variable [IsAlgClosed K] in
theorem roots_lay_reflect {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (z : K) :
    (lay (reflect (2 * m) D) m z).roots = (lay D m z).roots.map (·⁻¹) := by
  have hrl : lay (reflect (2 * m) D) m z = reflect (2 * m) (lay D m z) := by
    rw [lay, lay, reflect_sub, reflect_C_mul_X_pow, revAt_le (by omega),
      show 2 * m - m = m by omega]
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := lay D m z)
    (by rw [IsAlgClosed.card_roots_eq_natDegree])
  have hlc : (lay D m z).leadingCoeff ≠ 0 := by
    rw [lay_leadingCoeff hm hD]
    intro h
    have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  have h0 : (0 : K) ∉ (lay D m z).roots := by
    intro h
    have := (mem_roots'.mp h).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero, lay_coeff, if_neg (by omega), sub_zero] at this
    exact hD0 this
  rw [hrl]
  conv_lhs => rw [← hp]
  rw [reflect_C_mul, roots_C_mul _ hlc, show 2 * m = Multiset.card (lay D m z).roots from
    (lay_card hm hD z).symm, reflect_prod_X_sub_C, roots_prod_one_sub _ h0]

theorem reflect_facts {D : K[X]} {m : ℕ} (hD : D.natDegree = 2 * m) (hD0 : D.coeff 0 ≠ 0) :
    (reflect (2 * m) D).natDegree = 2 * m ∧ (reflect (2 * m) D).coeff (2 * m) = D.coeff 0 ∧
      (reflect (2 * m) D).coeff 0 = D.coeff (2 * m) := by
  have c1 : (reflect (2 * m) D).coeff (2 * m) = D.coeff 0 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  have c2 : (reflect (2 * m) D).coeff 0 = D.coeff (2 * m) := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
  refine ⟨le_antisymm ?_ ?_, c1, c2⟩
  · exact natDegree_reflect_le.trans (by rw [hD, max_self])
  · exact le_natDegree_of_ne_zero (by rw [c1]; exact hD0)

/-! ### The squared trace -/

/-- `∑ (L(t)/t^m)^2` over the roots of `D - z X^m`, with multiplicity. -/
def tr (D L : K[X]) (m : ℕ) (z : K) : K :=
  ((lay D m z).roots.map fun t => (L.eval t / t ^ m) ^ 2).sum

/-- `t^(i - 2m)` as a natural power of `t` or of `t⁻¹`. -/
def wt (m i : ℕ) (t : K) : K := if 2 * m ≤ i then t ^ (i - 2 * m) else t⁻¹ ^ (2 * m - i)

theorem sq_div_expand {L : K[X]} {m : ℕ} (hL : L.natDegree ≤ 2 * m) {t : K} (ht : t ≠ 0) :
    (L.eval t / t ^ m) ^ 2 = ∑ i ∈ range (4 * m + 1), (L * L).coeff i * wt m i t := by
  have h1 : (L.eval t / t ^ m) ^ 2 = (L * L).eval t / t ^ (2 * m) := by
    rw [eval_mul, div_pow, ← pow_mul, mul_comm m 2, sq]
  have hdeg : (L * L).natDegree < 4 * m + 1 := by
    have := natDegree_mul_le (p := L) (q := L); omega
  rw [h1, eval_eq_sum_range' hdeg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_assoc]
  congr 1
  unfold wt
  split_ifs with h
  · rw [div_eq_iff (pow_ne_zero _ ht), ← pow_add, Nat.sub_add_cancel h]
  · rw [inv_pow, div_eq_iff (pow_ne_zero _ ht)]
    field_simp
    rw [← pow_add]; congr 1; omega

theorem ms_sum_comm (s : Multiset K) (I : Finset ℕ) (f : ℕ → K → K) :
    (s.map fun t => ∑ i ∈ I, f i t).sum = ∑ i ∈ I, (s.map (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Finset.sum_add_distrib]

/-- The `i`-th Laurent power sum as a polynomial in `z`. -/
def W (D : K[X]) (m i : ℕ) : K[X] :=
  if 2 * m ≤ i then (if i = 2 * m then C ((2 * m : ℕ) : K) else S D m (i - 2 * m))
  else S (reflect (2 * m) D) m (2 * m - i)

/-- The squared trace as a polynomial in `z`. -/
def Pi (D L : K[X]) (m : ℕ) : K[X] := ∑ i ∈ range (4 * m + 1), C ((L * L).coeff i) * W D m i

variable [IsAlgClosed K] in
theorem eval_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m) (hD0 : D.coeff 0 ≠ 0)
    (z : K) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).eval z = ((lay D m z).roots.map (wt m i)).sum := by
  have hDN : D.coeff (2 * m) ≠ 0 := by
    intro h; have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  obtain ⟨r1, r2, r3⟩ := reflect_facts hD hD0
  unfold W wt
  by_cases h1 : 2 * m ≤ i
  · simp only [h1, if_true]
    by_cases h2 : i = 2 * m
    · subst h2; simp [lay_card hm hD]
    · rw [if_neg h2, eval_S hm hD hDN z (i - 2 * m) (by omega) (by omega)]
  · simp only [h1, if_false]
    rw [eval_S hm r1 (by rw [r2]; exact hD0) z (2 * m - i) (by omega) (by omega),
      roots_lay_reflect hm hD hD0, Multiset.map_map]
    rfl

variable [IsAlgClosed K] in
theorem eval_Pi {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) (z : K) :
    (Pi D L m).eval z = tr D L m z := by
  have hnz : ∀ t ∈ (lay D m z).roots, t ≠ 0 := by
    intro t ht h; subst h
    have := (mem_roots'.mp ht).2
    rw [IsRoot, ← coeff_zero_eq_eval_zero, lay_coeff, if_neg (by omega), sub_zero] at this
    exact hD0 this
  rw [tr, Multiset.map_congr rfl (fun t ht => sq_div_expand hL (hnz t ht)), ms_sum_comm, Pi,
    eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [eval_mul, eval_C, eval_W hm hD hD0 z (by omega), Multiset.sum_map_mul_left]

theorem natDegree_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).natDegree ≤ 2 := by
  unfold W
  split_ifs
  · rw [natDegree_C]; norm_num
  · exact natDegree_S_le_two hm (by omega)
  · exact natDegree_S_le_two hm (by omega)

theorem natDegree_Pi (D L : K[X]) {m : ℕ} (hm : 1 ≤ m) : (Pi D L m).natDegree ≤ 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [mem_range] at hi
  exact (natDegree_C_mul_le _ _).trans (natDegree_W hm (by omega))

theorem coeff_two_W {D : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) {i : ℕ} (hi : i ≤ 4 * m) :
    (W D m i).coeff 2 = (if i = 4 * m then m / D.coeff (2 * m) ^ 2 else 0) +
      (if i = 0 then m / D.coeff 0 ^ 2 else 0) := by
  have hDN : D.coeff (2 * m) ≠ 0 := by
    intro h; have : D.leadingCoeff = 0 := by rw [leadingCoeff, hD]; exact h
    exact hD0 (by rw [leadingCoeff_eq_zero.mp this]; simp)
  obtain ⟨r1, r2, r3⟩ := reflect_facts hD hD0
  unfold W
  by_cases h1 : 2 * m ≤ i
  · rw [if_pos h1, if_neg (show i ≠ 0 by omega), add_zero]
    by_cases h2 : i = 2 * m
    · rw [if_pos h2, if_neg (by omega), coeff_C]; simp
    · rw [if_neg h2]
      by_cases h3 : i = 4 * m
      · rw [if_pos h3, show i - 2 * m = 2 * m by omega, coeff_two_S_two_m hm hDN]
      · rw [if_neg h3]
        exact coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_S_le_one hm (by omega)) (by norm_num))
  · rw [if_neg h1, if_neg (show i ≠ 4 * m by omega), zero_add]
    by_cases h3 : i = 0
    · rw [if_pos h3, h3, Nat.sub_zero, coeff_two_S_two_m hm (by rw [r2]; exact hD0), r2]
    · rw [if_neg h3]
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_S_le_one hm (by omega)) (by norm_num))

theorem coeff_two_Pi {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) [CharZero K] (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) :
    (Pi D L m).coeff 2 = m * ((L.coeff (2 * m) / D.coeff (2 * m)) ^ 2 +
      (L.coeff 0 / D.coeff 0) ^ 2) := by
  rw [Pi, finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [coeff_C_mul, coeff_two_W hm hD hD0 (by rw [mem_range] at hi; omega)])]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' _ _ , Finset.sum_ite_eq' _ _, if_pos (by simp), if_pos (by simp)]
  have e1 : (L * L).coeff (4 * m) = L.coeff (2 * m) ^ 2 := by
    rw [show 4 * m = 2 * m + 2 * m by ring, coeff_mul_add_eq_of_natDegree_le hL hL, sq]
  rw [e1, mul_coeff_zero, ← sq]
  ring

variable [IsAlgClosed K] in
/-- **Lemma 3, paired form.** -/
theorem trace_pair [CharZero K] {D L : K[X]} {m : ℕ} (hm : 1 ≤ m) (hD : D.natDegree = 2 * m)
    (hD0 : D.coeff 0 ≠ 0) (hL : L.natDegree ≤ 2 * m) (z w : K) :
    tr D L m z + tr D L m (-z) - tr D L m w - tr D L m (-w) =
      2 * m * ((L.coeff (2 * m) / D.coeff (2 * m)) ^ 2 + (L.coeff 0 / D.coeff 0) ^ 2) *
        (z ^ 2 - w ^ 2) := by
  have hlt : (Pi D L m).natDegree < 3 := by have := natDegree_Pi D L hm; omega
  simp only [← eval_Pi hm hD hD0 hL, eval_eq_sum_range' hlt, Finset.sum_range_succ,
    Finset.sum_range_zero, coeff_two_Pi hm hD hD0 hL]
  ring

end JSP773.TwoPoleEq
