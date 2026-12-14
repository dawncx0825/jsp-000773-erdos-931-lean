import JSP773.TwoPoleEqTrace

/-!
# JSP-773, two-pole equal orders are impossible for `4 ≤ ℓ < k` (polynomial form)

Material lemmas 1, 2, 4–7, assembled with the paired squared trace `trace_pair`.
No structure from `JSP773.Interface` is used here; `TwoPoleData` is unpacked in a separate file.
-/

noncomputable section

open Polynomial Finset

namespace JSP773.TwoPoleEq

/-! ### Lemma 1 and Lemma 7: the integer grid -/

/-- The centred mark `J + 1 - 2j`, computed in `ℤ`. -/
def zz (J j : ℕ) : ℤ := (J : ℤ) + 1 - 2 * j

/-- `0` for odd `J`, `1` for even `J`: the least square on the centred grid. -/
def eps (J : ℕ) : ℤ := ((J : ℤ) + 1) % 2

theorem eps_cases (J : ℕ) : eps J = 0 ∨ eps J = 1 := by unfold eps; omega

theorem eps_sq (J : ℕ) : eps J ^ 2 = eps J := by rcases eps_cases J with h | h <;> rw [h] <;> norm_num

theorem grid_sq {J j : ℕ} (hj : j ∈ Icc 1 J) :
    eps J ≤ zz J j ^ 2 ∧ zz J j ^ 2 ≤ ((J : ℤ) - 1) ^ 2 := by
  rw [mem_Icc] at hj
  constructor
  · have : eps J = 0 ∨ (eps J = 1 ∧ zz J j ≠ 0) := by unfold eps zz; omega
    rcases this with h | ⟨h, h'⟩
    · rw [h]; positivity
    · rw [h]
      have := Int.one_le_abs h'
      nlinarith [sq_abs (zz J j)]
  · exact sq_le_sq' (by unfold zz; omega) (by unfold zz; omega)

theorem grid_inner {J j : ℕ} (h2 : 2 ≤ j) (h3 : j + 1 ≤ J) : zz J j ^ 2 ≤ ((J : ℤ) - 3) ^ 2 :=
  sq_le_sq' (by unfold zz; omega) (by unfold zz; omega)

/-- **Lemma 7.** -/
theorem width_gap {k ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) :
    ((k : ℤ) - 2) * (((ℓ : ℤ) - 1) ^ 2 - eps ℓ) < ((ℓ : ℤ) - 2) * (((k : ℤ) - 1) ^ 2 - eps k) := by
  have e1 := eps_cases k
  have e2 := eps_cases ℓ
  have hl : (4 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hkl : (ℓ : ℤ) + 1 ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ eps ℓ := by rcases e2 with h | h <;> rw [h] <;> norm_num
  have h1 : eps k ≤ 1 := by rcases e1 with h | h <;> rw [h] <;> norm_num
  have key : 0 < ((k : ℤ) - 2) * (((ℓ : ℤ) - 2) * ((k : ℤ) - ℓ) - 1) := by
    apply mul_pos (by linarith)
    nlinarith
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 2 by linarith) h0,
    mul_nonneg (show (0 : ℤ) ≤ (ℓ : ℤ) - 2 by linarith) (show 0 ≤ 1 - eps k by linarith)]

/-! ### Integer-valued sums over a multiset -/

theorem ms_int {K : Type*} [Field K] [CharZero K] (s : Multiset K) (g : K → K) (lo hi : ℤ)
    (h : ∀ t ∈ s, ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ g t = n) :
    ∃ M : ℤ, (s.map g).sum = M ∧ (Multiset.card s : ℤ) * lo ≤ M ∧ M ≤ Multiset.card s * hi ∧
      (M = Multiset.card s * hi → ∀ t ∈ s, g t = hi) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨n, h1, h2, h3⟩ := h a (Multiset.mem_cons_self a s)
    obtain ⟨M, hM, hM1, hM2, hM3⟩ := ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))
    refine ⟨n + M, by simp [h3, hM], ?_, ?_, ?_⟩
    · rw [Multiset.card_cons]; push_cast; linarith
    · rw [Multiset.card_cons]; push_cast; linarith
    · intro heq t ht
      rw [Multiset.card_cons] at heq; push_cast at heq
      have hn : n = hi := by linarith
      have hM' : M = Multiset.card s * hi := by linarith
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · rw [h3, hn]
      · exact hM3 hM' t ht

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-! ### Lemma 2: centred layers and the transfer of marks -/

/-- `2F + (k+1) X^m`; its layer at `zz k i` is `2 (F + i X^m)`. -/
def Pc (F : K[X]) (k m : ℕ) : K[X] := C 2 * F + C ((k : K) + 1) * X ^ m

omit [IsAlgClosed K] in
theorem Pc_coeff (F : K[X]) (k m i : ℕ) :
    (Pc F k m).coeff i = 2 * F.coeff i + if i = m then (k : K) + 1 else 0 := by
  rw [Pc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

omit [IsAlgClosed K] in
theorem Pc_facts {F : K[X]} {k m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) :
    (Pc F k m).natDegree = 2 * m ∧ (Pc F k m).coeff 0 ≠ 0 ∧ (Pc F k m).coeff (2 * m) ≠ 0 := by
  have h2F : (C (2 : K) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (by norm_num), hF]
  have hdeg : (Pc F k m).natDegree = 2 * m := by
    rw [Pc, natDegree_add_eq_left_of_natDegree_lt, h2F]
    rw [h2F]
    exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ m) (by omega)
  refine ⟨hdeg, ?_, ?_⟩
  · rw [Pc_coeff, if_neg (by omega), add_zero, coeff_zero_eq_eval_zero]
    exact mul_ne_zero (by norm_num) hF0
  · intro h
    have : (Pc F k m).leadingCoeff = 0 := by rw [leadingCoeff, hdeg]; exact h
    rw [leadingCoeff_eq_zero] at this
    rw [this, natDegree_zero] at hdeg; omega

omit [IsAlgClosed K] in
/-- **Lemma 2** (one direction). -/
theorem transfer {F G : K[X]} {k ℓ m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0)
    (hdir : ∀ τ : K, τ ≠ 0 → (∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 →
      (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)
    {i : ℕ} (hi : i ∈ Icc 1 k) {t : K} (ht : t ∈ (lay (Pc F k m) m (zz k i : K)).roots) :
    t ≠ 0 ∧ (Pc F k m).eval t / t ^ m = (zz k i : K) ∧
      ∃ j ∈ Icc 1 ℓ, (Pc G ℓ m).eval t / t ^ m = (zz ℓ j : K) := by
  have hr := (mem_roots'.mp ht).2
  rw [IsRoot, lay, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hr
  have hP : (Pc F k m).eval t = 2 * F.eval t + ((k : K) + 1) * t ^ m := by
    simp [Pc]
  rw [hP] at hr
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero, mul_zero, add_zero] at hr
    exact hF0 (by simpa using hr)
  refine ⟨ht0, ?_, ?_⟩
  · rw [hP, div_eq_iff (pow_ne_zero _ ht0), hr]
  have hFi : F.eval t + (i : K) * t ^ m = 0 := by
    unfold zz at hr; push_cast at hr; linear_combination hr / 2
  have hprod := hdir t ht0 (Finset.prod_eq_zero hi hFi)
  obtain ⟨j, hj, hGj⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨j, hj, ?_⟩
  rw [div_eq_iff (pow_ne_zero _ ht0)]
  simp only [Pc, eval_add, eval_mul, eval_C, eval_pow, eval_X, zz]
  push_cast
  linear_combination 2 * hGj

/-- The squared trace on the layer `zz k i` is an integer, with bounds taken from the marks. -/
theorem layer_int {F G : K[X]} {k ℓ m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0)
    (hdir : ∀ τ : K, τ ≠ 0 → (∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 →
      (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)
    {i : ℕ} (hi : i ∈ Icc 1 k) (lo hi' : ℤ)
    (hb : ∀ t ∈ (lay (Pc F k m) m (zz k i : K)).roots, ∀ j ∈ Icc 1 ℓ,
      (Pc G ℓ m).eval t / t ^ m = (zz ℓ j : K) → lo ≤ zz ℓ j ^ 2 ∧ zz ℓ j ^ 2 ≤ hi') :
    ∃ M : ℤ, tr (Pc F k m) (Pc G ℓ m) m (zz k i : K) = M ∧ 2 * m * lo ≤ M ∧ M ≤ 2 * m * hi' ∧
      (M = 2 * m * hi' → ∀ t ∈ (lay (Pc F k m) m (zz k i : K)).roots,
        ((Pc G ℓ m).eval t / t ^ m) ^ 2 = hi') := by
  obtain ⟨M, h1, h2, h3, h4⟩ := ms_int (lay (Pc F k m) m (zz k i : K)).roots
    (fun t => ((Pc G ℓ m).eval t / t ^ m) ^ 2) lo hi' (by
      intro t ht
      obtain ⟨_, _, j, hj, hval⟩ := transfer hm hF0 hdir hi ht
      obtain ⟨b1, b2⟩ := hb t ht j hj hval
      exact ⟨zz ℓ j ^ 2, b1, b2, by simp only [hval]; push_cast; ring⟩)
  have hc : (Multiset.card (lay (Pc F k m) m (zz k i : K)).roots : ℤ) = 2 * m := by
    rw [lay_card hm (Pc_facts hm hF hF0).1]; push_cast; ring
  rw [hc] at h2 h3 h4
  exact ⟨M, h1, h2, h3, h4⟩

/-! ### Lemma 4: real structure -/

omit [IsAlgClosed K] in
theorem real_Pc (φ : K →+* ℂ) {F : K[X]} (rF : ∀ i, (φ (F.coeff i)).im = 0) (k m : ℕ) :
    ∀ i, (φ ((Pc F k m).coeff i)).im = 0 := by
  intro i
  rw [Pc_coeff]
  split_ifs <;> simp [map_add, map_mul, map_ofNat, rF i, map_natCast]

omit [IsAlgClosed K] [CharZero K] in
theorem ratio_real (φ : K →+* ℂ) {x y : K} (hx : (φ x).im = 0) (hy : (φ y).im = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ φ (x / y) = ρ ∧ φ (y / x) = (ρ⁻¹ : ℝ) := by
  have ex : φ x = ((φ x).re : ℂ) := Complex.ext (by simp) (by simp [hx])
  have ey : φ y = ((φ y).re : ℂ) := Complex.ext (by simp) (by simp [hy])
  have nx : (φ x).re ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hx0; rw [ex, h]; simp
  have ny : (φ y).re ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hy0; rw [ey, h]; simp
  refine ⟨(φ x).re / (φ y).re, div_ne_zero nx ny, ?_, ?_⟩
  · rw [map_div₀, ex, ey]; push_cast; simp
  · rw [map_div₀, ex, ey]; push_cast; rw [inv_div]; simp

omit [IsAlgClosed K] in
theorem to_real (φ : K →+* ℂ) {c : K} {cr : ℝ} (hc : φ c = cr) {m : ℕ} {M1 M2 M3 M4 z w : ℤ}
    (h : (M1 : K) + M2 - M3 - M4 = 2 * m * c * ((z : K) ^ 2 - (w : K) ^ 2)) :
    (M1 : ℝ) + M2 - M3 - M4 = 2 * m * cr * ((z : ℝ) ^ 2 - (w : ℝ) ^ 2) := by
  have := congrArg φ h
  simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_natCast, map_ofNat, hc] at this
  exact_mod_cast this

/-! ### Lemmas 5–7: the arithmetic, isolated from the polynomials -/

theorem sq_sub_pos {x e : ℝ} (hx : 3 ≤ x) (he : e ≤ 1) : 0 < x ^ 2 - e := by nlinarith

/-- Lemmas 4–7 as pure arithmetic on the integer traces. `hinner` is Lemma 6's input: once the
two reverse endpoint traces saturate, the inner forward layers `i = 2, k-1` have integer traces
bounded by the inner width `(ℓ-3)²`. -/
theorem finish {k ℓ m : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : 4 ≤ u * v)
    {XA XmA Xr Xmr YB YmB Ys Yms : ℤ}
    (hXA : XA ≤ 2 * m * ((ℓ : ℤ) - 1) ^ 2) (hXmA : XmA ≤ 2 * m * ((ℓ : ℤ) - 1) ^ 2)
    (hXr : 2 * m * eps ℓ ≤ Xr) (hXmr : 2 * m * eps ℓ ≤ Xmr)
    (hYB : YB ≤ 2 * m * ((k : ℤ) - 1) ^ 2) (hYmB : YmB ≤ 2 * m * ((k : ℤ) - 1) ^ 2)
    (hYs : 2 * m * eps k ≤ Ys) (hYms : 2 * m * eps k ≤ Yms)
    (hT1 : (XA : ℝ) + XmA - Xr - Xmr = 2 * m * u * (((k : ℝ) - 1) ^ 2 - (eps k : ℝ)))
    (hU1 : (YB : ℝ) + YmB - Ys - Yms = 2 * m * v * (((ℓ : ℝ) - 1) ^ 2 - (eps ℓ : ℝ)))
    (hinner : YB = 2 * m * ((k : ℤ) - 1) ^ 2 → YmB = 2 * m * ((k : ℤ) - 1) ^ 2 →
      ∃ X2 Xm2 : ℤ, X2 ≤ 2 * m * ((ℓ : ℤ) - 3) ^ 2 ∧ Xm2 ≤ 2 * m * ((ℓ : ℤ) - 3) ^ 2 ∧
        (XA : ℝ) + XmA - X2 - Xm2 = 2 * m * u * (((k : ℝ) - 1) ^ 2 - ((k : ℝ) - 3) ^ 2)) :
    False := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < 2 * m := by linarith
  have hlR : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hkl : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have ek1 : (eps k : ℝ) ≤ 1 := by rcases eps_cases k with h | h <;> rw [h] <;> norm_num
  have el1 : (eps ℓ : ℝ) ≤ 1 := by rcases eps_cases ℓ with h | h <;> rw [h] <;> norm_num
  -- real forms of the bounds
  have rXA : (XA : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 1) ^ 2 := by exact_mod_cast hXA
  have rXmA : (XmA : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 1) ^ 2 := by exact_mod_cast hXmA
  have rXr : 2 * m * (eps ℓ : ℝ) ≤ Xr := by exact_mod_cast hXr
  have rXmr : 2 * m * (eps ℓ : ℝ) ≤ Xmr := by exact_mod_cast hXmr
  have rYB : (YB : ℝ) ≤ 2 * m * ((k : ℝ) - 1) ^ 2 := by exact_mod_cast hYB
  have rYmB : (YmB : ℝ) ≤ 2 * m * ((k : ℝ) - 1) ^ 2 := by exact_mod_cast hYmB
  have rYs : 2 * m * (eps k : ℝ) ≤ Ys := by exact_mod_cast hYs
  have rYms : 2 * m * (eps k : ℝ) ≤ Yms := by exact_mod_cast hYms
  have Dk0 : 0 < ((k : ℝ) - 1) ^ 2 - eps k := sq_sub_pos (by linarith) ek1
  have Dl0 : 0 < ((ℓ : ℝ) - 1) ^ 2 - eps ℓ := sq_sub_pos (by linarith) el1
  -- Lemma 4
  have w1 : 2 * m * (u * (((k : ℝ) - 1) ^ 2 - eps k)) ≤
      2 * m * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by linarith
  have w2 : 2 * m * (v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) ≤
      2 * m * (2 * (((k : ℝ) - 1) ^ 2 - eps k)) := by linarith
  have h1 := le_of_mul_le_mul_left w1 hN
  have h2 := le_of_mul_le_mul_left w2 hN
  -- Lemma 5
  have h4 : v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) = 2 * (((k : ℝ) - 1) ^ 2 - eps k) := by
    have a1 := mul_le_mul_of_nonneg_right huv Dk0.le
    have a2 := mul_le_mul_of_nonneg_left h1 hv.le
    nlinarith
  have h5 : u * (((k : ℝ) - 1) ^ 2 - eps k) = 2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) := by
    have a1 := mul_le_mul_of_nonneg_right huv Dl0.le
    have a2 : u * v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) = 2 * (u * (((k : ℝ) - 1) ^ 2 - eps k)) := by
      rw [mul_assoc, h4]; ring
    linarith
  have hU' : 2 * (m : ℝ) * (v * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) =
      2 * m * (2 * (((k : ℝ) - 1) ^ 2 - eps k)) := by rw [h4]
  have hT' : 2 * (m : ℝ) * (u * (((k : ℝ) - 1) ^ 2 - eps k)) =
      2 * m * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by rw [h5]
  have sB : (YB : ℝ) = 2 * m * ((k : ℝ) - 1) ^ 2 := by linarith
  have smB : (YmB : ℝ) = 2 * m * ((k : ℝ) - 1) ^ 2 := by linarith
  obtain ⟨X2, Xm2, hX2, hXm2, hT3⟩ := hinner (by exact_mod_cast sB) (by exact_mod_cast smB)
  have rX2 : (X2 : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 3) ^ 2 := by exact_mod_cast hX2
  have rXm2 : (Xm2 : ℝ) ≤ 2 * m * ((ℓ : ℝ) - 3) ^ 2 := by exact_mod_cast hXm2
  -- Lemma 6: the inner step
  have hsum : (XA : ℝ) + XmA ≥ 2 * m * (2 * ((ℓ : ℝ) - 1) ^ 2) := by linarith
  have hstep : 2 * m * (u * ((k : ℝ) - 2)) ≥ 2 * m * (2 * ((ℓ : ℝ) - 2)) := by linarith
  have hs2 : u * ((k : ℝ) - 2) ≥ 2 * ((ℓ : ℝ) - 2) := le_of_mul_le_mul_left hstep hN
  -- Lemma 7
  have g' : ((k : ℝ) - 2) * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ) <
      ((ℓ : ℝ) - 2) * (((k : ℝ) - 1) ^ 2 - eps k) := by exact_mod_cast width_gap hℓ hk
  have b1 := mul_le_mul_of_nonneg_right hs2 Dk0.le
  have b2 : ((k : ℝ) - 2) * (u * (((k : ℝ) - 1) ^ 2 - eps k)) =
      ((k : ℝ) - 2) * (2 * (((ℓ : ℝ) - 1) ^ 2 - eps ℓ)) := by rw [h5]
  linarith

/-! ### Assembly -/

/-- **Equal pole orders are impossible**, polynomial form: with `n = m`, the data of a two-pole
configuration for `4 ≤ ℓ < k` lead to a contradiction. -/
theorem eq_orders_false (φ : K →+* ℂ) {k ℓ m : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (hm : 1 ≤ m)
    {F G : K[X]} (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (rF : ∀ i, (φ (F.coeff i)).im = 0) (rG : ∀ i, (φ (G.coeff i)).im = 0)
    (hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ m)) = 0)) : False := by
  set P := Pc F k m with hPdef
  set Q := Pc G ℓ m with hQdef
  obtain ⟨hP, hP0, hPN⟩ := Pc_facts (k := k) hm hF hF0
  obtain ⟨hQ, hQ0, hQN⟩ := Pc_facts (k := ℓ) hm hG hG0
  have fwd := fun τ hτ => (hmatch τ hτ).mp
  have bwd := fun τ hτ => (hmatch τ hτ).mpr
  have hk3 : 3 ≤ k := by omega
  -- the six forward layers and four reverse layers
  have mem1 : ∀ J : ℕ, 3 ≤ J → 1 ∈ Icc 1 J ∧ J ∈ Icc 1 J ∧ (J + 1) / 2 ∈ Icc 1 J ∧
      (J + 2) / 2 ∈ Icc 1 J ∧ 2 ∈ Icc 1 J ∧ J - 1 ∈ Icc 1 J := by
    intro J hJ; simp only [mem_Icc]; omega
  obtain ⟨k1, kk, kr, kmr, k2, km2⟩ := mem1 k hk3
  obtain ⟨l1, ll, ls, lms, -, -⟩ := mem1 ℓ (by omega)
  have gk : ∀ J : ℕ, 3 ≤ J → zz J J = -zz J 1 ∧ zz J ((J + 2) / 2) = -zz J ((J + 1) / 2) ∧
      zz J (J - 1) = -zz J 2 ∧ zz J 1 = (J : ℤ) - 1 ∧ zz J ((J + 1) / 2) = eps J ∧
      zz J 2 = (J : ℤ) - 1 - 2 := by
    intro J hJ; unfold zz eps; omega
  obtain ⟨gk1, gk2, gk3, gk4, gk5, gk6⟩ := gk k hk3
  obtain ⟨gl1, gl2, -, gl4, gl5, -⟩ := gk ℓ (by omega)
  have plain_f := fun i (hi : i ∈ Icc 1 k) => layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi
    (eps ℓ) (((ℓ : ℤ) - 1) ^ 2) (fun _ _ j hj _ => grid_sq hj)
  have plain_b := fun j (hj : j ∈ Icc 1 ℓ) => layer_int (G := F) (ℓ := k) hm hG hG0 bwd hj
    (eps k) (((k : ℤ) - 1) ^ 2) (fun _ _ i hi _ => grid_sq hi)
  obtain ⟨XA, eXA, -, hXA, -⟩ := plain_f 1 k1
  obtain ⟨XmA, eXmA, -, hXmA, -⟩ := plain_f k kk
  obtain ⟨Xr, eXr, hXr, -, -⟩ := plain_f _ kr
  obtain ⟨Xmr, eXmr, hXmr, -, -⟩ := plain_f _ kmr
  obtain ⟨YB, eYB, -, hYB, sYB⟩ := plain_b 1 l1
  obtain ⟨YmB, eYmB, -, hYmB, sYmB⟩ := plain_b ℓ ll
  obtain ⟨Ys, eYs, hYs, -, -⟩ := plain_b _ ls
  obtain ⟨Yms, eYms, hYms, -, -⟩ := plain_b _ lms
  -- the real ratios
  have rP := real_Pc φ rF k m
  have rQ := real_Pc φ rG ℓ m
  obtain ⟨ρ1, hρ1, e1, e1'⟩ := ratio_real φ (rQ (2 * m)) (rP (2 * m)) hQN hPN
  obtain ⟨ρ0, hρ0, e0, e0'⟩ := ratio_real φ (rQ 0) (rP 0) hQ0 hP0
  set u : ℝ := ρ1 ^ 2 + ρ0 ^ 2 with hu
  set v : ℝ := (ρ1⁻¹) ^ 2 + (ρ0⁻¹) ^ 2 with hv
  have hcu : φ ((Q.coeff (2 * m) / P.coeff (2 * m)) ^ 2 + (Q.coeff 0 / P.coeff 0) ^ 2) = u := by
    rw [map_add, map_pow, map_pow, e1, e0, hu]; push_cast; ring
  have hcv : φ ((P.coeff (2 * m) / Q.coeff (2 * m)) ^ 2 + (P.coeff 0 / Q.coeff 0) ^ 2) = v := by
    rw [map_add, map_pow, map_pow, e1', e0', hv]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have huv : 4 ≤ u * v := by
    have ha : 0 < ρ1 ^ 2 := by positivity
    have hb : 0 < ρ0 ^ 2 := by positivity
    have : u * v - 4 = (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by
      rw [hu, hv]; field_simp; ring
    have : 0 ≤ (ρ1 ^ 2 - ρ0 ^ 2) ^ 2 / (ρ1 ^ 2 * ρ0 ^ 2) := by positivity
    linarith
  -- trace identities
  have castneg : ∀ a b : ℤ, b = -a → -((a : ℤ) : K) = ((b : ℤ) : K) := by
    intro a b h; rw [h]; push_cast; ring
  have T1 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k ((k + 1) / 2) : K)
  rw [castneg _ _ gk1, castneg _ _ gk2, eXA, eXmA, eXr, eXmr] at T1
  have U1 := trace_pair hm hQ hQ0 hP.le (zz ℓ 1 : K) (zz ℓ ((ℓ + 1) / 2) : K)
  rw [castneg _ _ gl1, castneg _ _ gl2, eYB, eYmB, eYs, eYms] at U1
  have T1r := to_real φ hcu T1
  have U1r := to_real φ hcv U1
  rw [gk4, gk5] at T1r
  rw [gl4, gl5] at U1r
  have ek : ((eps k : ℤ) : ℝ) ^ 2 = (eps k : ℝ) := by exact_mod_cast eps_sq k
  have el : ((eps ℓ : ℤ) : ℝ) ^ 2 = (eps ℓ : ℝ) := by exact_mod_cast eps_sq ℓ
  rw [ek] at T1r
  rw [el] at U1r
  push_cast at T1r U1r
  refine finish hℓ hk hm hu0 hv0 huv hXA hXmA hXr hXmr hYB hYmB hYs hYms T1r U1r ?_
  intro satB satmB
  have pt1 := sYB satB
  have ptl := sYmB satmB
  -- Lemma 6: the inner forward layers avoid both short endpoints
  have inner := fun i (hi : i ∈ Icc 1 k) (hz : zz k i ^ 2 ≠ ((k : ℤ) - 1) ^ 2) =>
    layer_int (G := G) (ℓ := ℓ) hm hF hF0 fwd hi 0 (((ℓ : ℤ) - 3) ^ 2) (by
      intro t ht j hj hval
      obtain ⟨ht0, hpv, -⟩ := transfer (G := G) (ℓ := ℓ) hm hF0 fwd hi ht
      have hQne : ∀ w : K, lay Q m w ≠ 0 := by
        intro w h
        have := lay_natDegree hm hQ w
        rw [h, natDegree_zero] at this; omega
      have hroot : ∀ w : K, Q.eval t / t ^ m = w → t ∈ (lay Q m w).roots := by
        intro w hw
        rw [mem_roots (hQne w), IsRoot, lay, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
          sub_eq_zero]
        rw [div_eq_iff (pow_ne_zero _ ht0)] at hw; exact hw
      have hne : ∀ j', (j' = 1 ∨ j' = ℓ) → j ≠ j' := by
        intro j' hj' hjj
        subst hjj
        have hsq : (P.eval t / t ^ m) ^ 2 = ((((k : ℤ) - 1) ^ 2 : ℤ) : K) := by
          rcases hj' with rfl | rfl
          · exact pt1 t (hroot _ hval)
          · exact ptl t (hroot _ hval)
        rw [hpv] at hsq
        exact hz (by exact_mod_cast hsq)
      rw [mem_Icc] at hj
      refine ⟨by positivity, grid_inner (by have := hne 1 (Or.inl rfl); omega)
        (by have := hne ℓ (Or.inr rfl); omega)⟩)
  have hz2 : zz k 2 ^ 2 ≠ ((k : ℤ) - 1) ^ 2 := by
    rw [gk6]; intro h
    have e : ((k : ℤ) - 1 - 2) ^ 2 - ((k : ℤ) - 1) ^ 2 = -4 * k + 8 := by ring
    rw [h, sub_self] at e; omega
  have hzm2 : zz k (k - 1) ^ 2 ≠ ((k : ℤ) - 1) ^ 2 := by
    rw [gk3, neg_sq, gk6]; intro h
    have e : ((k : ℤ) - 1 - 2) ^ 2 - ((k : ℤ) - 1) ^ 2 = -4 * k + 8 := by ring
    rw [h, sub_self] at e; omega
  obtain ⟨X2, eX2, -, hX2, -⟩ := inner 2 k2 hz2
  obtain ⟨Xm2, eXm2, -, hXm2, -⟩ := inner (k - 1) km2 hzm2
  have T3 := trace_pair hm hP hP0 hQ.le (zz k 1 : K) (zz k 2 : K)
  rw [castneg _ _ gk1, castneg _ _ gk3, eXA, eXmA, eX2, eXm2] at T3
  have T3r := to_real φ hcu T3
  rw [gk4, gk6] at T3r
  push_cast at T3r
  refine ⟨X2, Xm2, hX2, hXm2, ?_⟩
  rw [T3r]; ring

end JSP773.TwoPoleEq
