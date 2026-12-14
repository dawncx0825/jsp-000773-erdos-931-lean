import JSP773.DTraceQ

/-!
# The strict two-pole upper bound `(ℓ - 1) n < k m` for `k > ℓ`

If `(ℓ - 1) n = k m`, the matched configuration is rigid: `∏_j (G + j X^n) = c · ∏_i (F + i X^m) ·
(X G' - n G)`.  Reading this at every marked point gives a rational number `r_t` with
`r_t = c · W(t) / t^m`, `W = X F' - m F`, so the layer sums `U_i = ∑ r_t²` are `c²` times the
squared trace of `DTraceQ`, a quadratic in `i` with top coefficient `2 m³`.  Since `c` is real,
`U_i` is concave in `i`, so every layer is bounded by the endpoint bound `2 m R²`, and the
pointwise inequality `2 / a ≥ 3 - a²` summed against binomial weights gives
`m 2^{k-1} ≤ n 2^{ℓ-1}`, impossible together with `(ℓ - 1) n = k m` once `k > ℓ ≥ 4`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace JSP773.StrictTwo

open Polynomial Finset

/-! ### Part 1: the rational inequality -/

/-- `(j - 1)! (N - j)!` as a rational. -/
def fct (N j : ℕ) : ℚ := (((j - 1).factorial * (N - j).factorial : ℕ) : ℚ)

lemma fct_pos (N j : ℕ) : 0 < fct N j := by
  unfold fct; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

lemma fct_le {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : fct N j ≤ ((N - 1).factorial : ℚ) := by
  unfold fct
  have h := Nat.factorial_mul_factorial_dvd_factorial_add (j - 1) (N - j)
  rw [show j - 1 + (N - j) = N - 1 by omega] at h
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) h

lemma fct_one (N : ℕ) : fct N 1 = ((N - 1).factorial : ℚ) := by simp [fct]

lemma fct_self (N : ℕ) : fct N N = ((N - 1).factorial : ℚ) := by simp [fct, mul_comm]

lemma sum_binom (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Icc 1 N, ((N - 1).factorial : ℚ) / fct N j = 2 ^ (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h : ∀ j ∈ Icc 1 (M + 1), ((M + 1 - 1).factorial : ℚ) / fct (M + 1) j =
      (M.choose (j - 1) : ℚ) := by
    intro j hj; rw [mem_Icc] at hj
    have := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ M by omega)
    rw [show M - (j - 1) = M + 1 - j by omega] at this
    rw [div_eq_iff (fct_pos _ _).ne', fct, Nat.add_sub_cancel]
    rw [← this]; push_cast; ring
  rw [sum_congr rfl h, Nat.add_sub_cancel]
  have h2 : ∑ j ∈ Icc 1 (M + 1), (M.choose (j - 1) : ℚ) = ∑ i ∈ range (M + 1), (M.choose i : ℚ) := by
    refine sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hj ⊢; omega
    · intro i hi; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hi ⊢; omega
    · intro j hj; simp only [mem_Icc, mem_range, coe_Icc, coe_range, Set.mem_Icc, Set.mem_Iio] at hj ⊢; omega
    · intro i _; simp
    · intro j _; rfl
  rw [h2]; exact_mod_cast Nat.sum_range_choose M

lemma pointwise {W a : ℚ} (hW : 0 ≤ W) (ha : 0 < a) : W * (3 - a ^ 2) ≤ 2 * W / a := by
  rw [le_div_iff₀ ha]
  nlinarith [mul_nonneg hW (mul_nonneg (sq_nonneg (a - 1)) (by linarith : (0 : ℚ) ≤ a + 2))]

section Pure

variable {ι : Type*} (T : Finset ι) (iF jG eG : ι → ℕ) (k ℓ : ℕ)

/-- The rational value at a marked point. -/
def rr (t : ι) : ℚ := fct ℓ (jG t) / ((eG t : ℚ) * fct k (iF t))

/-- The layer sums. -/
def UU (i : ℕ) : ℚ := ∑ t ∈ T with iF t = i, rr iF jG eG k ℓ t ^ 2

/-- The endpoint scale `(ℓ-1)!/(k-1)!`. -/
def RR : ℚ := ((ℓ - 1).factorial : ℚ) / ((k - 1).factorial : ℚ)

variable {T iF jG eG k ℓ}

lemma RR_pos : 0 < RR k ℓ := by
  unfold RR; exact div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

lemma rr_pos {t : ι} (he : 1 ≤ eG t) : 0 < rr iF jG eG k ℓ t := by
  unfold rr
  exact div_pos (fct_pos _ _) (mul_pos (by exact_mod_cast he) (fct_pos _ _))

/-- **Endpoints and concavity.** -/
lemma UU_le {m : ℕ} (hk : 2 ≤ k)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (β : ℚ) (hβ : 0 ≤ β)
    (hchord : ∀ i ∈ Icc 1 k, ((k : ℚ) - 1) * UU T iF jG eG k ℓ i =
      ((k : ℚ) - i) * UU T iF jG eG k ℓ 1 + ((i : ℚ) - 1) * UU T iF jG eG k ℓ k -
        2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i)) :
    ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2 := by
  have hend : ∀ i₀, (i₀ = 1 ∨ i₀ = k) → UU T iF jG eG k ℓ i₀ ≤ 2 * m * RR k ℓ ^ 2 := by
    intro i₀ hi₀
    have hmem : i₀ ∈ Icc 1 k := by rw [mem_Icc]; omega
    have hfk : fct k i₀ = ((k - 1).factorial : ℚ) := by
      rcases hi₀ with h | h <;> rw [h]
      · exact fct_one k
      · exact fct_self k
    calc UU T iF jG eG k ℓ i₀ ≤ ∑ t ∈ T with iF t = i₀, RR k ℓ ^ 2 := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_filter] at ht
          have h1 := rr_pos (iF := iF) (jG := jG) (k := k) (ℓ := ℓ) (he t ht.1)
          refine pow_le_pow_left₀ h1.le ?_ 2
          unfold rr RR
          rw [ht.2, hfk]
          have hjt := hj t ht.1; rw [mem_Icc] at hjt
          have hfl := fct_le hjt.1 hjt.2
          have he1 : (1 : ℚ) ≤ eG t := by exact_mod_cast he t ht.1
          have hkf : (0 : ℚ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
          have he0 : (0 : ℚ) < eG t := by linarith
          rw [div_le_div_iff₀ (mul_pos he0 hkf) hkf]
          have h3 := mul_le_mul_of_nonneg_right hfl hkf.le
          have h4 : ((ℓ - 1).factorial : ℚ) * (k - 1).factorial ≤
              ((ℓ - 1).factorial : ℚ) * ((eG t : ℚ) * (k - 1).factorial) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          linarith
      _ = 2 * m * RR k ℓ ^ 2 := by rw [sum_const, hcard i₀ hmem, nsmul_eq_mul]; push_cast; ring
  intro i hi
  have h1 := hend 1 (Or.inl rfl)
  have hk' := hend k (Or.inr rfl)
  have hc := hchord i hi
  rw [mem_Icc] at hi
  have hi1 : (1 : ℚ) ≤ i := by exact_mod_cast hi.1
  have hik : (i : ℚ) ≤ k := by exact_mod_cast hi.2
  have hk1 : (1 : ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  have hprod : 0 ≤ 2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i) := by
    have : (0 : ℚ) ≤ (m : ℚ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this hβ) (by linarith : (0:ℚ) ≤ k - 1))
      (by linarith : (0:ℚ) ≤ i - 1)) (by linarith : (0:ℚ) ≤ k - i)
    nlinarith
  have hle : ((k : ℚ) - 1) * UU T iF jG eG k ℓ i ≤ ((k : ℚ) - 1) * (2 * m * RR k ℓ ^ 2) := by
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℚ) ≤ k - i),
      mul_le_mul_of_nonneg_left hk' (by linarith : (0:ℚ) ≤ i - 1)]
  exact le_of_mul_le_mul_left hle (by linarith)

/-- **The weighted pointwise sum.** -/
theorem pure_bound {m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n)
    (hU : ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2) :
    (m : ℚ) * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1) := by
  set R := RR k ℓ
  have hR : 0 < R := RR_pos
  set Wv : ℕ → ℚ := fun i => ((k - 1).factorial : ℚ) / fct k i
  set Z : ℕ → ℚ := fun j => ((ℓ - 1).factorial : ℚ) / fct ℓ j
  have hWv : ∀ i, 0 ≤ Wv i := fun i =>
    div_nonneg (by exact_mod_cast (Nat.factorial_pos _).le) (fct_pos _ _).le
  have hkf : (0 : ℚ) < (k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hlf : (0 : ℚ) < (ℓ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have key : ∀ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) ≤ 2 * (eG t : ℚ) * Z (jG t) := by
    intro t ht
    have hpos := rr_pos (iF := iF) (jG := jG) (k := k) (ℓ := ℓ) (he t ht)
    have h := pointwise (hWv (iF t)) (div_pos hpos hR)
    refine h.trans (le_of_eq ?_)
    have he0 : (0 : ℚ) < eG t := by exact_mod_cast he t ht
    have h1 := fct_pos k (iF t); have h2 := fct_pos ℓ (jG t)
    simp only [Wv, Z, R, RR, rr]
    field_simp
  have hL : ∑ t ∈ T, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * 2 ^ (ℓ - 1) := by
    rw [← sum_fiberwise_of_maps_to hj]
    have : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, 2 * (eG t : ℚ) * Z (jG t) = 4 * n * Z j := by
      intro j hjm
      rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← sum_mul, ← mul_sum, hesum j hjm]
      ring
    rw [sum_congr rfl this, ← mul_sum, sum_binom ℓ hl]
  have hRs : ∑ t ∈ T, Wv (iF t) * (3 - (rr iF jG eG k ℓ t / R) ^ 2) =
      ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    rw [← sum_fiberwise_of_maps_to hi]
    refine sum_congr rfl fun i hi' => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], ← mul_sum, sum_sub_distrib,
      sum_const, hcard i hi', UU, sum_div]
    simp only [div_pow, nsmul_eq_mul]; push_cast; ring
  have hge : ∑ i ∈ Icc 1 k, Wv i * (4 * m) ≤ ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (hWv i)
    have h2 : UU T iF jG eG k ℓ i / R ^ 2 ≤ 2 * m :=
      (div_le_iff₀ (by positivity)).2 (hU i hi')
    linarith
  have hW2 : ∑ i ∈ Icc 1 k, Wv i * (4 * m) = 4 * m * 2 ^ (k - 1) := by
    rw [← sum_mul, sum_binom k hk]; ring
  have := sum_le_sum key
  linarith

end Pure


/-! ### Part 2: the signed products `dQ` -/

/-- `∏_{x ∈ [1,N], x ≠ j} (x - j)`. -/
def dQ (N j : ℕ) : ℚ := ∏ x ∈ (Icc 1 N).erase j, ((x : ℚ) - j)

lemma dQ_ne_zero (N j : ℕ) : dQ N j ≠ 0 :=
  prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (by exact_mod_cast (mem_erase.1 hx).1)

lemma absprod_base (j : ℕ) (hj : 1 ≤ j) :
    ∏ x ∈ Ico 1 j, |(x : ℚ) - j| = ((j - 1).factorial : ℚ) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← prod_Ico_id_eq_factorial, Nat.cast_prod]
  refine prod_nbij' (fun x => j' + 1 - x) (fun y => j' + 1 - y) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hx ⊢; omega
  · intro x hx
    simp only [mem_Ico] at hx
    have h1 : (x : ℚ) < ((j' + 1 : ℕ) : ℚ) := by exact_mod_cast hx.2
    rw [abs_of_neg (by linarith)]
    push_cast [Nat.cast_sub hx.2.le]; ring

lemma absprod (j : ℕ) (hj : 1 ≤ j) (d : ℕ) :
    ∏ x ∈ (Icc 1 (j + d)).erase j, |(x : ℚ) - j| = ((j - 1).factorial * d.factorial : ℕ) := by
  induction d with
  | zero => rw [Nat.add_zero, Icc_erase_right, absprod_base j hj]; simp
  | succ d ih =>
    have hins : Icc 1 (j + (d + 1)) = insert (j + d + 1) (Icc 1 (j + d)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, erase_insert_of_ne (by omega), prod_insert (by simp), ih, Nat.factorial_succ]
    push_cast
    rw [abs_of_pos (by linarith)]; ring

lemma dQ_sq {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : dQ N j ^ 2 = fct N j ^ 2 := by
  have h := absprod j hj (N - j)
  rw [show j + (N - j) = N by omega, ← abs_prod] at h
  rw [← sq_abs, dQ, h, fct]

/-! ### Part 3: rigidity of the equality configuration -/

section Alg

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

open JSP773.LCount JSP773.TraceQ

lemma rootMult_prod (s : Finset ℕ) (f : ℕ → 𝕜[X]) (hf : ∀ i ∈ s, f i ≠ 0) (t : 𝕜) :
    (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, rootMultiplicity_mul, ih fun i hi => hf i (mem_insert_of_mem hi)]
    exact mul_ne_zero (hf a (mem_insert_self _ _))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi))

lemma levL_eval (F : 𝕜[X]) (m : ℕ) (c t : 𝕜) : (levL F m c).eval t = F.eval t + c * t ^ m := by
  simp [levL]

lemma lev_unique {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0)
    {a b t : 𝕜} (ha : t ∈ ptsL F m a) (hb : t ∈ ptsL F m b) : a = b := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 ha
  rw [mem_ptsL hm hF, levL_eval] at ha hb
  exact mul_right_cancel₀ (pow_ne_zero m ht0) (by linear_combination ha - hb)

lemma mem_marksL_iff {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∃ i ∈ Icc 1 k, t ∈ ptsL F m (i : 𝕜) := by
  rw [mem_marksL hm hF]
  simp only [mem_ptsL hm hF, levL_eval]

lemma rootMult_levels {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {k : ℕ} {t : 𝕜} {i₀ : ℕ} (hi₀ : i₀ ∈ Icc 1 k)
    (ht : t ∈ ptsL F m (i₀ : 𝕜)) :
    ∑ i ∈ Icc 1 k, (levL F m (i : 𝕜)).rootMultiplicity t =
      (levL F m (i₀ : 𝕜)).rootMultiplicity t := by
  refine sum_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd hi₀ h)
  refine rootMultiplicity_eq_zero fun hr => hi ?_
  have hr' : t ∈ ptsL F m (i : 𝕜) := (mem_ptsL hm hF).2 hr
  exact_mod_cast lev_unique hm hF hF0 hr' ht

lemma rootMult_levels_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    {k : ℕ} {t : 𝕜} (ht : t ∉ marksL F m k) :
    ∑ i ∈ Icc 1 k, (levL F m (i : 𝕜)).rootMultiplicity t = 0 := by
  refine sum_eq_zero fun i hi => rootMultiplicity_eq_zero fun hr => ht ?_
  exact (mem_marksL_iff hm hF).2 ⟨i, hi, (mem_ptsL hm hF).2 hr⟩

/-- **Rigidity.**  In the equality case, `∏_j (G + j X^n) = c · ∏_i (F + i X^m) · (X G' - n G)`. -/
theorem rigid {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) (hl : 1 ≤ ℓ)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) :
    ∃ c : 𝕜, (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) =
      C c * ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n) ∧
      c = (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)).leadingCoeff /
        ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n).leadingCoeff := by
  obtain ⟨hW0, hVsum, -⟩ := extremalL_of_eq hm hn hF hG hF0 hG0 hl heq hdeg
  set PG := ∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)
  set PF := ∏ i ∈ Icc 1 k, levL F m (i : 𝕜)
  set V := wronL G n
  have hPG : PG ≠ 0 := prod_ne_zero_iff.2 fun j _ => levL_ne_zero hn hG _
  have hPF : PF ≠ 0 := prod_ne_zero_iff.2 fun i _ => levL_ne_zero hm hF _
  have hV : V ≠ 0 := wronL_ne_zero hn hG
  have hPFV : PF * V ≠ 0 := mul_ne_zero hPF hV
  have hmult : ∀ t, PG.rootMultiplicity t = (PF * V).rootMultiplicity t := by
    intro t
    rw [rootMultiplicity_mul hPFV, rootMult_prod _ _ (fun j _ => levL_ne_zero hn hG _),
      rootMult_prod _ _ (fun i _ => levL_ne_zero hm hF _)]
    by_cases ht : t ∈ marksL F m k
    · obtain ⟨i₀, hi₀, hti⟩ := (mem_marksL_iff hm hF).1 ht
      obtain ⟨j₀, hj₀, htj⟩ := (mem_marksL_iff hn hG).1 (heq ▸ ht)
      rw [rootMult_levels hm hF hF0 hi₀ hti, rootMult_levels hn hG hG0 hj₀ htj,
        ← wronL_rootMultiplicity hm hF hF0 hti, ← wronL_rootMultiplicity hn hG hG0 htj, hW0 t ht]
      ring
    · have htG : t ∉ marksL G n ℓ := heq ▸ ht
      rw [rootMult_levels_zero hm hF ht, rootMult_levels_zero hn hG htG]
      have h := sum_ord_leL hn hG (insert t (marksL F m k))
      rw [sum_insert ht, hVsum] at h
      have : (wronL G n).rootMultiplicity t = 0 := by omega
      rw [show V = wronL G n from rfl, this]
  have hroots : PG.roots = (PF * V).roots := by
    ext t; rw [count_roots, count_roots, hmult]
  have e1 : C PG.leadingCoeff * Qp PG.roots = PG :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have e2 : C (PF * V).leadingCoeff * Qp (PF * V).roots = PF * V :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : (PF * V).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hPFV
  refine ⟨PG.leadingCoeff / (PF * V).leadingCoeff, ?_, rfl⟩
  rw [hroots] at e1
  calc PG = C PG.leadingCoeff * Qp (PF * V).roots := e1.symm
    _ = C (PG.leadingCoeff / (PF * V).leadingCoeff) *
        (C (PF * V).leadingCoeff * Qp (PF * V).roots) := by
      rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hlc]
    _ = _ := by rw [e2]


lemma eval_erase_prod {G : 𝕜[X]} {n ℓ j : ℕ} {t : 𝕜} (hj : j ∈ Icc 1 ℓ)
    (hGt : G.eval t + (j : 𝕜) * t ^ n = 0) :
    (∏ x ∈ (Icc 1 ℓ).erase j, levL G n (x : 𝕜)).eval t = ((dQ ℓ j : ℚ) : 𝕜) * (t ^ n) ^ (ℓ - 1) := by
  rw [eval_prod, dQ, Rat.cast_prod, ← show ((Icc 1 ℓ).erase j).card = ℓ - 1 by
    rw [card_erase_of_mem hj, Nat.card_Icc]; omega, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [levL_eval]; push_cast; linear_combination hGt

/-- **The local value at a marked point.** -/
theorem local_value {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hk : 1 ≤ k) (hdeg : (ℓ - 1) * n = k * m) {c : 𝕜}
    (hrig : (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) =
      C c * ((∏ i ∈ Icc 1 k, levL F m (i : 𝕜)) * wronL G n))
    {t : 𝕜} {i j : ℕ} (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 ℓ)
    (hti : t ∈ ptsL F m (i : 𝕜)) (htj : t ∈ ptsL G n (j : 𝕜)) :
    ((dQ ℓ j : ℚ) : 𝕜) * t ^ m =
      c * (wronL F m).eval t * ((levL G n (j : 𝕜)).rootMultiplicity t : 𝕜) * ((dQ k i : ℚ) : 𝕜) := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 hti
  have hMt := (mem_ptsL hn hG).1 htj
  have hLt := (mem_ptsL hm hF).1 hti
  have hGt : G.eval t + (j : 𝕜) * t ^ n = 0 := by rw [← levL_eval]; exact hMt
  have hFt : F.eval t + (i : 𝕜) * t ^ m = 0 := by rw [← levL_eval]; exact hLt
  have hA := eval_erase_prod hj hGt
  have hB := eval_erase_prod hi hFt
  rw [← mul_prod_erase (Icc 1 ℓ) (fun x => levL G n (x : 𝕜)) hj,
    ← mul_prod_erase (Icc 1 k) (fun x => levL F m (x : 𝕜)) hi] at hrig
  have hWid := wronL_identity F hm (i : 𝕜)
  have hVid := wronL_identity G hn (j : 𝕜)
  generalize ∏ x ∈ (Icc 1 ℓ).erase j, levL G n (x : 𝕜) = A at hA hrig
  generalize ∏ x ∈ (Icc 1 k).erase i, levL F m (x : 𝕜) = B at hB hrig
  have hM0 : levL G n (j : 𝕜) ≠ 0 := levL_ne_zero hn hG _
  have he : 1 ≤ (levL G n (j : 𝕜)).rootMultiplicity t := (rootMultiplicity_pos hM0).2 hMt
  obtain ⟨U, hMU, hUdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hM0 t
  have hUt : U.eval t ≠ 0 := fun h => hUdvd (dvd_iff_isRoot.2 h)
  have hLV : (X - C t) * (levL F m (i : 𝕜) /ₘ (X - C t)) = levL F m (i : 𝕜) :=
    mul_divByMonic_eq_iff_isRoot.2 hLt
  generalize levL F m (i : 𝕜) /ₘ (X - C t) = Vv at hLV
  generalize (levL G n (j : 𝕜)).rootMultiplicity t = e at he hMU ⊢
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  generalize levL G n (j : 𝕜) = M at hMU hVid hrig hMt
  generalize levL F m (i : 𝕜) = L at hLV hWid hrig hLt
  subst hMU hLV
  -- the value of `W` at `t`
  have hWt : (wronL F m).eval t = t * Vv.eval t := by
    have h := congrArg (eval t) hWid
    simp [derivative_mul] at h
    linear_combination -h
  -- the factorisation of the Wronskian numerator of `G`
  set Y := C ((e' + 1 : ℕ) : 𝕜) * X * U + (X - C t) * (X * derivative U - C (n : 𝕜) * U) with hY
  have hV : wronL G n = (X - C t) ^ e' * Y := by
    have h2 : wronL G n = X * derivative ((X - C t) ^ (e' + 1) * U) -
        C (n : 𝕜) * ((X - C t) ^ (e' + 1) * U) := by linear_combination -hVid
    rw [h2, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, hY]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring
  rw [hV] at hrig
  have hcancel : U * A = C c * Vv * B * Y := by
    apply mul_left_cancel₀ (pow_ne_zero (e' + 1) (X_sub_C_ne_zero t))
    linear_combination hrig
  have hev := congrArg (eval t) hcancel
  simp only [eval_mul, eval_C, hA, hB, hY, eval_add, eval_X, eval_sub, sub_self, zero_mul,
    add_zero] at hev
  have hpow : (t ^ n) ^ (ℓ - 1) = (t ^ m) ^ (k - 1) * t ^ m := by
    have h1 : m * (k - 1) + m = m * k := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [← pow_mul, ← pow_mul, ← pow_add, h1, mul_comm n, hdeg, mul_comm]
  rw [hpow] at hev
  rw [hWt]
  apply mul_left_cancel₀ (mul_ne_zero hUt (pow_ne_zero (k - 1) (pow_ne_zero m ht0)))
  linear_combination hev


/-- `c² = β` with `β` rational and `c` real under `φ` forces `β ≥ 0`. -/
lemma sq_rat_nonneg (φ : 𝕜 →+* ℂ) {c : 𝕜} (hc : (φ c).im = 0) {β : ℚ}
    (hβ : (β : 𝕜) = c ^ 2) : 0 ≤ β := by
  set z := φ c with hzdef
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hc])
  have h1 : ((β : ℝ) : ℂ) = ((z.re ^ 2 : ℝ) : ℂ) := by
    calc ((β : ℝ) : ℂ) = φ (β : 𝕜) := by rw [map_ratCast, Complex.ofReal_ratCast]
      _ = z ^ 2 := by rw [hβ, map_pow]
      _ = (z.re : ℂ) ^ 2 := by rw [← hz]
      _ = ((z.re ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (β : ℝ) = z.re ^ 2 := Complex.ofReal_injective h1
  have : (0 : ℝ) ≤ β := by rw [h2]; positivity
  exact_mod_cast this

/-- The closing arithmetic: `m 2^{k-1} ≤ n 2^{ℓ-1}` is incompatible with `(ℓ-1) n = k m`. -/
lemma final_arith {m n k ℓ : ℕ} (hm : 1 ≤ m) (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (hdeg : (ℓ - 1) * n = k * m) (h : (m : ℚ) * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1)) : False := by
  have h' : m * 2 ^ (k - 1) ≤ n * 2 ^ (ℓ - 1) := by exact_mod_cast h
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = L + 2 + d := ⟨k - L - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hdeg h'
  rw [show L + 2 + d - 1 = L + (d + 1) by omega, pow_add] at h'
  have hpos : 0 < 2 ^ L := by positivity
  have h2 : m * 2 ^ (d + 1) ≤ n := by
    have : 2 ^ L * (m * 2 ^ (d + 1)) ≤ 2 ^ L * n := by
      calc 2 ^ L * (m * 2 ^ (d + 1)) = m * (2 ^ L * 2 ^ (d + 1)) := by ring
        _ ≤ n * 2 ^ L := h'
        _ = 2 ^ L * n := by ring
    exact Nat.le_of_mul_le_mul_left this hpos
  have hd : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self
  have h3 : L * (m * 2 ^ (d + 1)) ≤ (L + 2 + d) * m := by
    rw [← hdeg]; exact Nat.mul_le_mul_left L h2
  have h4 : L * m * (d + 2) ≤ L * (m * 2 ^ (d + 1)) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have h5 : 3 * m * d ≤ L * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right m (by omega))
  nlinarith

/-- **The equality case `(ℓ-1) n = k m` is impossible** (`4 ≤ ℓ < k`, real leading coefficients). -/
theorem no_equality (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) : False := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hW0, -, -⟩ := extremalL_of_eq hm hn hF hG hF0 hG0 (by omega) heq hdeg
  obtain ⟨c, hrig, hcdef⟩ := rigid hm hn hF hG hF0 hG0 (by omega) heq hdeg
  -- `c` is real
  have hcR : (φ c).im = 0 := by
    have hVlc : (wronL G n).leadingCoeff = (n : 𝕜) * G.leadingCoeff := by
      rw [leadingCoeff, wronL_natDegree hn hG, wronL_coeff, leadingCoeff, hG]; push_cast; ring
    have ha : φ G.leadingCoeff = ((φ G.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hGr])
    have hb : φ F.leadingCoeff = ((φ F.leadingCoeff).re : ℂ) :=
      Complex.ext (by simp) (by simp [hFr])
    have key : φ c = (((φ G.leadingCoeff).re ^ ℓ /
        ((φ F.leadingCoeff).re ^ k * ((n : ℝ) * (φ G.leadingCoeff).re)) : ℝ) : ℂ) := by
      rw [hcdef, leadingCoeff_mul, leadingCoeff_prod, leadingCoeff_prod, hVlc]
      simp only [levL_leadingCoeff hn hG, levL_leadingCoeff hm hF, prod_const, Nat.card_Icc,
        Nat.add_sub_cancel]
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_natCast]
      push_cast
      rw [← ha, ← hb]
    rw [key, Complex.ofReal_im]
  have hex : ∀ t ∈ marksL F m k, ∃ i ∈ Icc 1 k, t ∈ ptsL F m (i : 𝕜) :=
    fun t ht => (mem_marksL_iff hm hF).1 ht
  have hexG : ∀ t ∈ marksL F m k, ∃ j ∈ Icc 1 ℓ, t ∈ ptsL G n (j : 𝕜) :=
    fun t ht => (mem_marksL_iff hn hG).1 (heq ▸ ht)
  choose! iF hiF hiF' using hex
  choose! jG hjG hjG' using hexG
  set T := marksL F m k with hT
  set eG : 𝕜 → ℕ := fun t => (levL G n (jG t : 𝕜)).rootMultiplicity t with heG
  have he : ∀ t ∈ T, 1 ≤ eG t := fun t ht =>
    (rootMultiplicity_pos (levL_ne_zero hn hG _)).2 ((mem_ptsL hn hG).1 (hjG' t ht))
  have hfilF : ∀ i ∈ Icc 1 k, T.filter (fun t => iF t = i) = ptsL F m (i : 𝕜) := by
    intro i hi; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hiF' t ht
    · intro ht
      have htT : t ∈ T := (mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hm hF hF0 (hiF' t htT) ht⟩
  have hfilG : ∀ j ∈ Icc 1 ℓ, T.filter (fun t => jG t = j) = ptsL G n (j : 𝕜) := by
    intro j hj; ext t; rw [mem_filter]; constructor
    · rintro ⟨ht, rfl⟩; exact hjG' t ht
    · intro ht
      have htT : t ∈ T := by
        rw [heq]; exact (mem_marksL_iff hn hG).2 ⟨j, hj, ht⟩
      exact ⟨htT, by exact_mod_cast lev_unique hn hG hG0 (hjG' t htT) ht⟩
  have hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m := by
    intro i hi
    rw [hfilF i hi]
    have h := level_countL hm hF hF0 (i : 𝕜)
    rw [sum_eq_zero (fun t ht => hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)), add_zero] at h
    exact h.symm
  have hcnt : ∀ j : ℕ, ∑ t ∈ ptsL G n (j : 𝕜), (levL G n (j : 𝕜)).rootMultiplicity t = 2 * n := by
    intro j
    have hc := IsAlgClosed.card_roots_eq_natDegree (p := levL G n (j : 𝕜))
    rw [levL_natDegree hn hG] at hc
    rw [← hc, ptsL, ← Multiset.toFinset_sum_count_eq]
    exact sum_congr rfl fun t _ => (count_roots _).symm
  have hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n := by
    intro j hj
    rw [sum_congr (hfilG j hj) (g := fun t => (((levL G n (j : 𝕜)).rootMultiplicity t : ℕ) : ℚ))
      (fun t ht => by
        have h := (mem_filter.1 ((hfilG j hj).symm ▸ ht)).2
        simp only [heG, h])]
    rw [← Nat.cast_sum, hcnt j]; push_cast; ring
  -- the local values, squared
  have hrr : ∀ t ∈ T, ((rr iF jG eG k ℓ t ^ 2 : ℚ) : 𝕜) =
      c ^ 2 * ((wronL F m).eval t ^ 2 / t ^ (2 * m)) := by
    intro t ht
    have hi := hiF t ht
    have hj := hjG t ht
    have hti := hiF' t ht
    have htj := hjG' t ht
    have hloc : ((dQ ℓ (jG t) : ℚ) : 𝕜) * t ^ m =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) :=
      local_value hm hn hF hG hF0 hk1 hdeg hrig hi hj hti htj
    have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 hti
    have he0 : ((eG t : ℕ) : 𝕜) ≠ 0 := by
      have := he t ht
      exact_mod_cast (show eG t ≠ 0 by omega)
    have hdk : ((dQ k (iF t) : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast dQ_ne_zero _ _
    rw [mem_Icc] at hi hj
    have hq : rr iF jG eG k ℓ t ^ 2 = (dQ ℓ (jG t) / ((eG t : ℚ) * dQ k (iF t))) ^ 2 := by
      rw [rr, div_pow, div_pow, mul_pow, mul_pow, dQ_sq hi.1 hi.2, dQ_sq hj.1 hj.2]
    rw [hq]; push_cast
    have hd : ((dQ ℓ (jG t) : ℚ) : 𝕜) =
        c * (wronL F m).eval t * ((eG t : ℕ) : 𝕜) * ((dQ k (iF t) : ℚ) : 𝕜) / t ^ m := by
      rw [eq_div_iff (pow_ne_zero m ht0)]; exact hloc
    rw [hd]
    field_simp
    ring
  have hUi : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) = c ^ 2 * Sq F m (i : 𝕜) := by
    intro i hi
    have hnd : (levL F m (i : 𝕜)).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro t
      rw [count_roots]
      by_cases ht : t ∈ ptsL F m (i : 𝕜)
      · have h := wronL_rootMultiplicity hm hF hF0 ht
        rw [hW0 t ((mem_marksL_iff hm hF).2 ⟨i, hi, ht⟩)] at h; omega
      · rw [rootMultiplicity_eq_zero (fun h => ht ((mem_ptsL hm hF).2 h))]; omega
    have hSq : Sq F m (i : 𝕜) =
        ∑ t ∈ ptsL F m (i : 𝕜), (wronL F m).eval t ^ 2 / t ^ (2 * m) := by
      rw [Sq, Finset.sum_eq_multiset_sum, ptsL, Multiset.toFinset_val,
        Multiset.dedup_eq_self.2 hnd]
    rw [UU, Rat.cast_sum, hSq, mul_sum, ← hfilF i hi]
    exact sum_congr rfl fun t ht => hrr t (mem_filter.1 ht).1
  obtain ⟨b, a, hQ⟩ := Sq_quad hm hF hF0
  have hUq : ∀ i ∈ Icc 1 k, ((UU T iF jG eG k ℓ i : ℚ) : 𝕜) =
      c ^ 2 * (a + b * (i : 𝕜) + 2 * (m : 𝕜) ^ 3 * (i : 𝕜) ^ 2) := by
    intro i hi; rw [hUi i hi, hQ]
  have h1 : (1 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨le_rfl, hk1⟩
  have h2 : (2 : ℕ) ∈ Icc 1 k := mem_Icc.2 ⟨by norm_num, by omega⟩
  have hkk : k ∈ Icc 1 k := mem_Icc.2 ⟨hk1, le_rfl⟩
  have hU1 := hUq 1 h1
  have hU2 := hUq 2 h2
  have hUk := hUq k hkk
  push_cast at hU1 hU2
  obtain ⟨β, hβdef⟩ : ∃ β : ℚ, β = (((k : ℚ) - 2) * UU T iF jG eG k ℓ 1 + UU T iF jG eG k ℓ k -
      ((k : ℚ) - 1) * UU T iF jG eG k ℓ 2) /
      (2 * (m : ℚ) ^ 3 * ((k : ℚ) - 1) * ((k : ℚ) - 2)) := ⟨_, rfl⟩
  have hk2 : ((k : 𝕜) - 2) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 2 by omega)
  have hk1' : ((k : 𝕜) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show k ≠ 1 by omega)
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hβ : (β : 𝕜) = c ^ 2 := by
    rw [hβdef]; push_cast
    rw [hU1, hU2, hUk]
    field_simp
    ring
  have hβnn : 0 ≤ β := sq_rat_nonneg φ hcR hβ
  have hchord : ∀ i ∈ Icc 1 k, ((k : ℚ) - 1) * UU T iF jG eG k ℓ i =
      ((k : ℚ) - i) * UU T iF jG eG k ℓ 1 + ((i : ℚ) - 1) * UU T iF jG eG k ℓ k -
        2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * ((i : ℚ) - 1) * ((k : ℚ) - i) := by
    intro i hi
    apply Rat.cast_injective (α := 𝕜)
    push_cast
    rw [hUq i hi, hU1, hUk, hβ]
    ring
  have hU := UU_le (by omega) hiF hjG he hcard β hβnn hchord
  exact final_arith hm hl hlk hdeg (pure_bound hk1 (by omega) hiF hjG he hcard hesum hU)

/-- **The strict upper bound** `(ℓ - 1) n < k m` for two-pole data with real leading coefficients,
`4 ≤ ℓ < k`. -/
theorem strict_bound (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 4 ≤ ℓ) (hlk : ℓ < k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (ℓ - 1) * n < k * m := by
  refine lt_of_le_of_ne (upper_bound_of_matching hm hn hF hG hF0 hG0 hmatch) fun hdeg => ?_
  exact no_equality φ hm hn hF hG hF0 hG0 hFr hGr hl hlk
    (marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch) hdeg

end Alg

end JSP773.StrictTwo
