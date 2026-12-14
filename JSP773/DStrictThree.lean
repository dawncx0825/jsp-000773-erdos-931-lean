import JSP773.DUnAssembly32

/-! Strict version of the weighted argument of DStrictTwo.
The new ingredient is the strict chord at level 2. Retain the previous library API. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Polynomial Finset
namespace JSP773.StrictTwo

section Pure
variable {ι : Type*} {T : Finset ι} {iF jG eG : ι → ℕ} {k ℓ : ℕ}

theorem pure_bound_lt {m n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hi : ∀ t ∈ T, iF t ∈ Icc 1 k) (hj : ∀ t ∈ T, jG t ∈ Icc 1 ℓ) (he : ∀ t ∈ T, 1 ≤ eG t)
    (hcard : ∀ i ∈ Icc 1 k, (T.filter fun t => iF t = i).card = 2 * m)
    (hesum : ∀ j ∈ Icc 1 ℓ, ∑ t ∈ T with jG t = j, (eG t : ℚ) = 2 * n)
    (hU : ∀ i ∈ Icc 1 k, UU T iF jG eG k ℓ i ≤ 2 * m * RR k ℓ ^ 2)
    (hk2 : 2 ≤ k) (hu2 : UU T iF jG eG k ℓ 2 < 2 * m * RR k ℓ ^ 2) :
    (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by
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
  have hge : ∑ i ∈ Icc 1 k, Wv i * (4 * m) < ∑ i ∈ Icc 1 k, Wv i * (6 * m - UU T iF jG eG k ℓ i / R ^ 2) := by
    refine sum_lt_sum ?_ ⟨2, mem_Icc.mpr ⟨by decide, hk2⟩, ?_⟩
    swap
    · have h2 : UU T iF jG eG k ℓ 2 / R ^ 2 < 2 * m :=
        (div_lt_iff₀ (by positivity)).2 hu2
      refine mul_lt_mul_of_pos_left ?_ (show 0 < Wv 2 from div_pos hkf (fct_pos _ _))
      linarith
    intro i hi'
    refine mul_le_mul_of_nonneg_left ?_ (hWv i)
    have h2 : UU T iF jG eG k ℓ i / R ^ 2 ≤ 2 * m :=
      (div_le_iff₀ (by positivity)).2 (hU i hi')
    linarith
  have hW2 : ∑ i ∈ Icc 1 k, Wv i * (4 * m) = 4 * m * 2 ^ (k - 1) := by
    rw [← sum_mul, sum_binom k hk]; ring
  have := sum_le_sum key
  linarith

end Pure
section Alg
variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]
open JSP773.LCount JSP773.TraceQ

lemma final_arith_lt {m n k ℓ : ℕ} (hm : 1 ≤ m) (hl : 3 ≤ ℓ) (hlk : ℓ < k)
    (hdeg : (ℓ - 1) * n = k * m) (h : (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1)) : False := by
  have h' : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by exact_mod_cast h
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = L + 2 + d := ⟨k - L - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hdeg h'
  rw [show L + 2 + d - 1 = L + (d + 1) by omega, pow_add] at h'
  have hpos : 0 < 2 ^ L := by positivity
  have h2 : m * 2 ^ (d + 1) < n := by
    have : 2 ^ L * (m * 2 ^ (d + 1)) < 2 ^ L * n := by
      calc 2 ^ L * (m * 2 ^ (d + 1)) = m * (2 ^ L * 2 ^ (d + 1)) := by ring
        _ < n * 2 ^ L := h'
        _ = 2 ^ L * n := by ring
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  have hd : d + 2 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self
  have h3 : L * (m * 2 ^ (d + 1)) < (L + 2 + d) * m := by
    rw [← hdeg]; exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
  have h4 : L * m * (d + 2) ≤ L * (m * 2 ^ (d + 1)) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hd
  have h5 : 2 * m * d ≤ L * m * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right m (by omega))
  nlinarith [Nat.mul_le_mul_right d hm, Nat.mul_le_mul_left m (show 2 ≤ L by omega)]

theorem no_equality_of_three (φ : 𝕜 →+* ℂ) {F G : 𝕜[X]} {m n k ℓ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hFr : (φ F.leadingCoeff).im = 0) (hGr : (φ G.leadingCoeff).im = 0)
    (hl : 3 ≤ ℓ) (hlk : ℓ < k)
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
  have hc0 : c ≠ 0 := by
    intro hc
    have hne : (∏ j ∈ Icc 1 ℓ, levL G n (j : 𝕜)) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ => levL_ne_zero hn hG _
    exact hne (by rw [hrig, hc, map_zero, zero_mul])
  have hbpos : 0 < β := lt_of_le_of_ne hβnn (by
    intro h; exact (pow_ne_zero 2 hc0) (by rw [← hβ, ← h, Rat.cast_zero]))
  have hstrict : UU T iF jG eG k ℓ 2 < 2 * m * RR k ℓ ^ 2 := by
    have hkq : (3 : ℚ) < k := by exact_mod_cast (show 3 < k by omega)
    have hx := hchord 2 h2
    push_cast at hx
    have hp : 0 < 2 * (m : ℚ) ^ 3 * β * ((k : ℚ) - 1) * (2 - 1) * ((k : ℚ) - 2) := by
      have hm' : (0 : ℚ) < m := by exact_mod_cast hm
      have hk' : (0 : ℚ) < k - 1 := by linarith
      have hk'' : (0 : ℚ) < k - 2 := by linarith
      positivity
    apply lt_of_mul_lt_mul_left _ (show (0 : ℚ) ≤ k - 1 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (hU 1 h1) (show (0 : ℚ) ≤ k - 2 by linarith), hU k hkk]
  exact final_arith_lt hm hl hlk hdeg
    (pure_bound_lt hk1 (by omega) hiF hjG he hcard hesum hU (by omega) hstrict)

end Alg
end JSP773.StrictTwo

namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded.Four JSP773.LCount
theorem TwoPoleData.strict_bound_of_three {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hlk : ℓ < k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m := by
  classical
  have hn := le_trans D.m_pos D.m_le
  refine lt_of_le_of_ne (upper_bound_of_matching D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching) ?_
  exact StrictTwo.no_equality_of_three cxHom D.m_pos hn D.degF D.degG D.F0 D.G0
    (im_leadingCoeff_eq_zero D.realF) (im_leadingCoeff_eq_zero D.realG) hl hlk
    (marksL_eq_of_matching D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching)

theorem halves_of_32_three {k : ℕ} (hk : 197 ≤ k) :
    IsEmpty (OnePoleData k 3) ∧ IsEmpty (TwoPoleData k 3) :=
  ⟨isEmpty_onePoleData_of_32_three hk, isEmpty_twoPoleData_of_32_three_of hk
    (fun D => D.strict_bound_of_three (by decide) (by omega))⟩
end JSP773
