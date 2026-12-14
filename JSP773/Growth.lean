/-
Growth lemma: along infinitely many parameters with `F(τ) = x ≤ y = G(τ)` (naturals), the leading
coefficient ratio of equal-degree `F, G` cannot be a rational below one.
-/
import Mathlib

namespace JSP773.Growth

open Polynomial Finset

/-- Coefficient bound for complex polynomials. -/
lemma norm_eval_le (p : ℂ[X]) (e : ℕ) (he : p.natDegree ≤ e) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ range (e + 1), ‖p.coeff i‖) * (max 1 ‖z‖) ^ e := by
  rw [eval_eq_sum_range' (n := e + 1) (by omega), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖z‖ ^ i ≤ (max 1 ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 ‖z‖) ^ e := pow_le_pow_right₀ (le_max_left _ _) (by simp at hi; omega)

lemma norm_eval_ge (p : ℂ[X]) (hp : 1 ≤ p.natDegree) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree - B * ‖z‖ ^ (p.natDegree - 1) ≤ ‖p.eval z‖ := by
  refine ⟨∑ i ∈ range (p.natDegree - 1 + 1), ‖p.eraseLead.coeff i‖,
    sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
  have hsplit := eraseLead_add_monomial_natDegree_leadingCoeff p
  have hev : p.eval z = p.eraseLead.eval z + p.leadingCoeff * z ^ p.natDegree := by
    have := congrArg (eval z) hsplit
    rw [eval_add, eval_monomial] at this
    exact this.symm
  have hb := norm_eval_le p.eraseLead (p.natDegree - 1) (eraseLead_natDegree_le p) z
  rw [max_eq_right hz] at hb
  have ht : ‖p.leadingCoeff * z ^ p.natDegree‖ ≤ ‖p.eval z‖ + ‖p.eraseLead.eval z‖ := by
    calc _ = ‖p.eval z - p.eraseLead.eval z‖ := by rw [hev]; ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, norm_pow] at ht
  linarith

variable {K : Type*} [Field K]

/-- **Growth lemma.** -/
theorem ratio_ge_one (φ : K →+* ℂ) {F G : K[X]} (hF : 1 ≤ F.natDegree)
    (hdeg : G.natDegree = F.natDegree) {q : ℚ} (hq : (q : K) * F.leadingCoeff = G.leadingCoeff)
    (hinf : {τ : K | ∃ x y : ℕ, F.eval τ = x ∧ G.eval τ = y ∧ x ≤ y}.Infinite) : 1 ≤ q := by
  classical
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  by_contra hlt
  push Not at hlt
  set d := F.natDegree with hd
  set R := G - C (q : K) * F with hR
  have hRdeg : R.natDegree ≤ d - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : d ≤ N := by omega
    rcases hN'.lt_or_eq with h | h
    · simp only [hR, coeff_sub, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · subst h
      simp only [hR, coeff_sub, coeff_C_mul]
      rw [show F.coeff F.natDegree = F.leadingCoeff from rfl, ← hdeg,
        show G.coeff G.natDegree = G.leadingCoeff from rfl, ← hq]
      ring
  set Fc := F.map φ
  set Rc := R.map φ
  have hFcdeg : Fc.natDegree = d := natDegree_map φ
  have hFclc : Fc.leadingCoeff = φ F.leadingCoeff := leadingCoeff_map φ
  have hFc1 : 1 ≤ Fc.natDegree := hFcdeg ▸ hF
  have hlc0 : 0 < ‖Fc.leadingCoeff‖ := by
    rw [norm_pos_iff, hFclc, _root_.map_ne_zero]
    exact leadingCoeff_ne_zero.mpr hF0
  obtain ⟨BF, hBF0, hBF⟩ := norm_eval_ge Fc hFc1
  set BR := ∑ i ∈ range (d - 1 + 1), ‖Rc.coeff i‖
  have hBR0 : 0 ≤ BR := sum_nonneg fun _ _ => norm_nonneg _
  have hBR := norm_eval_le Rc (d - 1) ((natDegree_map_le).trans hRdeg)
  set BU := ∑ i ∈ range (d + 1), ‖Fc.coeff i‖
  have hBU := norm_eval_le Fc d hFcdeg.le
  set c := 1 - (q : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; have : (q : ℝ) < 1 := by exact_mod_cast hlt
                         linarith
  set M : ℝ := max 1 ((c * BF + BR) / (c * ‖Fc.leadingCoeff‖))
  set X₀ : ℕ := ⌈BU * M ^ d⌉₊
  apply hinf
  refine (Set.Finite.biUnion (Set.finite_Iic X₀)
    (t := fun x : ℕ => {τ : K | F.eval τ = x}) fun x _ => ?_).subset ?_
  · have h0 : F - C (x : K) ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
    refine ((F - C (x : K)).roots.toFinset.finite_toSet).subset fun τ hτ => ?_
    simp only [Set.mem_ofPred_eq] at hτ
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0]
    simp [hτ]
  · rintro τ ⟨x, y, hx, hy, hxy⟩
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq]
    refine ⟨x, ?_, hx⟩
    set z := φ τ
    have hFz : Fc.eval z = (x : ℂ) := by
      simp only [Fc, z, eval_map, eval₂_at_apply, hx, map_natCast]
    have hRz : Rc.eval z = (y : ℂ) - (q : ℂ) * x := by
      simp only [Rc, z, eval_map, eval₂_at_apply, hR, eval_sub, eval_mul, eval_C, hx, hy,
        map_sub, map_mul, map_natCast, map_ratCast]
    have hxF : (x : ℝ) = ‖Fc.eval z‖ := by rw [hFz]; simp
    have hlow : c * x ≤ ‖Rc.eval z‖ := by
      rw [hRz]
      have hre : ((y : ℂ) - (q : ℂ) * x) = (((y : ℝ) - q * x : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
      have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      rw [hc]; refine le_trans ?_ (le_abs_self _); nlinarith
    have hzM : ‖z‖ ≤ M := by
      by_cases hz : 1 ≤ ‖z‖
      · have h1 := hBF z hz
        have h2 := hBR z
        rw [max_eq_right hz] at h2
        rw [hFcdeg] at h1
        have hpos : 0 < ‖z‖ ^ (d - 1) := by positivity
        have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow] at h1
        have key : (c * ‖Fc.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) ≤
            (c * BF + BR) * ‖z‖ ^ (d - 1) := by nlinarith
        have := le_of_mul_le_mul_right key hpos
        refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ (by positivity)]; linarith
      · push Not at hz; exact le_trans hz.le (le_max_left _ _)
    have hxb : (x : ℝ) ≤ BU * M ^ d := by
      rw [hxF]
      refine (hBU z).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => norm_nonneg _))
      exact pow_le_pow_left₀ (by positivity) (max_le (le_max_left _ _) hzM) _
    have := Nat.le_ceil (BU * M ^ d)
    exact_mod_cast hxb.trans this

end JSP773.Growth
