import JSP773.Glue.TwoRat

/-! # Two conjugate poles: non-real ⇒ finitely many values; real ⇒ `TwoPoleData` -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

namespace TwoConj

open OAI.NumberTheory.Transcendence

/-- The embedding `K → ℂ` underlying `cx`. -/
noncomputable def ψ : K →+* ℂ := (algebraMap qbar ℂ).comp (toQbar : K →+* qbar)

theorem ψ_eq_cx (z : K) : ψ z = cx z := rfl

theorem ψ_rat (r : ℚ) : ψ (algebraMap ℚ K r) = (r : ℂ) := by simp

theorem ψ_inj : Function.Injective ψ := ψ.injective

/-! ## Algebra over `ℚ` -/

theorem no_common_root (f : RatFunc K) {τ : K} (h : f.denom.eval τ = 0) : f.num.eval τ ≠ 0 := by
  intro h0
  obtain ⟨u, v, huv⟩ := f.isCoprime_num_denom
  have := congrArg (eval τ) huv
  simp [h, h0] at this

theorem exists_pow_of_roots {D0 μ : ℚ[X]} (hD : D0.Monic) (hμ : Irreducible μ) (hμm : μ.Monic)
    (hroots : ∀ r : K, (D0.map (algebraMap ℚ K)).eval r = 0 →
      (μ.map (algebraMap ℚ K)).eval r = 0) :
    ∃ a : ℕ, D0 = μ ^ a := by
  obtain ⟨a, c, hc, hDc⟩ := WfDvdMonoid.max_power_factor hD.ne_zero hμ
  refine ⟨a, ?_⟩
  have hcm : c.Monic := by
    have : (μ ^ a * c).Monic := hDc ▸ hD
    exact (hμm.pow a).of_mul_monic_left this
  have hc0 : c.natDegree = 0 := by
    by_contra h
    have hdeg : (c.map (algebraMap ℚ K)).degree ≠ 0 := by
      rw [degree_map]; intro h0; exact h (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    have hr' : (c.map (algebraMap ℚ K)).eval r = 0 := hr
    have h1 : (D0.map (algebraMap ℚ K)).eval r = 0 := by
      rw [hDc, Polynomial.map_mul, eval_mul, hr', mul_zero]
    have h2 := hroots r h1
    rcases EuclideanDomain.dvd_or_coprime μ c hμ with h | h
    · exact hc h
    · obtain ⟨u, v, huv⟩ := h
      have := congrArg (fun P : ℚ[X] => (P.map (algebraMap ℚ K)).eval r) huv
      simp [h2, hr'] at this
  rw [hDc, (Polynomial.Monic.natDegree_eq_zero hcm).mp hc0, mul_one]

theorem sqfree_aux {P S : K[X]} {a : K} (hP : Squarefree P) (h : P = (X - C a) * S) :
    S.eval a ≠ 0 := by
  intro h0
  obtain ⟨S', hS'⟩ := dvd_iff_isRoot.mpr h0
  have : (X - C a) * (X - C a) ∣ P := ⟨S', by rw [h, hS']; ring⟩
  exact not_isUnit_X_sub_C a (hP _ this)

theorem minpoly_split {p q : K} (hp : p ∉ ratPts) {D0 : ℚ[X]}
    (hpD : (D0.map (algebraMap ℚ K)).eval p = 0)
    (hroots : ∀ r : K, (D0.map (algebraMap ℚ K)).eval r = 0 → r = p ∨ r = q) :
    (minpoly ℚ p).map (algebraMap ℚ K) = (X - C p) * (X - C q) := by
  have hint : IsIntegral ℚ p := Algebra.IsIntegral.isIntegral p
  set μ := minpoly ℚ p with hμdef
  have hirr : Irreducible μ := minpoly.irreducible hint
  have hdvd : μ ∣ D0 := minpoly.dvd ℚ p (by rw [aeval_def, eval₂_eq_eval_map]; exact hpD)
  have hμroots : ∀ r : K, (μ.map (algebraMap ℚ K)).eval r = 0 → r = p ∨ r = q := by
    intro r hr
    obtain ⟨e, he⟩ := hdvd
    exact hroots r (by rw [he, Polynomial.map_mul, eval_mul, hr, zero_mul])
  have hsq : Squarefree (μ.map (algebraMap ℚ K)) := (hirr.separable.map).squarefree
  have hmon : (μ.map (algebraMap ℚ K)).Monic := (minpoly.monic hint).map _
  have hpμ : (μ.map (algebraMap ℚ K)).eval p = 0 := by
    rw [eval_map, ← aeval_def]; exact minpoly.aeval ℚ p
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hpμ
  have hdeg2 : 2 ≤ μ.natDegree := by
    by_contra hlt
    have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hint
    have h1 : μ.natDegree = 1 := by omega
    have h1' : μ.degree = 1 := by
      rw [degree_eq_natDegree hirr.ne_zero, h1]; rfl
    exact hp (minpoly.mem_range_of_degree_eq_one ℚ p h1')
  have hR0 : R ≠ 0 := by
    rintro rfl; rw [mul_zero] at hR; exact hmon.ne_zero hR
  have hRdeg : R.natDegree + 1 = μ.natDegree := by
    have := congrArg natDegree hR
    rw [natDegree_map, natDegree_mul (X_sub_C_ne_zero p) hR0, natDegree_X_sub_C] at this
    omega
  have hRp : R.eval p ≠ 0 := sqfree_aux hsq hR
  have hRd : R.degree ≠ 0 := by
    intro h0; have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root R hRd
  have hrq : r = q := by
    rcases hμroots r (by rw [hR, eval_mul, hr.eq_zero, mul_zero]) with h | h
    · subst h; exact absurd hr hRp
    · exact h
  subst hrq
  obtain ⟨R', hR'⟩ := dvd_iff_isRoot.mpr hr
  have hR'q : R'.eval r ≠ 0 := by
    have h2 : μ.map (algebraMap ℚ K) = (X - C r) * ((X - C p) * R') := by rw [hR, hR']; ring
    have := sqfree_aux hsq h2
    rw [eval_mul] at this
    exact right_ne_zero_of_mul this
  have hR'p : R'.eval p ≠ 0 := by
    rw [hR', eval_mul] at hRp; exact right_ne_zero_of_mul hRp
  have hR'd : R'.natDegree = 0 := by
    by_contra h
    have hd : R'.degree ≠ 0 := fun h0 => h (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    obtain ⟨r', hr'⟩ := IsAlgClosed.exists_root R' hd
    rcases hμroots r' (by rw [hR, hR', eval_mul, eval_mul, hr'.eq_zero, mul_zero, mul_zero])
      with h | h
    · subst h; exact hR'p hr'
    · subst h; exact hR'q hr'
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hR'd
  have hlc := hmon
  rw [hR, hR', ← hc, Monic, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X_sub_C,
    leadingCoeff_X_sub_C, leadingCoeff_C, one_mul, one_mul] at hlc
  rw [hR, hR', ← hc, hlc, map_one, mul_one]

/-! ## Analysis -/

theorem away_lin (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, ε ≤ ‖(r : ℂ) - z‖ → c * (1 + |r|) ≤ ‖(r : ℂ) - z‖ := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hc0 : 0 < min (1/2) (ε / (2 * ‖z‖ + 2)) := lt_min (by norm_num) (by positivity)
  have hc1 : min (1/2) (ε / (2 * ‖z‖ + 2)) ≤ 1/2 := min_le_left _ _
  have hc2 : min (1/2) (ε / (2 * ‖z‖ + 2)) ≤ ε / (2 * ‖z‖ + 2) := min_le_right _ _
  refine ⟨min (1/2) (ε / (2 * ‖z‖ + 2)), hc0, ?_⟩
  generalize min (1/2) (ε / (2 * ‖z‖ + 2)) = c at hc0 hc1 hc2
  intro r hr
  have hr0 : 0 ≤ |r| := abs_nonneg r
  by_cases h : 2 * ‖z‖ + 1 ≤ |r|
  · have h1 : |r| - ‖z‖ ≤ ‖(r : ℂ) - z‖ := by
      have := norm_sub_norm_le (r : ℂ) z
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have := mul_le_mul_of_nonneg_right hc1 (by linarith : 0 ≤ 1 + |r|)
    linarith
  · push Not at h
    have h2 : c * (1 + |r|) ≤ ε / (2 * ‖z‖ + 2) * (2 * ‖z‖ + 2) :=
      mul_le_mul hc2 (by linarith) (by linarith) (by positivity)
    have h3 : ε / (2 * ‖z‖ + 2) * (2 * ‖z‖ + 2) = ε := by field_simp
    linarith

theorem poly_bound (P : ℂ[X]) {n : ℕ} (hP : P.natDegree ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ‖P.eval (r : ℂ)‖ ≤ C * (1 + |r|) ^ n := by
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖P.coeff i‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro r
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : |r| ^ i ≤ (1 + |r|) ^ i := pow_le_pow_left₀ (abs_nonneg r) (by linarith) i
  have h2 : (1 + |r|) ^ i ≤ (1 + |r|) ^ n :=
    pow_le_pow_right₀ (by linarith [abs_nonneg r]) hi'
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)

theorem away_bound (P : ℂ[X]) {a : ℕ} (hP : P.natDegree ≤ 2 * a) (z w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ r : ℝ, ε ≤ ‖(r : ℂ) - z‖ → ε ≤ ‖(r : ℂ) - w‖ →
      ‖P.eval (r : ℂ)‖ ≤ B * ‖(((r : ℂ) - z) * ((r : ℂ) - w)) ^ a‖ := by
  obtain ⟨c1, hc1, h1⟩ := away_lin z hε
  obtain ⟨c2, hc2, h2⟩ := away_lin w hε
  obtain ⟨C, hC, h3⟩ := poly_bound P hP
  refine ⟨C / (c1 * c2) ^ a, fun r hz hw => ?_⟩
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have h4 : (c1 * c2) ^ a * ((1 + |r|) ^ (2 * a)) ≤ ‖(((r : ℂ) - z) * ((r : ℂ) - w)) ^ a‖ := by
    rw [norm_pow, norm_mul, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have := mul_le_mul (h1 r hz) (h2 r hw) (by positivity) (norm_nonneg _)
    calc c1 * c2 * (1 + |r|) ^ 2 = c1 * (1 + |r|) * (c2 * (1 + |r|)) := by ring
      _ ≤ _ := this
  calc ‖P.eval (r : ℂ)‖ ≤ C * (1 + |r|) ^ (2 * a) := h3 r
    _ = C / (c1 * c2) ^ a * ((c1 * c2) ^ a * (1 + |r|) ^ (2 * a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem eval_ψ (P : K[X]) (r : ℚ) :
    (P.map ψ).eval (((r : ℝ) : ℂ)) = ψ (P.eval (algebraMap ℚ K r)) := by
  rw [← eval_map_apply, ψ_rat]; simp

theorem num_eq {f : RatFunc K} {p q : K} {a : ℕ} (hden : f.denom = ((X - C p) * (X - C q)) ^ a)
    {r : ℚ} {x : ℕ} (hnp : ¬ IsPole f (algebraMap ℚ K r)) (hv : val f (algebraMap ℚ K r) = x) :
    (f.num.map ψ).eval (((r : ℝ) : ℂ)) =
      (x : ℂ) * ((((r : ℝ) : ℂ) - ψ p) * (((r : ℝ) : ℂ) - ψ q)) ^ a := by
  have h1 : f.num.eval (algebraMap ℚ K r) = x * f.denom.eval (algebraMap ℚ K r) :=
    (div_eq_iff hnp).mp hv
  rw [eval_ψ, h1, hden]
  simp

theorem val_bound {f : RatFunc K} {p q : K} {a : ℕ} (hden : f.denom = ((X - C p) * (X - C q)) ^ a)
    (hreg : RegInf f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (r : ℚ) (x : ℕ), ε ≤ ‖((r : ℝ) : ℂ) - ψ p‖ → ε ≤ ‖((r : ℝ) : ℂ) - ψ q‖ →
      ¬ IsPole f (algebraMap ℚ K r) → val f (algebraMap ℚ K r) = x → (x : ℝ) ≤ B := by
  have hdeg : (f.num.map ψ).natDegree ≤ 2 * a := by
    refine natDegree_map_le.trans (hreg.trans ?_)
    rw [hden, natDegree_pow, natDegree_mul (X_sub_C_ne_zero p) (X_sub_C_ne_zero q),
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  obtain ⟨B, hB⟩ := away_bound (f.num.map ψ) hdeg (ψ p) (ψ q) hε
  refine ⟨B, fun r x hp hq hnp hv => ?_⟩
  have h1 := hB r hp hq
  rw [num_eq hden hnp hv, norm_mul, Complex.norm_natCast] at h1
  have hpos : 0 < ‖((((r : ℝ) : ℂ) - ψ p) * (((r : ℝ) : ℂ) - ψ q)) ^ a‖ := by
    rw [norm_pow, norm_mul]
    exact pow_pos (mul_pos (hε.trans_le hp) (hε.trans_le hq)) a
  exact le_of_mul_le_mul_right h1 hpos

theorem near_excl (A B M : ℂ[X]) {d : ℕ} (hd : 0 < d) (z : ℝ) (hM : M.eval (z : ℂ) = 0)
    (hA : A.eval (z : ℂ) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, ‖A.eval (r : ℂ)‖ ≤ ‖B.eval (r : ℂ)‖ * ‖M.eval (r : ℂ)‖ ^ d →
      ε ≤ ‖(r : ℂ) - z‖ := by
  set h : ℝ → ℝ := fun r => ‖A.eval (r : ℂ)‖ - ‖B.eval (r : ℂ)‖ * ‖M.eval (r : ℂ)‖ ^ d with hh
  have hcont : Continuous h := by
    have hA' := (A.continuous.comp Complex.continuous_ofReal).norm
    have hB' := (B.continuous.comp Complex.continuous_ofReal).norm
    have hM' := (M.continuous.comp Complex.continuous_ofReal).norm
    exact hA'.sub (hB'.mul (hM'.pow d))
  have hpos : 0 < h z := by
    simp only [hh, hM, norm_zero, zero_pow hd.ne', mul_zero, sub_zero]
    exact norm_pos_iff.mpr hA
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.continuousAt (x := z)).eventually (lt_mem_nhds hpos))
  refine ⟨ε, hε, fun r hr => ?_⟩
  by_contra hlt
  push Not at hlt
  have hdist : dist r z < ε := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq] at hlt
  have := hball hdist
  simp only [hh] at this
  linarith

/-! ## Non-constancy -/

theorem no_pole_absurd {k ℓ : ℕ} {f g : RatFunc K} (hℓ : 2 ≤ ℓ) (hf : ∀ τ, ¬ IsPole f τ)
    (hreg : RegInf f) {τ0 : K} (hg : IsPole g τ0)
    (hm : ∀ τ, ¬ IsPole g τ → (Marked k f τ ↔ Marked ℓ g τ)) : False := by
  have hfd : f.denom.natDegree = 0 := by
    by_contra h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f.denom
      (fun h0 => h (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
    exact hf r hr
  have hfn : f.num.natDegree = 0 := by
    have : f.num.natDegree ≤ f.denom.natDegree := hreg
    omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hfn
  obtain ⟨d, hd⟩ := natDegree_eq_zero.mp hfd
  have hconst : ∀ τ, Marked k f τ ↔ Marked k f 0 := by
    intro τ
    simp only [Marked, IsPole, val, ← hc, ← hd, eval_C]
  have hgd0 : g.denom ≠ 0 := g.monic_denom.ne_zero
  by_cases h0 : Marked k f 0
  · have hall : ∀ τ,
        (g.denom * ∏ j ∈ Finset.Icc 1 ℓ, (g.num + C (j : K) * g.denom)).eval τ = 0 := by
      intro τ
      by_cases hp : IsPole g τ
      · rw [eval_mul, hp, zero_mul]
      · obtain ⟨-, j, hj, hv⟩ := (hm τ hp).mp ((hconst τ).mpr h0)
        rw [eval_mul, eval_prod]
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ?_)
        have : g.num.eval τ = -(j : K) * g.denom.eval τ := by
          rw [val, div_eq_iff hp] at hv; exact hv
        simp [this]
    have hz : g.denom * ∏ j ∈ Finset.Icc 1 ℓ, (g.num + C (j : K) * g.denom) = 0 :=
      Polynomial.funext (by simpa using hall)
    rcases mul_eq_zero.mp hz with h | h
    · exact hgd0 h
    · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
      have : g.num.eval τ0 = 0 := by
        have := congrArg (eval τ0) hj
        simpa [show g.denom.eval τ0 = 0 from hg] using this
      exact no_common_root g hg this
  · have hnoroot : ∀ j ∈ Finset.Icc 1 ℓ, ∀ τ, (g.num + C (j : K) * g.denom).eval τ ≠ 0 := by
      intro j hj τ hτ
      rw [eval_add, eval_mul, eval_C] at hτ
      by_cases hp : IsPole g τ
      · have hp' : g.denom.eval τ = 0 := hp
        rw [hp', mul_zero, add_zero] at hτ
        exact no_common_root g hp hτ
      · apply h0
        refine (hconst τ).mp ((hm τ hp).mpr ⟨hp, j, hj, ?_⟩)
        rw [val, div_eq_iff hp]; linear_combination hτ
    have hconstj : ∀ j ∈ Finset.Icc 1 ℓ, ∃ c : K, g.num + C (j : K) * g.denom = C c := by
      intro j hj
      have : (g.num + C (j : K) * g.denom).natDegree = 0 := by
        by_contra h
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (g.num + C (j : K) * g.denom)
          (fun h0 => h (natDegree_eq_zero_iff_degree_le_zero.mpr h0.le))
        exact hnoroot j hj r hr
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp this
      exact ⟨c, hc.symm⟩
    obtain ⟨c1, h1⟩ := hconstj 1 (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)
    obtain ⟨c2, h2⟩ := hconstj 2 (Finset.mem_Icc.mpr ⟨by omega, hℓ⟩)
    have hgd : g.denom = C (c2 - c1) := by
      rw [C_sub, ← h1, ← h2]; simp only [Nat.cast_one, Nat.cast_ofNat, map_one]
      have : (C (2 : K) : K[X]) = 2 := rfl
      rw [this]; ring
    have hev : g.denom.eval τ0 = 0 := hg
    rw [hgd, eval_C] at hev
    rw [hev, C_0] at hgd
    exact hgd0 hgd

/-! ## Real elements -/

/-- Elements of `K` that are real under `cx`. -/
noncomputable def realK : Subfield K := (Complex.ofRealHom.fieldRange).comap ψ

theorem mem_realK {z : K} : z ∈ realK ↔ (cx z).im = 0 := by
  change (∃ r : ℝ, (r : ℂ) = ψ z) ↔ (ψ z).im = 0
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr]; exact Complex.ofReal_im r
  · intro h
    exact ⟨(ψ z).re, Complex.ext rfl (by simpa using h.symm)⟩

theorem rat_mem_realK {z : K} (hz : z ∈ ratPts) : z ∈ realK := by
  obtain ⟨r, rfl⟩ := hz
  rw [mem_realK, ← ψ_eq_cx, ψ_rat]; simp

/-- Polynomials with real coefficients. -/
noncomputable def realPoly : Subring K[X] where
  carrier := {P | ∀ i, P.coeff i ∈ realK}
  mul_mem' := fun ha hb i => by
    rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (ha _) (hb _)
  one_mem' := fun i => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  add_mem' := fun ha hb i => by rw [coeff_add]; exact add_mem (ha _) (hb _)
  zero_mem' := fun i => by rw [coeff_zero]; exact zero_mem _
  neg_mem' := fun ha i => by rw [coeff_neg]; exact neg_mem (ha _)

theorem C_mem {z : K} (hz : z ∈ realK) : C z ∈ realPoly := fun i => by
  rw [coeff_C]; split_ifs; exacts [hz, zero_mem _]

theorem X_mem : (X : K[X]) ∈ realPoly := fun i => by
  rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]

theorem isReal_of_mem {P : K[X]} (h : P ∈ realPoly) : IsRealPoly P := fun i => mem_realK.mp (h i)

/-! ## The change of coordinate `τ = (t - p)/(t - q)` -/

/-- `(τ - 1)^n P((qτ - p)/(τ - 1))` as a polynomial in `τ`. -/
noncomputable def tw (n : ℕ) (p q : K) (P : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * (C q * X - C p) ^ i * (X - 1) ^ (n - i)

variable {n : ℕ} {p q : K} {P : K[X]}

theorem tw_real (hP : ∀ i, P.coeff i ∈ realK) (hp : p ∈ realK) (hq : q ∈ realK) :
    tw n p q P ∈ realPoly :=
  sum_mem fun i _ => mul_mem (mul_mem (C_mem (hP i))
    (pow_mem (sub_mem (mul_mem (C_mem hq) X_mem) (C_mem hp)) _))
    (pow_mem (sub_mem X_mem (one_mem _)) _)

theorem tw_eval (hP : P.natDegree ≤ n) {τ : K} (hτ : τ ≠ 1) :
    (tw n p q P).eval τ = (τ - 1) ^ n * P.eval ((q * τ - p) / (τ - 1)) := by
  have h1 : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ
  rw [tw, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, Nat.add_sub_cancel_left,
    div_pow, pow_add]
  field_simp

theorem tw_eval_one : (tw n p q P).eval 1 = P.coeff n * (q - p) ^ n := by
  rw [tw, eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

theorem tw_eval_zero (hP : P.natDegree ≤ n) :
    (tw n p q P).eval 0 = (-1) ^ n * P.eval p := by
  rw [tw, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, Nat.add_sub_cancel_left,
    pow_add, mul_zero, zero_sub]
  rw [neg_pow p i]; ring

theorem tw_natDegree_le : (tw n p q P).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hA : (C q * X - C p).natDegree ≤ 1 := by compute_degree
  have hB : (X - 1 : K[X]).natDegree ≤ 1 := by compute_degree
  refine (natDegree_mul_le).trans ?_
  have h1 := (natDegree_C_mul_le (P.coeff i) ((C q * X - C p) ^ i)).trans
    (natDegree_pow_le_of_le i hA)
  have h2 := natDegree_pow_le_of_le (n - i) hB
  omega

theorem tw_coeff (hP : P.natDegree ≤ n) : (tw n p q P).coeff n = P.eval q := by
  rw [tw, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
  have hA : (C q * X - C p).natDegree ≤ 1 := by compute_degree
  have hB : (X - 1 : K[X]).natDegree ≤ 1 := by compute_degree
  have hA' := coeff_pow_of_natDegree_le (m := i) hA
  have hB' := coeff_pow_of_natDegree_le (m := j) hB
  rw [mul_one] at hA' hB'
  have hAd : ((C q * X - C p) ^ i).natDegree ≤ i := by
    simpa using natDegree_pow_le_of_le i hA
  have hBd : ((X - 1 : K[X]) ^ j).natDegree ≤ j := by
    simpa using natDegree_pow_le_of_le j hB
  rw [Nat.add_sub_cancel_left, mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hAd hBd,
    hA', hB']
  simp [coeff_X, coeff_one]

theorem fdata {f : RatFunc K} {a : ℕ} (hpq : p ≠ q) (ha : 1 ≤ a)
    (hden : f.denom = ((X - C p) * (X - C q)) ^ a) (hreg : RegInf f)
    (hrat : ∀ i, f.num.coeff i ∈ realK) (hp : p ∈ realK) (hq : q ∈ realK) :
    ∃ F : K[X], IsRealPoly F ∧ F.eval 0 ≠ 0 ∧ F.natDegree = 2 * a ∧ F.eval 1 = valInf f ∧
      ∀ τ : K, τ ≠ 0 → τ ≠ 1 → ¬ IsPole f ((q * τ - p) / (τ - 1)) ∧
        F.eval τ = val f ((q * τ - p) / (τ - 1)) * τ ^ a := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hdenN : f.denom.natDegree = 2 * a := by
    rw [hden, natDegree_pow, natDegree_mul (X_sub_C_ne_zero p) (X_sub_C_ne_zero q),
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  have hnumN : f.num.natDegree ≤ 2 * a := hdenN ▸ hreg
  have ha0 : a ≠ 0 := by omega
  have hpoleP : f.denom.eval p = 0 := by rw [hden]; simp [zero_pow ha0]
  have hpoleQ : f.denom.eval q = 0 := by rw [hden]; simp [zero_pow ha0]
  have hinv : ((q - p) ^ (2 * a))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hd)
  refine ⟨C (((q - p) ^ (2 * a))⁻¹) * tw (2 * a) p q f.num, ?_, ?_, ?_, ?_, ?_⟩
  · exact isReal_of_mem (mul_mem (C_mem (inv_mem (pow_mem (sub_mem hq hp) _)))
      (tw_real hrat hp hq))
  · rw [eval_mul, eval_C, tw_eval_zero hnumN]
    exact mul_ne_zero hinv (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (no_common_root f hpoleP))
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_C_mul_le _ _).trans tw_natDegree_le
    · rw [coeff_C_mul, tw_coeff hnumN]
      exact mul_ne_zero hinv (no_common_root f hpoleQ)
  · rw [eval_mul, eval_C, tw_eval_one, valInf, hdenN, f.monic_denom.leadingCoeff, div_one]
    field_simp
  · intro τ h0 h1
    have hu : τ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hM : ((q * τ - p) / (τ - 1) - p) * ((q * τ - p) / (τ - 1) - q) =
        τ * (q - p) ^ 2 / (τ - 1) ^ 2 := by
      field_simp; ring
    have hdt : f.denom.eval ((q * τ - p) / (τ - 1)) =
        τ ^ a * ((q - p) ^ (2 * a)) / (τ - 1) ^ (2 * a) := by
      rw [hden]
      simp only [eval_pow, eval_mul, eval_sub, eval_X, eval_C]
      rw [hM, div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hnp : f.denom.eval ((q * τ - p) / (τ - 1)) ≠ 0 := by
      rw [hdt]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hd)) (pow_ne_zero _ hu)
    refine ⟨hnp, ?_⟩
    rw [eval_mul, eval_C, tw_eval hnumN h1, val, hdt]
    field_simp

/-! ## Assembly -/

theorem denoms {f g : RatFunc K} (hf : IsRat f) (hg : IsRat g) {p q : K}
    (hP : poles f g = {p, q}) (hp : p ∉ ratPts) :
    ∃ a b : ℕ, f.denom = ((X - C p) * (X - C q)) ^ a ∧ g.denom = ((X - C p) * (X - C q)) ^ b ∧
      p + q ∈ ratPts := by
  obtain ⟨fd0, hfd0⟩ : ∃ d0 : ℚ[X], d0.map (algebraMap ℚ K) = f.denom :=
    (lifts_iff_coeff_lifts _).mpr hf.2
  obtain ⟨gd0, hgd0⟩ : ∃ d0 : ℚ[X], d0.map (algebraMap ℚ K) = g.denom :=
    (lifts_iff_coeff_lifts _).mpr hg.2
  have hmem : ∀ τ, (IsPole f τ ∨ IsPole g τ) ↔ τ = p ∨ τ = q := fun τ => by
    have := Set.ext_iff.mp hP τ
    simpa [poles] using this
  have hfroots : ∀ r, (fd0.map (algebraMap ℚ K)).eval r = 0 → r = p ∨ r = q := by
    intro r hr; rw [hfd0] at hr
    exact (hmem r).mp (Or.inl hr)
  have hgroots : ∀ r, (gd0.map (algebraMap ℚ K)).eval r = 0 → r = p ∨ r = q := by
    intro r hr; rw [hgd0] at hr
    exact (hmem r).mp (Or.inr hr)
  have hsplit : (minpoly ℚ p).map (algebraMap ℚ K) = (X - C p) * (X - C q) := by
    rcases (hmem p).mpr (Or.inl rfl) with h | h
    · exact minpoly_split hp (by rw [hfd0]; exact h) hfroots
    · exact minpoly_split hp (by rw [hgd0]; exact h) hgroots
  have hint : IsIntegral ℚ p := Algebra.IsIntegral.isIntegral p
  have key : ∀ D0 : ℚ[X], (D0.map (algebraMap ℚ K)).Monic →
      (∀ r, (D0.map (algebraMap ℚ K)).eval r = 0 → r = p ∨ r = q) →
      ∃ a : ℕ, D0.map (algebraMap ℚ K) = ((X - C p) * (X - C q)) ^ a := by
    intro D0 hm hr
    obtain ⟨a, ha⟩ := exists_pow_of_roots
      (monic_of_injective (algebraMap ℚ K).injective hm) (minpoly.irreducible hint)
      (minpoly.monic hint) (fun r h => by
        rw [hsplit]; rcases hr r h with rfl | rfl <;> simp)
    exact ⟨a, by rw [ha, Polynomial.map_pow, hsplit]⟩
  obtain ⟨a, ha⟩ := key fd0 (hfd0 ▸ f.monic_denom) hfroots
  obtain ⟨b, hb⟩ := key gd0 (hgd0 ▸ g.monic_denom) hgroots
  refine ⟨a, b, hfd0 ▸ ha, hgd0 ▸ hb, ?_⟩
  have h2 : (X - C p) * (X - C q) = X ^ 2 - C (p + q) * X + C (p * q) := by
    simp only [C_add, C_mul]; ring
  have h3 := congrArg (fun P : K[X] => P.coeff 1) hsplit
  simp only [h2, coeff_map, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one,
    coeff_C] at h3
  norm_num at h3
  exact ⟨-(minpoly ℚ p).coeff 1, by rw [map_neg, eq_ratCast, h3]; ring⟩

theorem finite_of_away {f g : RatFunc K} {p q : K} {a b : ℕ}
    (hfd : f.denom = ((X - C p) * (X - C q)) ^ a) (hgd : g.denom = ((X - C p) * (X - C q)) ^ b)
    (hregf : RegInf f) (hregg : RegInf g) {ε : ℝ} (hε : 0 < ε) (S : Set (ℕ × ℕ))
    (hS : ∀ v ∈ S, ∃ r : ℚ, ε ≤ ‖((r : ℝ) : ℂ) - ψ p‖ ∧ ε ≤ ‖((r : ℝ) : ℂ) - ψ q‖ ∧
      ¬ IsPole f (algebraMap ℚ K r) ∧ ¬ IsPole g (algebraMap ℚ K r) ∧
      val f (algebraMap ℚ K r) = v.1 ∧ val g (algebraMap ℚ K r) = v.2) : S.Finite := by
  obtain ⟨Bf, hBf⟩ := val_bound hfd hregf hε
  obtain ⟨Bg, hBg⟩ := val_bound hgd hregg hε
  refine (Set.finite_Iic (⌊Bf⌋₊, ⌊Bg⌋₊)).subset fun v hv => ?_
  obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := hS v hv
  have hx := hBf r v.1 h1 h2 h3 h5
  have hy := hBg r v.2 h1 h2 h4 h6
  exact Prod.le_def.mpr ⟨Nat.le_floor hx, Nat.le_floor hy⟩

theorem marked_iff {f : RatFunc K} {t τ : K} {a k : ℕ} (hnp : ¬ IsPole f t) (hτ : τ ≠ 0)
    {F : K[X]} (hF : F.eval τ = val f t * τ ^ a) :
    (∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : K) * τ ^ a)) = 0 ↔ Marked k f t := by
  rw [Finset.prod_eq_zero_iff, Marked]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨hnp, i, hi, ?_⟩
    have h' : (val f t + i) * τ ^ a = 0 := by rw [add_mul, ← hF]; exact h
    rcases mul_eq_zero.mp h' with h | h
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h (pow_ne_zero _ hτ)
  · rintro ⟨-, i, hi, h⟩
    exact ⟨i, hi, by rw [hF, h]; ring⟩

theorem main_aux {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hcore : IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) {p q : K} (hpq : p ≠ q) (hP : poles N.f N.g = {p, q})
    (hp : p ∉ ratPts) : False := by
  obtain ⟨hfr, hgr, hvals⟩ := hrat
  obtain ⟨hregf, hregg, hinf⟩ := N.inf
  obtain ⟨a, b, hfd, hgd, hsum⟩ := denoms hfr hgr hP hp
  have hmem : ∀ τ, (IsPole N.f τ ∨ IsPole N.g τ) ↔ τ = p ∨ τ = q := fun τ => by
    have := Set.ext_iff.mp hP τ
    simpa [poles] using this
  have hbad : ∀ τ, τ ≠ p → τ ≠ q → (Marked k N.f τ ↔ Marked ℓ N.g τ) := by
    have hsub : ({p, q} : Set K) ⊆ Bad k ℓ N.f N.g := by
      rw [← hP]
      rintro τ (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hcard : (Bad k ℓ N.f N.g).ncard ≤ ({p, q} : Set K).ncard := by
      rw [Set.ncard_pair hpq]; exact N.bad_card
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard N.bad_fin
    intro τ h1 h2
    by_contra hne
    have hτ : τ ∈ Bad k ℓ N.f N.g := Or.inr (Or.inr hne)
    rw [← heq] at hτ
    rcases hτ with h | h
    exacts [h1 h, h2 h]
  -- both functions have poles
  have ha : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hnf : ∀ τ, ¬ IsPole N.f τ := fun τ h => by
      have h' : N.f.denom.eval τ = 0 := h
      rw [hfd, ha0] at h'; simp at h'
    have hgp : IsPole N.g p := ((hmem p).mpr (Or.inl rfl)).resolve_left (hnf p)
    have hgq : IsPole N.g q := ((hmem q).mpr (Or.inr rfl)).resolve_left (hnf q)
    refine no_pole_absurd (k := k) (ℓ := ℓ) (by omega) hnf hregf hgp (fun τ hτ => hbad τ ?_ ?_)
    · rintro rfl; exact hτ hgp
    · rintro rfl; exact hτ hgq
  have hb : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hng : ∀ τ, ¬ IsPole N.g τ := fun τ h => by
      have h' : N.g.denom.eval τ = 0 := h
      rw [hgd, hb0] at h'; simp at h'
    have hfp : IsPole N.f p := ((hmem p).mpr (Or.inl rfl)).resolve_right (hng p)
    have hfq : IsPole N.f q := ((hmem q).mpr (Or.inr rfl)).resolve_right (hng q)
    refine no_pole_absurd (k := ℓ) (ℓ := k) (by omega) hng hregg hfp
      (fun τ hτ => (hbad τ ?_ ?_).symm)
    · rintro rfl; exact hτ hfp
    · rintro rfl; exact hτ hfq
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hfp : IsPole N.f p := by
    change N.f.denom.eval p = 0; rw [hfd]; simp [zero_pow ha0]
  have hfq : IsPole N.f q := by
    change N.f.denom.eval q = 0; rw [hfd]; simp [zero_pow ha0]
  have hgp : IsPole N.g p := by
    change N.g.denom.eval p = 0; rw [hgd]; simp [zero_pow hb0]
  have hgq : IsPole N.g q := by
    change N.g.denom.eval q = 0; rw [hgd]; simp [zero_pow hb0]
  -- conjugation
  have him : (ψ q).im = -(ψ p).im := by
    obtain ⟨s, hs⟩ := hsum
    have h1 : ψ p + ψ q = (s : ℂ) := by rw [← map_add, ← hs, ψ_rat]
    have h2 := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.ratCast_im] at h2
    linarith
  -- description of the solution set
  have hsol : ∀ v ∈ Values k ℓ N.f N.g ratPts, ∃ r : ℚ,
      ¬ IsPole N.f (algebraMap ℚ K r) ∧ ¬ IsPole N.g (algebraMap ℚ K r) ∧
      val N.f (algebraMap ℚ K r) = v.1 ∧ val N.g (algebraMap ℚ K r) = v.2 ∧ v.1 ≤ v.2 := by
    rintro v ⟨hle, -, τ, ⟨r, rfl⟩, h1, h2, h3, h4⟩
    exact ⟨r, h1, h2, h3, h4, by omega⟩
  by_cases hre : (ψ p).im = 0
  swap
  · -- non-real poles: values are bounded
    have hε : 0 < |(ψ p).im| := abs_pos.mpr hre
    refine hvals (finite_of_away hfd hgd hregf hregg hε _ fun v hv => ?_)
    obtain ⟨r, h1, h2, h3, h4, -⟩ := hsol v hv
    refine ⟨r, ?_, ?_, h1, h2, h3, h4⟩
    · have := Complex.abs_im_le_norm (((r : ℝ) : ℂ) - ψ p)
      simpa using this
    · have := Complex.abs_im_le_norm (((r : ℝ) : ℂ) - ψ q)
      simpa [him] using this
  -- real poles
  have hre' : (ψ q).im = 0 := by rw [him, hre, neg_zero]
  have hpR : p ∈ realK := mem_realK.mpr hre
  have hqR : q ∈ realK := mem_realK.mpr hre'
  have hpz : (((ψ p).re : ℝ) : ℂ) = ψ p := Complex.ext rfl (by simpa using hre.symm)
  have hqz : (((ψ q).re : ℝ) : ℂ) = ψ q := Complex.ext rfl (by simpa using hre'.symm)
  have hab : a ≤ b := by
    by_contra hlt
    have hd : 0 < a - b := by omega
    have hM : ∀ z : ℂ, ((X - C (ψ p)) * (X - C (ψ q)) : ℂ[X]).eval z = (z - ψ p) * (z - ψ q) :=
      fun z => by simp
    have hAp : (N.f.num.map ψ).eval (((ψ p).re : ℝ) : ℂ) ≠ 0 := by
      rw [hpz, eval_map_apply]
      exact (map_ne_zero ψ).mpr (no_common_root N.f hfp)
    have hAq : (N.f.num.map ψ).eval (((ψ q).re : ℝ) : ℂ) ≠ 0 := by
      rw [hqz, eval_map_apply]
      exact (map_ne_zero ψ).mpr (no_common_root N.f hfq)
    obtain ⟨ε1, hε1, h1⟩ := near_excl (N.f.num.map ψ) (N.g.num.map ψ)
      ((X - C (ψ p)) * (X - C (ψ q))) hd (ψ p).re (by rw [hM, hpz]; simp) hAp
    obtain ⟨ε2, hε2, h2⟩ := near_excl (N.f.num.map ψ) (N.g.num.map ψ)
      ((X - C (ψ p)) * (X - C (ψ q))) hd (ψ q).re (by rw [hM, hqz]; simp) hAq
    rw [hpz] at h1
    rw [hqz] at h2
    refine hvals (finite_of_away hfd hgd hregf hregg (lt_min hε1 hε2) _ fun v hv => ?_)
    obtain ⟨r, h3, h4, h5, h6, hle⟩ := hsol v hv
    have hkey : ‖(N.f.num.map ψ).eval (((r : ℝ)) : ℂ)‖ ≤
        ‖(N.g.num.map ψ).eval (((r : ℝ)) : ℂ)‖ *
          ‖((X - C (ψ p)) * (X - C (ψ q)) : ℂ[X]).eval (((r : ℝ)) : ℂ)‖ ^ (a - b) := by
      rw [num_eq hfd h3 h5, num_eq hgd h4 h6, hM, norm_mul, norm_mul, norm_pow, norm_pow,
        mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : b ≤ a), Complex.norm_natCast,
        Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    exact ⟨r, (min_le_left _ _).trans (h1 r hkey), (min_le_right _ _).trans (h2 r hkey),
      h3, h4, h5, h6⟩
  obtain ⟨F, hFreal, hF0, hFdeg, hF1, hF⟩ := fdata hpq ha hfd hregf
    (fun i => rat_mem_realK (hfr.1 i)) hpR hqR
  obtain ⟨G, hGreal, hG0, hGdeg, hG1, hG⟩ := fdata hpq hb hgd hregg
    (fun i => rat_mem_realK (hgr.1 i)) hpR hqR
  refine hcore.2.false
    { F := F, G := G, m := a, n := b, realF := hFreal, realG := hGreal, m_pos := ha,
      m_le := hab, F0 := hF0, G0 := hG0, degF := hFdeg, degG := hGdeg,
      matching := ?_, infinite := ?_ }
  · intro τ hτ0
    by_cases hτ1 : τ = 1
    · subst hτ1
      rw [Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff, hF1, hG1]
      simpa [MarkedInf, add_eq_zero_iff_eq_neg] using hinf
    · obtain ⟨hnf, hFτ⟩ := hF τ hτ0 hτ1
      obtain ⟨hng, hGτ⟩ := hG τ hτ0 hτ1
      refine (marked_iff hnf hτ0 hFτ).trans ((hbad _ ?_ ?_).trans (marked_iff hng hτ0 hGτ).symm)
      · intro h; rw [h] at hnf; exact hnf hfp
      · intro h; rw [h] at hnf; exact hnf hfq
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    apply hvals
    refine (hfin.biUnion (t := fun τ => {v : ℕ × ℕ | (v.1 : K) * τ ^ a = F.eval τ ∧
      (v.2 : K) * τ ^ b = G.eval τ}) fun τ hτ => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro v ⟨hv1, hv2⟩ w ⟨hw1, hw2⟩
      have hτ0 : τ ≠ 0 := hτ.1
      have e1 : (v.1 : K) = w.1 := mul_right_cancel₀ (pow_ne_zero a hτ0) (hv1.trans hw1.symm)
      have e2 : (v.2 : K) = w.2 := mul_right_cancel₀ (pow_ne_zero b hτ0) (hv2.trans hw2.symm)
      exact Prod.ext (Nat.cast_injective e1) (Nat.cast_injective e2)
    · rintro v ⟨hle, hpf, t, -, hnf, hng, hvf, hvg⟩
      have htp : t - p ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hnf hfp)
      have htq : t - q ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hnf hfq)
      have hqp : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
      have hτ0 : (t - p) / (t - q) ≠ 0 := div_ne_zero htp htq
      have e1 : (t - p) / (t - q) - 1 = (q - p) / (t - q) := by field_simp; ring
      have hτ1 : (t - p) / (t - q) ≠ 1 := by
        intro h; rw [h, sub_self] at e1
        exact div_ne_zero hqp htq e1.symm
      have e2 : q * ((t - p) / (t - q)) - p = t * (q - p) / (t - q) := by field_simp; ring
      have ht : (q * ((t - p) / (t - q)) - p) / ((t - p) / (t - q) - 1) = t := by
        rw [e1, e2]; field_simp
      obtain ⟨-, hFτ⟩ := hF _ hτ0 hτ1
      obtain ⟨-, hGτ⟩ := hG _ hτ0 hτ1
      rw [ht] at hFτ hGτ
      rw [hvf] at hFτ
      rw [hvg] at hGτ
      exact Set.mem_iUnion₂.mpr ⟨(t - p) / (t - q), ⟨hτ0, v.1, v.2, hFτ, hGτ, hle, hpf⟩,
        hFτ.symm, hGτ.symm⟩

end TwoConj

theorem two_conj {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hcore : IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) {p q : K} (hpq : p ≠ q) (hP : poles N.f N.g = {p, q})
    (hirr : p ∉ ratPts ∨ q ∉ ratPts) : False := by
  rcases hirr with h | h
  · exact TwoConj.main_aux hℓ hk hcore N hrat hpq hP h
  · exact TwoConj.main_aux hℓ hk hcore N hrat hpq.symm (by rw [hP, Set.pair_comm]) h

end JSP773.Glue
