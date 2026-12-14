import JSP773.Statement
import JSP773.HeightTools
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial

/-!
# Stage 1 of Erdős 931: the surface step

For fixed `k ≥ ℓ ≥ 3` there is a nonzero polynomial `Q` in two variables such that
every solution `(x, y)` with `Q(x, y) ≠ 0` has `log y` bounded.

The argument: take a Belyi polynomial `R` whose marked fibre polynomial `E`
vanishes at `-1, …, -k`, and apply the joint radical bound of the OpenAI
library to the pair `(R x, R y)`. Equal prime supports make the joint radical
small, which forces `y` to be small.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Arith Polynomial Filter Real
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step step_nonneg step_eq_log)

namespace JSP773

/-- The block product `∏_{i=1}^k (X + i)`. -/
def blockPoly (k : ℕ) : ℚ[X] := ∏ i ∈ Finset.Icc 1 k, (X + C (i : ℚ))

lemma blockPoly_eval (k x : ℕ) :
    (blockPoly k).eval (x : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (x + i) : ℕ) : ℚ) := by
  simp [blockPoly, eval_prod]

lemma blockPoly_ne_zero (k : ℕ) : blockPoly k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_add_C_ne_zero _

lemma blockPoly_natDegree (k : ℕ) : (blockPoly k).natDegree = k := by
  unfold blockPoly
  rw [natDegree_prod _ _ (fun i _ => X_add_C_ne_zero _)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

/-- A polynomial vanishing at `-1, …, -k` is divisible by the block polynomial. -/
lemma blockPoly_dvd {E : ℚ[X]} (k : ℕ) (h : ∀ i ∈ Finset.Icc 1 k, E.eval (-(i : ℚ)) = 0) :
    blockPoly k ∣ E := by
  unfold blockPoly
  have hf : ∀ i : ℕ, (X + C (i : ℚ)) = X - C (-(i : ℚ)) := fun i => by
    rw [C_neg, sub_neg_eq_add]
  simp_rw [hf]
  refine Finset.prod_dvd_of_coprime ?_ fun i hi => dvd_iff_isRoot.mpr (h i hi)
  intro i _ j _ hij
  exact pairwise_coprime_X_sub_C (fun a b hab => by
    have : (a : ℚ) = b := by simpa using hab
    exact_mod_cast this) hij

/-! ### Integer divisibility from equal prime supports -/

lemma dvd_pow_of_primeFactors_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.primeFactors = b.primeFactors) : a ∣ b ^ a := by
  rw [← Nat.factorization_le_iff_dvd ha (pow_ne_zero _ hb), Nat.factorization_pow]
  intro p
  by_cases hp : p ∈ a.primeFactors
  · have hpb : p ∈ b.primeFactors := h ▸ hp
    have h1 : 1 ≤ b.factorization p :=
      (Nat.prime_of_mem_primeFactors hpb).factorization_pos_of_dvd hb
        (Nat.dvd_of_mem_primeFactors hpb)
    have h2 : a.factorization p ≤ a := (Nat.factorization_lt p ha).le
    simp only [Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have h0 : a.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [h0]
    exact Nat.zero_le _

/-! ### Places -/

variable {K : Type} [Field K] [NumberField K]

lemma eventually_coeff_le_one (P : K[X]) :
    ∀ᶠ v : Place K in cofinite, ∀ i, v.abv (P.coeff i) ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ i ∈ P.support, v.abv (P.coeff i) ≤ 1 :=
    (Filter.eventually_all_finset P.support).mpr fun i _ => Place.eventually_le_one _
  filter_upwards [h] with v hv i
  by_cases hi : i ∈ P.support
  · exact hv i hi
  · rw [notMem_support_iff.mp hi, map_zero]; exact zero_le_one

lemma nonarch_eval_le_one_aux {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) (n : ℕ) :
    ∀ P : F[X], P.natDegree ≤ n → (∀ i, w (P.coeff i) ≤ 1) →
      ∀ t, w t ≤ 1 → w (P.eval t) ≤ 1 := by
  induction n with
  | zero =>
    intro P hP hc t _
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    exact hc 0
  | succ n ih =>
    intro P hP hc t ht
    have hd : P.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hc' : ∀ i, w (P.divX.coeff i) ≤ 1 := fun i => by rw [coeff_divX]; exact hc _
    have e : P.eval t = t * P.divX.eval t + P.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval t) (X_mul_divX_add P)).symm
    rw [e]
    refine (hw _ _).trans (max_le ?_ (hc 0))
    rw [map_mul]
    exact mul_le_one₀ ht (w.nonneg _) (ih _ hd hc' t ht)

lemma nonarch_eval_le_one {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) (P : F[X]) (hc : ∀ i, w (P.coeff i) ≤ 1) (t : F)
    (ht : w t ≤ 1) : w (P.eval t) ≤ 1 :=
  nonarch_eval_le_one_aux w hw _ P le_rfl hc t ht

/-- A place where `|w| < 1` pays at most the local height of `w⁻¹`. -/
lemma step_le_loc_inv (v : Place K) (w : K) (hw : w ≠ 0) (hv : ¬ v.IsInf)
    (h : v.abv w < 1) : step v ≤ loc v w⁻¹ := by
  have hinv : 1 < v.abv w⁻¹ := by
    rw [map_inv₀]; exact (one_lt_inv₀ (v.abv.pos hw)).mpr h
  unfold loc
  rw [max_eq_left hinv.le]
  cases v with
  | inf v => exact absurd (Place.isInf_inf v) hv
  | fin v =>
    rw [Place.abv_fin] at hinv ⊢
    rw [show (Place.fin v) = v.place from rfl, step_eq_log]
    exact log_le_log v.step_pos
      (not_lt.mp fun hl => (not_le.mpr hinv) ((v.abv_lt_step_iff _).mp hl))

/-! ### The joint radical of a solution -/

/-- The natural-number block product. -/
def blk (k x : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (x + i)

lemma blk_pos (k x : ℕ) : 0 < blk k x :=
  Finset.prod_pos fun i hi => by have := (Finset.mem_Icc.mp hi).1; omega

lemma abv_nat_le_one {v : Place ℚ} (hv : ¬ v.IsInf) (n : ℕ) : v.abv (n : ℚ) ≤ 1 :=
  (Place.isNonarchimedean v hv).apply_natCast_le_one (by simp) (by simp)

lemma abv_lt_one_of_pow {v : Place ℚ} {a : ℚ} (ha : v.abv a ≤ 1) {m : ℕ}
    (h : v.abv a ^ m < 1) : v.abv a < 1 := by
  by_contra hc
  push Not at hc
  exact h.not_ge (one_le_pow₀ hc)

/-- The marked pair of a solution. -/
def marks (R : ℚ[X]) (x y : ℕ) : Fin 2 → ℚ := ![R.eval (x : ℚ), R.eval (y : ℚ)]

theorem joint_bound {k ℓ N : ℕ} (R E L Gk Gl : ℚ[X])
    (hRE : R * (R - 1) = derivative R * E) (hL : E ^ N = R * (R - 1) * L)
    (hGk : E = blockPoly k * Gk) (hGl : E = blockPoly ℓ * Gl) :
    ∃ B : ℝ, ∀ x y : ℕ, (blk k x).primeFactors = (blk ℓ y).primeFactors →
      (∀ i, marks R x y i ≠ 0) → (∀ i, marks R x y i ≠ 1) →
      Gauge.mean (jointRad (marks R x y)) ≤
        height (E.eval (x : ℚ) * Gl.eval (y : ℚ)) + B := by
  classical
  let good (v : Place ℚ) : Prop := ¬ v.IsInf ∧ (∀ i, v.abv (R.coeff i) ≤ 1) ∧
    (∀ i, v.abv (L.coeff i) ≤ 1) ∧ (∀ i, v.abv (E.coeff i) ≤ 1) ∧
    (∀ i, v.abv (Gk.coeff i) ≤ 1) ∧ (∀ i, v.abv (Gl.coeff i) ≤ 1)
  let b (v : Place ℚ) : ℝ := if good v then 0 else step v
  have hb : Gauge.Light b := by
    rw [Gauge.light_iff_eventually]
    filter_upwards [Place.eventually_not_isInf, eventually_coeff_le_one R,
      eventually_coeff_le_one L, eventually_coeff_le_one E, eventually_coeff_le_one Gk,
      eventually_coeff_le_one Gl] with v h1 h2 h3 h4 h5 h6
    exact if_pos ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨Gauge.mean b, ?_⟩
  intro x y hsupp h0 h1
  -- nonvanishing
  have hEne : ∀ t : ℚ, R.eval t ≠ 0 → R.eval t ≠ 1 → E.eval t ≠ 0 := by
    intro t ht0 ht1 hz
    have h := congrArg (Polynomial.eval t) hRE
    rw [eval_mul, eval_mul, eval_sub, eval_one, hz, mul_zero] at h
    exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1) h
  have hx0 : R.eval (x : ℚ) ≠ 0 := h0 0
  have hx1 : R.eval (x : ℚ) ≠ 1 := h1 0
  have hy0 : R.eval (y : ℚ) ≠ 0 := h0 1
  have hy1 : R.eval (y : ℚ) ≠ 1 := h1 1
  have hEx := hEne _ hx0 hx1
  have hEy := hEne _ hy0 hy1
  have hGly : Gl.eval (y : ℚ) ≠ 0 := by
    intro hz
    apply hEy
    rw [hGl, eval_mul, hz, mul_zero]
  set w := E.eval (x : ℚ) * Gl.eval (y : ℚ) with hwdef
  have hw : w ≠ 0 := mul_ne_zero hEx hGly
  rw [← height_inv w]
  refine (light_jointRad h0 h1).hasMean.le ((mean_loc w⁻¹).add hb.hasMean) (fun v => ?_)
  have hl := loc_nonneg v w⁻¹
  have hbn : 0 ≤ b v := by
    unfold b; split
    · exact le_rfl
    · exact step_nonneg v
  unfold jointRad
  split_ifs with hall
  · linarith
  by_cases hg : good v
  swap
  · rw [show b v = step v from if_neg hg]; linarith
  rw [show b v = 0 from if_pos hg, add_zero]
  obtain ⟨hinf, hR, hLc, hEc, hGkc, hGlc⟩ := hg
  have hna := Place.isNonarchimedean v hinf
  have hxv := abv_nat_le_one hinf x
  have hyv := abv_nat_le_one hinf y
  -- detection at a point
  have detect : ∀ t : ℚ, v.abv t ≤ 1 →
      ¬ (v.abv (R.eval t) = 1 ∧ v.abv (1 - R.eval t) = 1) → v.abv (E.eval t) < 1 := by
    intro t ht hbad
    have hr := nonarch_eval_le_one v.abv hna R hR t ht
    have hr1 : v.abv (1 - R.eval t) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (hna _ _).trans (max_le (by simp) ?_)
      rw [AbsoluteValue.map_neg]; exact hr
    have hl' := nonarch_eval_le_one v.abv hna L hLc t ht
    have prod : v.abv (R.eval t) * v.abv (1 - R.eval t) < 1 := by
      by_cases h : v.abv (R.eval t) = 1
      · rw [h, one_mul]; exact lt_of_le_of_ne hr1 (fun h' => hbad ⟨h, h'⟩)
      · exact (mul_le_of_le_one_right (v.abv.nonneg _) hr1).trans_lt (lt_of_le_of_ne hr h)
    have hEt := nonarch_eval_le_one v.abv hna E hEc t ht
    refine abv_lt_one_of_pow hEt (m := N) ?_
    rw [← map_pow, ← eval_pow, hL, eval_mul, eval_mul, eval_sub, eval_one, map_mul, map_mul,
      AbsoluteValue.map_sub]
    exact (mul_le_of_le_one_right (mul_nonneg (v.abv.nonneg _) (v.abv.nonneg _)) hl').trans_lt prod
  have hEx1 := nonarch_eval_le_one v.abv hna E hEc _ hxv
  have hGly1 := nonarch_eval_le_one v.abv hna Gl hGlc _ hyv
  have hGkx1 := nonarch_eval_le_one v.abv hna Gk hGkc _ hxv
  have hsmall : v.abv w < 1 := by
    rw [hwdef, map_mul]
    rw [Fin.forall_fin_two] at hall
    push Not at hall
    by_cases hbx : v.abv (R.eval (x : ℚ)) = 1 ∧ v.abv (1 - R.eval (x : ℚ)) = 1
    · have hby : ¬ (v.abv (R.eval (y : ℚ)) = 1 ∧ v.abv (1 - R.eval (y : ℚ)) = 1) :=
        fun hc => hall hbx hc.1 hc.2
      have hEy1 := detect _ hyv hby
      rw [hGl, eval_mul, map_mul, blockPoly_eval] at hEy1
      have hNy := abv_nat_le_one hinf (∏ i ∈ Finset.Icc 1 ℓ, (y + i))
      by_cases hNy1 : v.abv ((∏ i ∈ Finset.Icc 1 ℓ, (y + i) : ℕ) : ℚ) < 1
      · -- transfer to x through the divisibility of supports
        have hdvd := dvd_pow_of_primeFactors_eq (blk_pos ℓ y).ne' (blk_pos k x).ne' hsupp.symm
        obtain ⟨t, ht⟩ := hdvd
        have hcast : ((blk k x : ℕ) : ℚ) ^ (blk ℓ y) = ((blk ℓ y : ℕ) : ℚ) * (t : ℚ) := by
          exact_mod_cast ht
        have hNx := abv_nat_le_one hinf (blk k x)
        have hpow : v.abv ((blk k x : ℕ) : ℚ) ^ (blk ℓ y) < 1 := by
          rw [← map_pow, hcast, map_mul]
          exact (mul_le_of_le_one_right (v.abv.nonneg _) (abv_nat_le_one hinf t)).trans_lt hNy1
        have hNx1 := abv_lt_one_of_pow hNx hpow
        have hEx' : v.abv (E.eval (x : ℚ)) < 1 := by
          rw [hGk, eval_mul, map_mul, blockPoly_eval]
          exact (mul_le_of_le_one_right (v.abv.nonneg _) hGkx1).trans_lt hNx1
        exact (mul_le_of_le_one_right (v.abv.nonneg _) hGly1).trans_lt hEx'
      · have hNy' : v.abv ((∏ i ∈ Finset.Icc 1 ℓ, (y + i) : ℕ) : ℚ) = 1 :=
          le_antisymm hNy (not_lt.mp hNy1)
        rw [hNy', one_mul] at hEy1
        exact (mul_le_of_le_one_left (v.abv.nonneg _) hEx1).trans_lt hEy1
    · exact (mul_le_of_le_one_right (v.abv.nonneg _) hGly1).trans_lt (detect _ hxv hbx)
  exact step_le_loc_inv v w hw hinf hsmall

/-! ### Composition with the Belyi map -/

open MvPolynomial in
/-- The pullback of a two-variable polynomial along `R × R`. -/
def pullback (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  bind₁ (fun i => Polynomial.aeval (X i) R) P

lemma pullback_inner (R : ℚ[X]) (t : Fin 2 → ℚ) (i : Fin 2) :
    MvPolynomial.eval t (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R) =
      R.eval (t i) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval t)
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R
  rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  rfl

lemma eval_pullback (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) (t : Fin 2 → ℚ) :
    MvPolynomial.eval t (pullback R P) = MvPolynomial.eval (fun i => R.eval (t i)) P := by
  unfold pullback
  change MvPolynomial.eval₂Hom (RingHom.id ℚ) t (MvPolynomial.bind₁ _ P) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hf : (fun i => MvPolynomial.eval₂Hom (RingHom.id ℚ) t
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R)) =
      fun i => R.eval (t i) := funext fun i => pullback_inner R t i
  rw [hf]
  rfl

lemma aeval_pullback_complex (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) (t : Fin 2 → ℂ) :
    MvPolynomial.aeval t (pullback R P) =
      MvPolynomial.aeval (fun i => Polynomial.aeval (t i) R) P := by
  unfold pullback
  rw [MvPolynomial.aeval_bind₁]
  have hf : (fun i => (MvPolynomial.aeval t)
      ((Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ)) R)) =
      fun i => Polynomial.aeval (t i) R := by
    funext i
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rw [hf]

open MvPolynomial in
lemma pullback_ne_zero (R : ℚ[X]) (hR : 0 < R.natDegree) (P : MvPolynomial (Fin 2) ℚ)
    (hP : P ≠ 0) : pullback R P ≠ 0 := by
  intro hQ
  apply hP
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply MvPolynomial.funext
  intro u
  have hsurj : ∀ c : ℂ, ∃ t : ℂ, Polynomial.aeval t R = c := by
    intro c
    have hdeg : (R.map (algebraMap ℚ ℂ) - Polynomial.C c).degree ≠ 0 := by
      rw [Polynomial.degree_sub_C (by
        rw [Polynomial.degree_map]; exact Polynomial.natDegree_pos_iff_degree_pos.mp hR)]
      rw [Polynomial.degree_map]
      exact (Polynomial.natDegree_pos_iff_degree_pos.mp hR).ne'
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨t, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero,
      Polynomial.eval_map_algebraMap] at ht
    exact ht
  choose t ht using fun i => hsurj (u i)
  have h := aeval_pullback_complex R P t
  rw [hQ, map_zero] at h
  rw [MvPolynomial.eval_map, map_zero, ← MvPolynomial.aeval_def]
  have hu : u = fun i => Polynomial.aeval (t i) R := funext fun i => (ht i).symm
  rw [hu, ← h, map_zero]

lemma eval_vec_two (P : MvPolynomial (Fin 2) ℚ) (a b : ℚ) (f : ℚ → ℚ) :
    MvPolynomial.eval (fun i => f (![a, b] i)) P = MvPolynomial.eval ![f a, f b] P := by
  have h : (fun i => f (![a, b] i)) = ![f a, f b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

lemma height_nat (n : ℕ) : height (n : ℚ) = log (max 1 (n : ℝ)) := by
  have h := height_intCast (K := ℚ) (n : ℤ)
  simpa using h

/-! ### Stage 1 -/

theorem surface_step (k ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∃ B : ℝ, ∀ x y : ℕ, x ≤ y →
      (blk k x).primeFactors = (blk ℓ y).primeFactors →
      MvPolynomial.eval ![(x : ℚ), (y : ℚ)] Q ≠ 0 → log (y : ℝ) ≤ B := by
  classical
  -- the Belyi polynomial
  let S : Finset (AlgebraicClosure ℚ) :=
    (Finset.Icc 1 k).image fun i : ℕ => algebraMap ℚ (AlgebraicClosure ℚ) (-(i : ℚ))
  obtain ⟨R, E, hd, hE, hRE, hv, hS⟩ := exists_belyi S
  have hroot : ∀ i ∈ Finset.Icc 1 k, E.eval (-(i : ℚ)) = 0 := by
    intro i hi
    have h := hS _ (Finset.mem_image_of_mem _ hi)
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp h
  obtain ⟨Gk, hGk⟩ := blockPoly_dvd k hroot
  obtain ⟨Gl, hGl⟩ := blockPoly_dvd ℓ (fun i hi => hroot i (Finset.Icc_subset_Icc_right hk hi))
  obtain ⟨L, hL⟩ := hv
  obtain ⟨B1, hB1⟩ := joint_bound R E L Gk Gl hRE hL hGk hGl
  set d := R.natDegree with hd_def
  have hEne : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hGlne : Gl ≠ 0 := by rintro rfl; rw [mul_zero] at hGl; exact hEne hGl
  have hGldeg : Gl.natDegree + ℓ = d + 1 := by
    have := congrArg natDegree hGl
    rw [natDegree_mul (blockPoly_ne_zero ℓ) hGlne, blockPoly_natDegree, hE] at this
    omega
  obtain ⟨CE, hCE⟩ := poly_upper E
  obtain ⟨CG, hCG⟩ := poly_upper Gl
  obtain ⟨CR, hCR⟩ := poly_lower R
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set η : ℝ := 1 / (4 * d) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨P, hP, hPC⟩ := jointRadicalBound (Fin 2) η hηpos
  obtain ⟨C, hC⟩ := hPC 1 one_pos
  -- the exceptional polynomial
  let P' : MvPolynomial (Fin 2) ℚ :=
    P * ∏ i : Fin 2, (MvPolynomial.X i * (MvPolynomial.X i - 1))
  have hP' : P' ≠ 0 := by
    refine mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
      (MvPolynomial.X_ne_zero _) ?_)
    intro h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
    simp at this
  refine ⟨pullback R P', pullback_ne_zero R hd P' hP', ?_⟩
  refine ⟨2 * (CE + CG + B1 + C * cost 1 ℚ + 2 * |CR|), ?_⟩
  intro x y hxy hsupp hQ
  rw [eval_pullback, eval_vec_two P' (x : ℚ) (y : ℚ) (fun t => R.eval t)] at hQ
  have hm : ![R.eval (x : ℚ), R.eval (y : ℚ)] = marks R x y := rfl
  rw [hm] at hQ
  simp only [P', map_mul, map_prod, map_sub, MvPolynomial.eval_X, map_one, ne_eq,
    mul_eq_zero, not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists,
    sub_eq_zero] at hQ
  obtain ⟨hPz, hmk⟩ := hQ
  have h0 : ∀ i, marks R x y i ≠ 0 := fun i => (hmk i).1
  have h1 : ∀ i, marks R x y i ≠ 1 := fun i => (hmk i).2
  have hJ := hC ℚ (marks R x y) (by exact hPz) h0 h1
  have hJB := hB1 x y hsupp h0 h1
  rw [Fin.sum_univ_two] at hJ
  change (1 - η) * (height (R.eval (x : ℚ)) + height (R.eval (y : ℚ))) ≤ _ at hJ
  set hx := height (x : ℚ)
  set hy := height (y : ℚ)
  have hwx := height_mul_le (E.eval (x : ℚ)) (Gl.eval (y : ℚ))
  have hEx := hCE (x : ℚ)
  have hGy := hCG (y : ℚ)
  rw [show (Gl.natDegree : ℝ) = (d : ℝ) + 1 - ℓ by
    have : ((Gl.natDegree + ℓ : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by rw [hGldeg]
    push_cast at this; linarith] at hGy
  rw [hE] at hEx
  push_cast at hEx
  have hRx := hCR (x : ℚ)
  have hRy := hCR (y : ℚ)
  have hpos : 0 ≤ 1 - η := by
    rw [hη]
    have : 1 / (4 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hlow := mul_le_mul_of_nonneg_left
    (show (d : ℝ) * hx + d * hy - 2 * CR ≤ height (R.eval (x : ℚ)) + height (R.eval (y : ℚ)) by
      linarith) hpos
  have heq : (1 - η) * ((d : ℝ) * hx + d * hy - 2 * CR) =
      ((d : ℝ) - 1 / 4) * (hx + hy) - 2 * (1 - η) * CR := by
    rw [hη]; field_simp
  rw [heq] at hlow
  have hηle : 2 * (1 - η) * CR ≤ 2 * |CR| := by
    have : (1 - η) ≤ 1 := by linarith
    have h2 : (1 - η) * CR ≤ |CR| := by
      calc (1 - η) * CR ≤ (1 - η) * |CR| := mul_le_mul_of_nonneg_left (le_abs_self _) hpos
        _ ≤ 1 * |CR| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |CR| := one_mul _
    linarith
  -- heights of naturals
  have hxy' : hx ≤ hy := by
    simp only [hx, hy, height_nat]
    apply log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    exact max_le_max le_rfl (by exact_mod_cast hxy)
  have hhy0 : 0 ≤ hy := height_nonneg _
  have hlogy : log (y : ℝ) ≤ hy := by
    simp only [hy, height_nat]
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h]; simp
    · exact log_le_log (by exact_mod_cast h) (le_max_right _ _)
  have hℓr : (3 : ℝ) * hy ≤ ℓ * hy :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) hhy0
  linarith [hJ, hJB, hwx, hEx, hGy, hlow, hηle, hxy', hℓr, hlogy]

end JSP773
