import JSP773.Glue.Basic

/-!
# Moving `∞` to a good rational point

Substitute `t = c + 1/s` with `c ∈ ℚ` not bad: the new `∞` is the old `c` (good), the old `∞`
becomes `s = 0`. Generation `K(f,g) = K(t)` and rationality are preserved.
-/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

theorem Normal.toCurve {k ℓ : ℕ} (N : Normal k ℓ) : ∃ C : Curve k ℓ, C.f = N.f ∧ C.g = N.g := by
  classical
  refine ⟨⟨N.f, N.g, N.bad_fin, ?_, N.vals⟩, rfl, rfl⟩
  simp only [badCount, N.inf, reduceIte]
  simpa using N.bad_card

/-! ### Polynomial preliminaries -/

private theorem eval_reflect' {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) {s : K} (hs : s ≠ 0) :
    (reflect N p).eval s = s ^ N * p.eval s⁻¹ := by
  let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have h := eval₂_reflect_mul_pow (RingHom.id K) s⁻¹ N p hp
  rw [invOf_eq_inv, inv_inv, inv_pow, eval₂_id, eval₂_id] at h
  rw [← h]
  field_simp

private theorem natDegree_reflect_le' {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp only [coeff_reflect, ← revAtFun_eq, revAtFun, show ¬ i ≤ N by omega, reduceIte]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem coeff_reflect_self (N : ℕ) (p : K[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

private theorem coeff_reflect_zero (N : ℕ) (p : K[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]

private theorem natDegree_shift (p : K[X]) (c : K) : (p.comp (X + C c)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem coeff_shift_natDegree (p : K[X]) (c : K) :
    (p.comp (X + C c)).coeff p.natDegree = p.leadingCoeff := by
  have h := leadingCoeff_comp (p := p) (q := X + C c) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [leadingCoeff_X_add_C, one_pow, mul_one] at h
  rw [← h, leadingCoeff, natDegree_shift]

private theorem coeff_zero_shift (p : K[X]) (c : K) : (p.comp (X + C c)).coeff 0 = p.eval c := by
  rw [coeff_zero_eq_eval_zero, eval_comp]; simp

/-! ### The substituted function -/

noncomputable section

private abbrev tN (f : RatFunc K) : ℕ := max f.num.natDegree f.denom.natDegree

private def tnum (c : K) (f : RatFunc K) : K[X] :=
  C (f.denom.eval c)⁻¹ * reflect (tN f) (f.num.comp (X + C c))

private def tden (c : K) (f : RatFunc K) : K[X] :=
  C (f.denom.eval c)⁻¹ * reflect (tN f) (f.denom.comp (X + C c))

private def tr (c : K) (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (tnum c f) / algebraMap K[X] (RatFunc K) (tden c f)

private theorem tnum_eval (c : K) (f : RatFunc K) {s : K} (hs : s ≠ 0) :
    (tnum c f).eval s = (f.denom.eval c)⁻¹ * s ^ tN f * f.num.eval (s⁻¹ + c) := by
  rw [tnum, eval_mul, eval_C, eval_reflect' _ hs, eval_comp, mul_assoc]
  · simp
  · rw [natDegree_shift]; exact le_max_left _ _

private theorem tden_eval (c : K) (f : RatFunc K) {s : K} (hs : s ≠ 0) :
    (tden c f).eval s = (f.denom.eval c)⁻¹ * s ^ tN f * f.denom.eval (s⁻¹ + c) := by
  rw [tden, eval_mul, eval_C, eval_reflect' _ hs, eval_comp, mul_assoc]
  · simp
  · rw [natDegree_shift]; exact le_max_right _ _

private theorem tnum_natDegree_le (c : K) (f : RatFunc K) : (tnum c f).natDegree ≤ tN f :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le' (by rw [natDegree_shift]; exact le_max_left _ _))

private theorem tden_natDegree_le (c : K) (f : RatFunc K) : (tden c f).natDegree ≤ tN f :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le' (by rw [natDegree_shift]; exact le_max_right _ _))

private theorem tnum_coeff (c : K) (f : RatFunc K) :
    (tnum c f).coeff (tN f) = f.num.eval c / f.denom.eval c := by
  rw [tnum, coeff_C_mul, coeff_reflect_self, coeff_zero_shift, div_eq_inv_mul]

private theorem tden_coeff (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).coeff (tN f) = 1 := by
  rw [tden, coeff_C_mul, coeff_reflect_self, coeff_zero_shift, inv_mul_cancel₀ hc]

private theorem tden_monic (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (tden_natDegree_le c f) (tden_coeff c f hc)

private theorem tden_natDegree (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).natDegree = tN f :=
  natDegree_eq_of_le_of_coeff_ne_zero (tden_natDegree_le c f) (by rw [tden_coeff c f hc]; exact one_ne_zero)

private theorem t_coprime (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    IsCoprime (tnum c f) (tden c f) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
  intro a
  simp only [coe_aeval_eq_eval]
  have hu : (f.denom.eval c)⁻¹ ≠ 0 := inv_ne_zero hc
  by_cases ha : a = 0
  · subst ha
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, tnum, tden, coeff_C_mul, coeff_C_mul,
      coeff_reflect_zero, coeff_reflect_zero]
    by_cases h : f.num.natDegree ≤ f.denom.natDegree
    · right
      rw [tN, max_eq_right h, coeff_shift_natDegree]
      exact mul_ne_zero hu (leadingCoeff_ne_zero.2 f.denom_ne_zero)
    · left
      have h' : f.denom.natDegree ≤ f.num.natDegree := by omega
      rw [tN, max_eq_left h', coeff_shift_natDegree]
      refine mul_ne_zero hu (leadingCoeff_ne_zero.2 ?_)
      rintro h0
      rw [h0, natDegree_zero] at h
      exact h (Nat.zero_le _)
  · have hcop := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _).1 f.isCoprime_num_denom (a⁻¹ + c)
    simp only [coe_aeval_eq_eval] at hcop
    rw [tnum_eval c f ha, tden_eval c f ha]
    have hm : (f.denom.eval c)⁻¹ * a ^ tN f ≠ 0 := mul_ne_zero hu (pow_ne_zero _ ha)
    exact hcop.imp (mul_ne_zero hm) (mul_ne_zero hm)

private theorem tden_ne_zero (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : tden c f ≠ 0 :=
  (tden_monic c f hc).ne_zero

open Classical in
private theorem t_gcd (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    gcd (tnum c f) (tden c f) = 1 := by
  rw [← normalize_gcd, normalize_eq_one]
  exact (gcd_isUnit_iff _ _).2 (t_coprime c f hc)

private theorem tr_num (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tr c f).num = tnum c f := by
  rw [tr, RatFunc.num_div, t_gcd c f hc, EuclideanDomain.div_one, EuclideanDomain.div_one,
    (tden_monic c f hc).leadingCoeff, inv_one, C_1, one_mul]

private theorem tr_denom (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tr c f).denom = tden c f := by
  rw [tr, RatFunc.denom_div _ (tden_ne_zero c f hc), t_gcd c f hc, EuclideanDomain.div_one,
    (tden_monic c f hc).leadingCoeff, inv_one, C_1, one_mul]

private theorem tr_isPole (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K} (hs : s ≠ 0) :
    IsPole (tr c f) s ↔ IsPole f (s⁻¹ + c) := by
  rw [IsPole, IsPole, tr_denom c f hc, tden_eval c f hs]
  have hm : (f.denom.eval c)⁻¹ * s ^ tN f ≠ 0 := mul_ne_zero (inv_ne_zero hc) (pow_ne_zero _ hs)
  simp [hm]

private theorem tr_val (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K} (hs : s ≠ 0) :
    val (tr c f) s = val f (s⁻¹ + c) := by
  rw [val, val, tr_denom c f hc, tr_num c f hc, tden_eval c f hs, tnum_eval c f hs]
  have hm : (f.denom.eval c)⁻¹ * s ^ tN f ≠ 0 := mul_ne_zero (inv_ne_zero hc) (pow_ne_zero _ hs)
  rw [mul_div_mul_left _ _ hm]

private theorem tr_marked (k : ℕ) (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K}
    (hs : s ≠ 0) : Marked k (tr c f) s ↔ Marked k f (s⁻¹ + c) := by
  rw [Marked, Marked, tr_isPole c f hc hs, tr_val c f hc hs]

private theorem tr_regInf (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : RegInf (tr c f) := by
  rw [RegInf, tr_denom c f hc, tr_num c f hc, tden_natDegree c f hc]
  exact tnum_natDegree_le c f

private theorem tr_valInf (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    valInf (tr c f) = val f c := by
  rw [valInf, tr_denom c f hc, tr_num c f hc, tden_natDegree c f hc, tnum_coeff,
    (tden_monic c f hc).leadingCoeff, div_one, val]

private theorem tr_markedInf (k : ℕ) (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    MarkedInf k (tr c f) ↔ Marked k f c := by
  rw [MarkedInf, Marked, tr_valInf c f hc]
  exact (and_iff_right (show ¬ IsPole f c from hc)).symm

/-! ### Rationality -/

private theorem tr_isRat (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) (hcr : c ∈ ratPts)
    (hf : IsRat f) : IsRat (tr c f) := by
  obtain ⟨c₀, rfl⟩ := hcr
  obtain ⟨hn, hd⟩ := hf
  obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hn)
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hd)
  have key : ∀ R : ℚ[X], C (f.denom.eval (algebraMap ℚ K c₀))⁻¹ *
      reflect (tN f) ((R.map (algebraMap ℚ K)).comp (X + C (algebraMap ℚ K c₀))) =
      map (algebraMap ℚ K) (C (Q.eval c₀)⁻¹ * reflect (tN f) (R.comp (X + C c₀))) := by
    intro R
    have hQ' : f.denom = Q.map (algebraMap ℚ K) := hQ.symm
    rw [hQ', eval_map, eval₂_at_apply, Polynomial.map_mul, map_C, ← reflect_map, map_comp,
      Polynomial.map_add, map_X, map_C, map_inv₀ (algebraMap ℚ K)]
  have hP' : f.num = P.map (algebraMap ℚ K) := hP.symm
  have hQ' : f.denom = Q.map (algebraMap ℚ K) := hQ.symm
  rw [IsRat, tr_num _ _ hc, tr_denom _ _ hc]
  refine ⟨(lifts_iff_coeff_lifts _).1 ((mem_lifts _).2
      ⟨C (Q.eval c₀)⁻¹ * reflect (tN f) (P.comp (X + C c₀)), ?_⟩),
    (lifts_iff_coeff_lifts _).1 ((mem_lifts _).2
      ⟨C (Q.eval c₀)⁻¹ * reflect (tN f) (Q.comp (X + C c₀)), ?_⟩)⟩
  · rw [tnum, ← key P, hP]
  · rw [tden, ← key Q, hQ]

/-! ### The substitution as an endomorphism of `K(t)` -/

private theorem aeval_shift (c : K) (p : K[X]) {N : ℕ} (hp : p.natDegree ≤ N) :
    aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p * RatFunc.X ^ N =
      algebraMap K[X] (RatFunc K) (reflect N (p.comp (X + C c))) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X : RatFunc K)⁻¹ := invertibleOfNonzero (inv_ne_zero hX)
  have h := eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ N
    (p.comp (X + C c)) (by rw [natDegree_shift]; exact hp)
  rw [invOf_eq_inv, inv_inv, inv_pow] at h
  have h1 : eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ (p.comp (X + C c)) =
      aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p := by
    rw [← aeval_def, aeval_comp]
    simp [RatFunc.algebraMap_eq_C]
  have h2 : eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K) (reflect N (p.comp (X + C c))) =
      algebraMap K[X] (RatFunc K) (reflect N (p.comp (X + C c))) := by
    rw [← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]
  rw [← h1, ← h2, ← h]
  field_simp

private theorem aeval_shift_ne_zero (c : K) {p : K[X]} (hp : p ≠ 0) :
    aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p ≠ 0 := by
  intro h0
  have h := aeval_shift c p (le_refl p.natDegree)
  rw [h0, zero_mul] at h
  have h3 : reflect p.natDegree (p.comp (X + C c)) = 0 :=
    RatFunc.algebraMap_injective K (by rw [← h, map_zero])
  rw [reflect_eq_zero_iff] at h3
  have h4 := coeff_shift_natDegree p c
  rw [h3, coeff_zero] at h4
  exact hp (leadingCoeff_eq_zero.1 h4.symm)

private def sub (c : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c)) (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact aeval_shift_ne_zero c (nonZeroDivisors.ne_zero hp))

private theorem sub_apply (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : sub c f = tr c f := by
  have hX : (RatFunc.X : RatFunc K) ^ tN f ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [sub, RatFunc.liftAlgHom_apply, ← mul_div_mul_right _ _ hX,
    aeval_shift c f.num (le_max_left _ _), aeval_shift c f.denom (le_max_right _ _), tr, tnum, tden,
    map_mul, map_mul]
  have hu : algebraMap K[X] (RatFunc K) (C (f.denom.eval c)⁻¹) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective K), C_eq_zero]
    exact inv_ne_zero hc
  rw [mul_div_mul_left _ _ hu]

private theorem sub_X (c : K) : sub c RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c := by
  rw [sub, RatFunc.liftAlgHom_apply]
  simp

private theorem sub_range (c : K) : (sub c).fieldRange = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff]
  rintro x rfl
  refine ⟨(RatFunc.X - RatFunc.C c)⁻¹, ?_⟩
  show sub c _ = _
  rw [map_inv₀, map_sub, sub_X, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  simp

private theorem tr_gen (c : K) (f g : RatFunc K) (hf : f.denom.eval c ≠ 0)
    (hg : g.denom.eval c ≠ 0) (h : Gen f g) : Gen (tr c f) (tr c g) := by
  rw [Gen] at h ⊢
  have : ({tr c f, tr c g} : Set (RatFunc K)) = sub c '' {f, g} := by
    rw [Set.image_pair, sub_apply c f hf, sub_apply c g hg]
  rw [this, ← IntermediateField.adjoin_map, h, ← AlgHom.fieldRange_eq_map, sub_range]

end

theorem Curve.normal' {k ℓ : ℕ} (C : Curve k ℓ) :
    ∃ N : Normal k ℓ, (Gen C.f C.g → Gen N.f N.g) ∧
      (RatData k ℓ C.f C.g → RatData k ℓ N.f N.g) := by
  classical
  by_cases hG : GoodInf k ℓ C.f C.g
  · refine ⟨⟨C.f, C.g, C.bad_fin, ?_, hG, C.vals⟩, id, id⟩
    have := C.bad_card
    simp only [badCount, hG, reduceIte] at this
    omega
  have hcard : (Bad k ℓ C.f C.g).ncard ≤ 1 := by
    have := C.bad_card
    simp only [badCount, hG, reduceIte] at this
    omega
  have hinf : (ratPts : Set K).Infinite :=
    Set.infinite_range_of_injective (algebraMap ℚ K).injective
  obtain ⟨c, hcr, hcB⟩ := (hinf.sdiff C.bad_fin).nonempty
  have hcf : C.f.denom.eval c ≠ 0 := fun h => hcB (Or.inl h)
  have hcg : C.g.denom.eval c ≠ 0 := fun h => hcB (Or.inr (Or.inl h))
  have hcm : Marked k C.f c ↔ Marked ℓ C.g c := by
    by_contra h
    exact hcB (Or.inr (Or.inr h))
  have hsub : Bad k ℓ (tr c C.f) (tr c C.g) ⊆
      insert 0 ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g) := by
    intro s hs
    by_cases h0 : s = 0
    · exact Or.inl h0
    · refine Or.inr ⟨s⁻¹ + c, ?_, by simp⟩
      simpa only [Bad, Set.mem_ofPred_eq, tr_isPole c _ hcf h0, tr_isPole c _ hcg h0,
        tr_marked k c _ hcf h0, tr_marked ℓ c _ hcg h0] using hs
  have hfin' : (insert 0 ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g)).Finite :=
    (C.bad_fin.image _).insert 0
  have vals : ∀ S S' : Set K, (∀ τ ∈ S, τ ≠ c → (τ - c)⁻¹ ∈ S') →
      (Values k ℓ C.f C.g S).Infinite → (Values k ℓ (tr c C.f) (tr c C.g) S').Infinite := by
    intro S S' hS hV
    have hT : ({q : ℕ × ℕ | (q.1 : K) = val C.f c ∧ (q.2 : K) = val C.g c}).Subsingleton := by
      rintro ⟨a, b⟩ ⟨h1, h2⟩ ⟨a', b'⟩ ⟨h1', h2'⟩
      have e1 : a = a' := Nat.cast_injective (R := K) (h1.trans h1'.symm)
      have e2 : b = b' := Nat.cast_injective (R := K) (h2.trans h2'.symm)
      rw [e1, e2]
    refine (hV.sdiff hT.finite).mono ?_
    rintro q ⟨⟨h1, h2, τ, hτS, hpf, hpg, hvf, hvg⟩, hq⟩
    have hτc : τ ≠ c := by
      rintro rfl
      exact hq ⟨hvf.symm, hvg.symm⟩
    have hs : (τ - c)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hτc)
    have e : ((τ - c)⁻¹)⁻¹ + c = τ := by rw [inv_inv]; ring
    refine ⟨h1, h2, (τ - c)⁻¹, hS τ hτS hτc, ?_, ?_, ?_, ?_⟩
    · rw [tr_isPole c _ hcf hs, e]; exact hpf
    · rw [tr_isPole c _ hcg hs, e]; exact hpg
    · rw [tr_val c _ hcf hs, e]; exact hvf
    · rw [tr_val c _ hcg hs, e]; exact hvg
  refine ⟨⟨tr c C.f, tr c C.g, hfin'.subset hsub, ?_, ⟨tr_regInf c _ hcf, tr_regInf c _ hcg, ?_⟩,
    vals Set.univ Set.univ (fun _ _ _ => trivial) C.vals⟩, tr_gen c _ _ hcf hcg, ?_⟩
  · have h1 := Set.ncard_le_ncard hsub hfin'
    have h2 := Set.ncard_insert_le (0 : K) ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g)
    have h3 := Set.ncard_image_le (f := fun τ => (τ - c)⁻¹) C.bad_fin
    omega
  · rw [tr_markedInf k c _ hcf, tr_markedInf ℓ c _ hcg]
    exact hcm
  · rintro ⟨hf, hg, hv⟩
    refine ⟨tr_isRat c _ hcf hcr hf, tr_isRat c _ hcg hcr hg, vals ratPts ratPts ?_ hv⟩
    obtain ⟨c₀, rfl⟩ := hcr
    rintro _ ⟨a, rfl⟩ -
    exact ⟨(a - c₀)⁻¹, by rw [map_inv₀, map_sub]⟩

end JSP773.Glue
