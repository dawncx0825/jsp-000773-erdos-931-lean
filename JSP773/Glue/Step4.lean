import JSP773.Glue.TwoConj

/-! # Step 4: classification by the pole set; one pole ⇒ `OnePoleData` -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four OAI.NumberTheory.Transcendence

private lemma cx_rat (q : ℚ) : (cx (algebraMap ℚ K q)).im = 0 := by
  have h : toQbar (algebraMap ℚ K q) = algebraMap ℚ qbar q := toQbar.commutes q
  have h2 : ((algebraMap ℚ qbar q : qbar) : ℂ) = (q : ℂ) := by
    rw [← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; simp
  rw [cx, h, h2]; simp

private lemma isRealPoly_map (P : ℚ[X]) : IsRealPoly (P.map (algebraMap ℚ K)) := by
  intro i
  rw [coeff_map]
  exact cx_rat _

/-- A denominator all of whose roots equal `p` is a power of `X - C p`. -/
private lemma denom_eq_pow {h : RatFunc K} {p : K} (hp : ∀ τ, IsPole h τ → τ = p) :
    h.denom = (X - C p) ^ h.denom.natDegree := by
  have hs : h.denom.Splits := IsAlgClosed.splits h.denom
  have e := hs.eq_prod_roots_of_monic (RatFunc.monic_denom h)
  have hr : h.denom.roots = Multiset.replicate (Multiset.card h.denom.roots) p := by
    refine Multiset.eq_replicate.2 ⟨rfl, fun b hb => hp b ?_⟩
    exact (mem_roots'.1 hb).2
  have e2 : h.denom = (X - C p) ^ (Multiset.card h.denom.roots) := by
    conv_lhs => rw [e, hr]
    simp
  have : h.denom.natDegree = Multiset.card h.denom.roots := by
    conv_lhs => rw [e2]
    simp
  rw [this]; exact e2

private lemma pole_rat {h : RatFunc K} {p : K} (hr : IsRat h) (hp : ∀ τ, IsPole h τ → τ = p)
    (hpole : IsPole h p) : p ∈ ratPts := by
  have e := denom_eq_pow hp
  set a := h.denom.natDegree with ha
  have ha1 : 1 ≤ a := by
    by_contra hlt
    have h0 : a = 0 := by omega
    have : h.denom.eval p = 1 := by rw [e, h0]; simp
    rw [IsPole, this] at hpole
    exact one_ne_zero hpole
  obtain ⟨c, hc⟩ := hr.2 (a - 1)
  have hco : h.denom.coeff (a - 1) = -p * (a : K) := by
    rw [e, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have h1 : a - (a - 1) = 1 := by omega
    have h2 : a.choose (a - 1) = a := by
      rw [hb, Nat.add_sub_cancel, Nat.choose_succ_self_right]
    rw [h1, pow_one, h2]
  have ha0 : (a : K) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  refine ⟨-c / a, ?_⟩
  have : p = -(h.denom.coeff (a - 1)) / (a : K) := by rw [hco]; field_simp
  rw [this, ← hc]; simp

/-- The chart `s = 1/(t - p)` turns `h` into a polynomial with rational coefficients. -/
private lemma chart {h : RatFunc K} (hr : IsRat h) (hreg : RegInf h) {p0 : ℚ}
    (hp : ∀ τ, IsPole h τ → τ = algebraMap ℚ K p0) :
    ∃ H0 : ℚ[X], (∀ t, t ≠ algebraMap ℚ K p0 → ¬ IsPole h t ∧
        val h t = (H0.map (algebraMap ℚ K)).eval (t - algebraMap ℚ K p0)⁻¹) ∧
      (H0.map (algebraMap ℚ K)).eval 0 = valInf h := by
  set p : K := algebraMap ℚ K p0 with hpdef
  have e := denom_eq_pow hp
  set a := h.denom.natDegree with ha
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℚ[X], n0.map (algebraMap ℚ K) = h.num :=
    (lifts_iff_coeff_lifts _).2 hr.1
  have hdeg : (taylor p h.num).natDegree ≤ a := by rw [natDegree_taylor]; exact hreg
  have hmap : (reflect a (taylor p0 n0)).map (algebraMap ℚ K) = reflect a (taylor p h.num) := by
    rw [← reflect_map, map_taylor, hn0]
  refine ⟨reflect a (taylor p0 n0), ?_, ?_⟩
  · intro t ht
    have hx : t - p ≠ 0 := sub_ne_zero.2 ht
    have hden : h.denom.eval t = (t - p) ^ a := by rw [e]; simp
    refine ⟨?_, ?_⟩
    · rw [IsPole, hden]; exact pow_ne_zero _ hx
    · rw [hmap, val, hden]
      let _ : Invertible (t - p) := invertibleOfNonzero hx
      have key := eval₂_reflect_mul_pow (RingHom.id K) (t - p) a (taylor p h.num) hdeg
      rw [invOf_eq_inv, eval₂_id, eval₂_id, taylor_eval, sub_add_cancel] at key
      rw [← key]
      field_simp
  · rw [hmap, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le a), Nat.sub_zero,
      valInf, (RatFunc.monic_denom h).leadingCoeff, div_one]
    rcases lt_or_eq_of_le hdeg with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt]
      rwa [natDegree_taylor] at hlt
    · have h1 : (taylor p h.num).coeff a = (taylor p h.num).leadingCoeff := by
        rw [leadingCoeff, heq]
      rw [h1, leadingCoeff_taylor, leadingCoeff]
      rw [natDegree_taylor] at heq
      rw [heq]

private lemma numPoly_eval_zero_iff (k : ℕ) (F : K[X]) (s : K) :
    (numPoly k 0 0 F).eval s = 0 ↔ ∃ i ∈ Finset.Icc 1 k, F.eval s = -(i : K) := by
  simp only [numPoly, eval_prod, Finset.prod_eq_zero_iff, eval_add, eval_C,
    pow_zero, mul_one, add_eq_zero_iff_eq_neg]

private lemma ev_pos (F G : ℝ[X]) (hlt : G.natDegree < F.natDegree) :
    ∃ R : ℝ, ∀ s, R ≤ s → 0 < (F * (F - G)).eval s := by
  have hF : F ≠ 0 := by rintro rfl; simp at hlt
  have hd : (F - G).natDegree = F.natDegree := natDegree_sub_eq_left_of_natDegree_lt hlt
  have hl : (F - G).leadingCoeff = F.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)
  have hFG : F - G ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hl
    exact hF (leadingCoeff_eq_zero.1 hl.symm)
  have hnd : 0 < (F * (F - G)).natDegree := by rw [natDegree_mul hF hFG, hd]; omega
  have hlc : 0 ≤ (F * (F - G)).leadingCoeff := by
    rw [leadingCoeff_mul, hl]; exact mul_self_nonneg _
  have ht := tendsto_atTop_of_leadingCoeff_nonneg (F * (F - G))
    (natDegree_pos_iff_degree_pos.1 hnd) hlc
  exact Filter.eventually_atTop.1 (ht.eventually_gt_atTop 0)

private lemma finite_of_deg_lt (F0 G0 : ℚ[X]) (hlt : G0.natDegree < F0.natDegree) :
    {q : ℕ × ℕ | q.1 ≤ q.2 ∧ ∃ s : ℚ, F0.eval s = q.1 ∧ G0.eval s = q.2}.Finite := by
  set Fr : ℝ[X] := F0.map (algebraMap ℚ ℝ) with hFr
  set Gr : ℝ[X] := G0.map (algebraMap ℚ ℝ) with hGr
  have hlt' : Gr.natDegree < Fr.natDegree := by rwa [hFr, hGr, natDegree_map, natDegree_map]
  obtain ⟨R1, hR1⟩ := ev_pos Fr Gr hlt'
  have hX : (-X : ℝ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  obtain ⟨R2, hR2⟩ := ev_pos (Fr.comp (-X)) (Gr.comp (-X))
    (by rw [natDegree_comp, natDegree_comp, hX, mul_one, mul_one]; exact hlt')
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (Gr.continuous.continuousOn (s := Set.Icc (-R2) R1))
  refine ((Finset.range (⌊M⌋₊ + 1) ×ˢ Finset.range (⌊M⌋₊ + 1)).finite_toSet).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, s, hx, hy⟩
  simp only at hxy hx hy
  have ex : Fr.eval (s : ℝ) = x := by
    have := eval_map_apply (algebraMap ℚ ℝ) (p := F0) s
    rw [hFr]; simpa [hx] using this
  have ey : Gr.eval (s : ℝ) = y := by
    have := eval_map_apply (algebraMap ℚ ℝ) (p := G0) s
    rw [hGr]; simpa [hy] using this
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hle : (x : ℝ) * (x - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
  have h1 : (s : ℝ) < R1 := by
    by_contra h
    have := hR1 s (not_lt.1 h)
    rw [eval_mul, eval_sub, ex, ey] at this
    linarith
  have h2 : -(s : ℝ) < R2 := by
    by_contra h
    have := hR2 (-(s : ℝ)) (not_lt.1 h)
    rw [eval_mul, eval_sub, eval_comp, eval_comp, eval_neg, eval_X, neg_neg, ex, ey] at this
    linarith
  have hyM : (y : ℝ) ≤ M := by
    rw [← ey]
    exact hM ⟨(s : ℝ), ⟨by linarith, h1.le⟩, rfl⟩
  have hyn : y ≤ ⌊M⌋₊ := Nat.le_floor hyM
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

theorem one_pole {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hcore : IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) {p : K} (hP : poles N.f N.g = {p}) : False := by
  have hpf : ∀ τ, IsPole N.f τ → τ = p := fun τ h => by
    have : τ ∈ poles N.f N.g := Or.inl h
    rw [hP] at this; exact this
  have hpg : ∀ τ, IsPole N.g τ → τ = p := fun τ h => by
    have : τ ∈ poles N.f N.g := Or.inr h
    rw [hP] at this; exact this
  have hpp : p ∈ poles N.f N.g := by rw [hP]; rfl
  have hprat : p ∈ ratPts := by
    rcases hpp with h | h
    · exact pole_rat hrat.1 hpf h
    · exact pole_rat hrat.2.1 hpg h
  obtain ⟨p0, rfl⟩ := hprat
  obtain ⟨F0, hF, hF0⟩ := chart hrat.1 N.inf.1 hpf
  obtain ⟨G0, hG, hG0⟩ := chart hrat.2.1 N.inf.2.1 hpg
  set p : K := algebraMap ℚ K p0 with hpdef
  set F : K[X] := F0.map (algebraMap ℚ K) with hFdef
  set G : K[X] := G0.map (algebraMap ℚ K) with hGdef
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  -- non-poles are different from `p`
  have hne : ∀ τ, ¬ IsPole N.f τ → ¬ IsPole N.g τ → τ ≠ p := by
    rintro τ h1 h2 rfl
    rcases hpp with h | h
    · exact h1 h
    · exact h2 h
  -- (e) matching
  have hsub : xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G) ⊆
      (fun t => (t - p)⁻¹) '' (Bad k ℓ N.f N.g \ {p}) := by
    intro s hs
    have hs' : ¬ ((numPoly k 0 0 F).eval s = 0 ↔ (numPoly ℓ 0 0 G).eval s = 0) := by
      rcases hs with h | h <;> tauto
    rw [numPoly_eval_zero_iff, numPoly_eval_zero_iff] at hs'
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [hF0, hG0] at hs'
      exact hs' N.inf.2.2
    have ht : p + s⁻¹ ≠ p := by simpa using hs0
    refine ⟨p + s⁻¹, ⟨?_, ht⟩, by simp⟩
    have e1 := hF _ ht
    have e2 := hG _ ht
    have hsimp : (p + s⁻¹ - p)⁻¹ = s := by simp
    rw [hsimp] at e1 e2
    refine Or.inr (Or.inr ?_)
    intro hiff
    apply hs'
    rw [← e1.2, ← e2.2]
    constructor
    · intro h
      exact (hiff.1 ⟨e1.1, h⟩).2
    · intro h
      exact (hiff.2 ⟨e2.1, h⟩).2
  have hpBad : p ∈ Bad k ℓ N.f N.g := by
    rcases hpp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hfinD : (Bad k ℓ N.f N.g \ {p}).Finite := N.bad_fin.subset Set.sdiff_subset
  have hfinI := hfinD.image (fun t => (t - p)⁻¹)
  have hxfin : (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).Finite := hfinI.subset hsub
  have hxcard : (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).ncard ≤ 1 := by
    calc _ ≤ ((fun t => (t - p)⁻¹) '' (Bad k ℓ N.f N.g \ {p})).ncard :=
          Set.ncard_le_ncard hsub hfinI
      _ ≤ (Bad k ℓ N.f N.g \ {p}).ncard := Set.ncard_image_le hfinD
      _ = (Bad k ℓ N.f N.g).ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpBad
      _ ≤ 1 := by have := N.bad_card; omega
  -- values come from the chart
  have hval : ∀ S : Set K, ∀ q ∈ Values k ℓ N.f N.g S, ∃ τ ∈ S, τ ≠ p ∧
      F.eval (τ - p)⁻¹ = q.1 ∧ G.eval (τ - p)⁻¹ = q.2 := by
    rintro S q ⟨-, -, τ, hτS, h1, h2, hx, hy⟩
    have hτ := hne τ h1 h2
    exact ⟨τ, hτS, hτ, by rw [← (hF τ hτ).2, hx], by rw [← (hG τ hτ).2, hy]⟩
  -- (f) infinitely many parameters
  have hinf : {τ : K | ∃ x y : ℕ, F.eval τ = x ∧ G.eval τ = y ∧ x + k ≤ y ∧
      (blk k x).primeFactors = (blk ℓ y).primeFactors}.Infinite := by
    intro hfin
    refine N.vals ((hfin.biUnion (t := fun s => {q : ℕ × ℕ | (q.1 : K) = F.eval s ∧
      (q.2 : K) = G.eval s}) ?_).subset ?_)
    · intro s _
      refine Set.Subsingleton.finite ?_
      rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩
      simp only at h1 h2 h1' h2'
      rw [Nat.cast_injective (h1.trans h1'.symm), Nat.cast_injective (h2.trans h2'.symm)]
    · intro q hq
      obtain ⟨τ, -, -, e1, e2⟩ := hval _ q hq
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨(τ - p)⁻¹, ⟨q.1, q.2, e1, e2, hq.1, hq.2.1⟩, e1.symm, e2.symm⟩
  -- (d) degree comparison
  have hdeg : F.natDegree ≤ G.natDegree := by
    by_contra hlt
    rw [hFdef, hGdef, natDegree_map, natDegree_map, not_le] at hlt
    refine hrat.2.2 ((finite_of_deg_lt F0 G0 hlt).subset ?_)
    intro q hq
    obtain ⟨τ, ⟨t0, rfl⟩, -, e1, e2⟩ := hval _ q hq
    refine ⟨by have := hq.1; omega, (t0 - p0)⁻¹, ?_, ?_⟩
    · apply hinj
      have : (algebraMap ℚ K t0 - p)⁻¹ = algebraMap ℚ K (t0 - p0)⁻¹ := by
        rw [hpdef]; simp
      rw [this, hFdef, eval_map_apply] at e1
      rw [e1]; simp
    · apply hinj
      have : (algebraMap ℚ K t0 - p)⁻¹ = algebraMap ℚ K (t0 - p0)⁻¹ := by
        rw [hpdef]; simp
      rw [this, hGdef, eval_map_apply] at e2
      rw [e2]; simp
  -- (c) `F` is not constant
  have hpos : 1 ≤ F.natDegree := by
    by_contra hlt
    have hF0' : F.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ : ∃ c, F = C c := ⟨_, eq_C_of_natDegree_eq_zero hF0'⟩
    have hGpos : 1 ≤ G.natDegree := by
      by_contra hlt'
      have hG0' : G.natDegree = 0 := by omega
      obtain ⟨d, hd⟩ : ∃ d, G = C d := ⟨_, eq_C_of_natDegree_eq_zero hG0'⟩
      refine N.vals (Set.Subsingleton.finite ?_)
      intro q hq q' hq'
      obtain ⟨τ, -, -, e1, e2⟩ := hval _ q hq
      obtain ⟨τ', -, -, e1', e2'⟩ := hval _ q' hq'
      rw [hc, eval_C] at e1 e1'
      rw [hd, eval_C] at e2 e2'
      exact Prod.ext (Nat.cast_injective (e1.symm.trans e1')) (Nat.cast_injective (e2.symm.trans e2'))
    have hGj : ∀ j : ℕ, (G + C (j : K)).natDegree = G.natDegree := fun j => natDegree_add_C
    have hroot : ∀ j : ℕ, ∃ s, G.eval s = -(j : K) := by
      intro j
      have hd : (G + C (j : K)).degree ≠ 0 := by
        intro h
        have := natDegree_eq_zero_iff_degree_le_zero.2 h.le
        rw [hGj] at this; omega
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
      refine ⟨s, ?_⟩
      have : G.eval s + (j : K) = 0 := by simpa [IsRoot] using hs
      exact eq_neg_of_add_eq_zero_left this
    have hA : ∀ s, (numPoly k 0 0 F).eval s = 0 ↔ ∃ i ∈ Finset.Icc 1 k, c = -(i : K) := by
      intro s; rw [numPoly_eval_zero_iff, hc, eval_C]
    by_cases hZ : ∃ i ∈ Finset.Icc 1 k, c = -(i : K)
    · -- every point outside the zeros of `∏ (G + j)` is unmatched
      have hBfin : {s : K | (numPoly ℓ 0 0 G).eval s = 0}.Finite := by
        have : {s : K | (numPoly ℓ 0 0 G).eval s = 0} ⊆
            ⋃ j ∈ (Finset.Icc 1 ℓ : Set ℕ), {s : K | (G + C (j : K)).IsRoot s} := by
          intro s hs
          rw [Set.mem_ofPred_eq, numPoly_eval_zero_iff] at hs
          obtain ⟨j, hj, hjs⟩ := hs
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨j, hj, by simp [IsRoot, hjs]⟩
        refine ((Finset.finite_toSet _).biUnion fun j _ => ?_).subset this
        refine finite_setOfPred_isRoot ?_
        intro h
        have := hGj j
        rw [h, natDegree_zero] at this; omega
      have huniv : (Set.univ : Set K) ⊆
          xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G) ∪ {s : K | (numPoly ℓ 0 0 G).eval s = 0} := by
        intro s _
        by_cases h : (numPoly ℓ 0 0 G).eval s = 0
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨(hA s).2 hZ, h⟩)
      exact Set.infinite_univ ((hxfin.union hBfin).subset huniv)
    · obtain ⟨s1, hs1⟩ := hroot 1
      obtain ⟨s2, hs2⟩ := hroot 2
      have m1 : s1 ∈ xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G) :=
        Or.inr ⟨fun h => hZ ((hA s1).1 h),
          (numPoly_eval_zero_iff ℓ G s1).2 ⟨1, by simp; omega, hs1⟩⟩
      have m2 : s2 ∈ xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G) :=
        Or.inr ⟨fun h => hZ ((hA s2).1 h),
          (numPoly_eval_zero_iff ℓ G s2).2 ⟨2, by simp; omega, hs2⟩⟩
      have := (Set.ncard_le_one hxfin).1 hxcard s1 m1 s2 m2
      rw [this, hs2] at hs1
      norm_num at hs1
  exact hcore.1.false
    ⟨F, G, isRealPoly_map F0, isRealPoly_map G0, hpos, hdeg, ⟨hxfin, hxcard⟩, hinf⟩

set_option linter.unusedVariables false in
/-- The pole set has one or two points. -/
theorem poles_cases {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : Normal k ℓ) (hrat : RatData k ℓ N.f N.g) :
    (∃ p, poles N.f N.g = {p}) ∨ ∃ p q, p ≠ q ∧ poles N.f N.g = {p, q} := by
  have hsub : poles N.f N.g ⊆ Bad k ℓ N.f N.g := by
    rintro τ (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hfin : (poles N.f N.g).Finite := N.bad_fin.subset hsub
  have hcard : (poles N.f N.g).ncard ≤ 2 := (Set.ncard_le_ncard hsub N.bad_fin).trans N.bad_card
  have hne : (poles N.f N.g).ncard ≠ 0 := by
    intro h0
    have hempty : poles N.f N.g = ∅ := (Set.ncard_eq_zero hfin).1 h0
    have const : ∀ h : RatFunc K, RegInf h → (∀ τ, ¬ IsPole h τ) →
        ∀ τ, val h τ = h.num.coeff 0 := by
      intro h hreg hnp τ
      have hd : h.denom.degree = 0 := by
        by_contra hd
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_root h.denom hd
        exact hnp x hx
      have hd' : h.denom.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.2 hd.le
      have h1 : h.denom = 1 := by
        have := (RatFunc.monic_denom h)
        exact this.natDegree_eq_zero.1 hd'
      have hn : h.num.natDegree = 0 := by
        have : h.num.natDegree ≤ 0 := hd' ▸ hreg
        omega
      rw [val, h1, eval_one, div_one, eq_C_of_natDegree_eq_zero hn]
      simp
    have hf := const N.f N.inf.1 (fun τ hτ => by
      have : τ ∈ poles N.f N.g := Or.inl hτ
      rw [hempty] at this; exact this)
    have hg := const N.g N.inf.2.1 (fun τ hτ => by
      have : τ ∈ poles N.f N.g := Or.inr hτ
      rw [hempty] at this; exact this)
    refine N.vals (Set.Subsingleton.finite ?_)
    rintro ⟨x, y⟩ ⟨-, -, τ, -, -, -, hx, hy⟩ ⟨x', y'⟩ ⟨-, -, τ', -, -, -, hx', hy'⟩
    simp only at hx hy hx' hy'
    rw [hf] at hx hx'
    rw [hg] at hy hy'
    have e1 : (x : K) = x' := hx.symm.trans hx'
    have e2 : (y : K) = y' := hy.symm.trans hy'
    rw [Nat.cast_injective e1, Nat.cast_injective e2]
  have : (poles N.f N.g).ncard = 1 ∨ (poles N.f N.g).ncard = 2 := by omega
  rcases this with h | h
  · exact Or.inl (Set.ncard_eq_one.1 h)
  · exact Or.inr (Set.ncard_eq_two.1 h)

theorem classify {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hcore : IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) : False := by
  rcases poles_cases hℓ N hrat with ⟨p, hP⟩ | ⟨p, q, hpq, hP⟩
  · exact one_pole hℓ hk hcore N hrat hP
  · by_cases h : p ∈ ratPts ∧ q ∈ ratPts
    · exact two_rat hℓ hk N hrat hpq hP h.1 h.2
    · exact two_conj hℓ hk hcore N hrat hpq hP (by tauto)

end JSP773.Glue
