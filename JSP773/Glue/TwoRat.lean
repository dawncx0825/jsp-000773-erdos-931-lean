import JSP773.Glue.Basic

/-! # Two rational poles: only finitely many solution values (integrality) -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

/-- Poles of `f` or `g`. -/
def poles (f g : RatFunc K) : Set K := {τ | IsPole f τ ∨ IsPole g τ}

/-- Integrality over `ℚ`: if `P(r) / ((r-p)^a (r-q)^b)` is an integer, `a ≥ 1`, `deg P ≤ a + b`,
`P(p) ≠ 0`, then the numerator of `u = (r-p)/(r-q)` divides a fixed nonzero integer. -/
private lemma num_bound (P : ℚ[X]) (p q : ℚ) (a b : ℕ) (ha : 1 ≤ a)
    (hdeg : P.natDegree ≤ a + b) (hP : P.eval p ≠ 0) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ q → ∀ x : ℤ, P.eval r = x * (r - p) ^ a * (r - q) ^ b →
      IsFractionRing.num ℤ ((r - p) / (r - q)) ∣ M := by
  classical
  let G : ℚ[X] := ∑ j ∈ Finset.range (a + b + 1),
    C (P.coeff j) * (C q * X - C p) ^ j * (X - 1) ^ (a + b - j)
  obtain ⟨d, hd, hZ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) G
  set Z : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G with hZdef
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  set c : ℚ := (q - p) ^ (a + b) with hc
  have hG0 : G.coeff 0 = (-1) ^ (a + b) * P.eval p := by
    rw [coeff_zero_eq_eval_zero, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), eval_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, mul_zero, zero_sub]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj'
    rw [hm, Nat.add_sub_cancel_left, neg_pow p j]
    ring
  have hZ0 : ((Z.coeff 0 : ℤ) : ℚ) = d * G.coeff 0 := by
    have := congrArg (fun R : ℚ[X] => R.coeff 0) hZ
    simpa [coeff_map, zsmul_eq_mul] using this
  refine ⟨Z.coeff 0 * c.den, ?_, ?_⟩
  · have h1 : Z.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, hG0] at hZ0
      have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
      have h2 : ((-1 : ℚ)) ^ (a + b) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_ne_zero this (mul_ne_zero h2 hP)) (by simpa using hZ0.symm)
    exact mul_ne_zero h1 (by exact_mod_cast c.den_ne_zero)
  · intro r hr x hx
    have hrq : r - q ≠ 0 := sub_ne_zero.mpr hr
    obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (r - p) / (r - q) := ⟨_, rfl⟩
    rw [← hu]
    have h1 : r - p = u * (r - q) := by rw [hu]; field_simp
    have h2 : q - p = (u - 1) * (r - q) := by rw [sub_mul, ← h1]; ring
    have h3 : q * u - p = r * (u - 1) := by linear_combination h1
    have hGu : G.eval u = x * c * u ^ a := by
      have e1 : G.eval u = (u - 1) ^ (a + b) * P.eval r := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj'
        rw [hm, Nat.add_sub_cancel_left, h3, mul_pow]
        ring
      rw [e1, hx, hc, h2, h1]
      generalize u - 1 = w
      generalize r - q = t
      ring
    let W : ℤ[X] := Z * C (c.den : ℤ) - C (x * c.num * d) * X ^ a
    have hW : aeval u W = 0 := by
      have hZu : aeval u Z = d * G.eval u := by
        rw [aeval_def, eval₂_eq_eval_map, hZ]
        simp [zsmul_eq_mul]
      have hcn : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
      simp only [W, map_sub, map_mul, aeval_C, map_pow, aeval_X, hZu, hGu]
      simp only [eq_intCast, Int.cast_natCast, hcn]
      ring
    have hdiv := num_dvd_of_is_root hW
    have hW0 : W.coeff 0 = Z.coeff 0 * c.den := by
      have ha0 : a ≠ 0 := by omega
      simp [W, coeff_X_pow, mul_coeff_zero, Ne.symm ha0]
    rwa [hW0] at hdiv

/-- One function with rational coefficients, regular at `∞`, poles inside `{p, q}` and a pole at
`p`: natural-number values at rational parameters force a bounded numerator of `(r-p)/(r-q)`. -/
private lemma pole_bound (h : RatFunc K) (hr : IsRat h) (hreg : RegInf h) (p q : ℚ) (hpq : p ≠ q)
    (hpoles : ∀ τ, IsPole h τ → τ = algebraMap ℚ K p ∨ τ = algebraMap ℚ K q)
    (hp : IsPole h (algebraMap ℚ K p)) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ q → ¬ IsPole h (algebraMap ℚ K r) → ∀ x : ℕ,
      val h (algebraMap ℚ K r) = x → IsFractionRing.num ℤ ((r - p) / (r - q)) ∣ M := by
  classical
  set p' : K := algebraMap ℚ K p with hp'
  set q' : K := algebraMap ℚ K q with hq'
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have hpq' : p' ≠ q' := fun e => hpq (hinj e)
  have hden0 : h.denom ≠ 0 := h.monic_denom.ne_zero
  -- factor the denominator
  obtain ⟨a, b, hden⟩ : ∃ a b : ℕ, h.denom = (X - C p') ^ a * (X - C q') ^ b := by
    set s := h.denom.roots with hs
    have hprod : h.denom = (s.map fun r => X - C r).prod :=
      (IsAlgClosed.splits h.denom).eq_prod_roots_of_monic h.monic_denom
    have hmem : ∀ τ ∈ s, τ = p' ∨ τ = q' := fun τ hτ => hpoles τ ((mem_roots hden0).mp hτ)
    obtain ⟨A, B, hsplit⟩ : ∃ A B : ℕ, s = Multiset.replicate A p' + Multiset.replicate B q' := by
      have e1 := Multiset.filter_add_not (fun τ => τ = p') s
      have e2 : s.filter (fun τ => τ = p') = Multiset.replicate (s.count p') p' :=
        Multiset.filter_eq' s p'
      have e3 : s.filter (fun τ => ¬ τ = p') =
          Multiset.replicate (Multiset.card (s.filter fun τ => ¬ τ = p')) q' := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun τ hτ => ?_⟩
        rw [Multiset.mem_filter] at hτ
        exact (hmem τ hτ.1).resolve_left hτ.2
      exact ⟨_, _, by rw [← e2, ← e3, e1]⟩
    refine ⟨A, B, ?_⟩
    rw [hprod, hsplit]
    simp [Multiset.map_add, Multiset.map_replicate, Multiset.prod_replicate]
  have ha : 1 ≤ a := by
    by_contra hcon
    have ha0 : a = 0 := by omega
    have : h.denom.eval p' = 0 := hp
    rw [hden, ha0] at this
    simp [sub_eq_zero, hpq'] at this
  -- rational numerator
  obtain ⟨P, hPmap⟩ : ∃ P : ℚ[X], P.map (algebraMap ℚ K) = h.num :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr hr.1)
  have hev : ∀ r : ℚ, h.num.eval (algebraMap ℚ K r) = algebraMap ℚ K (P.eval r) := by
    intro r
    rw [← hPmap, eval_map, eval₂_at_apply]
  have hdeg : P.natDegree ≤ a + b := by
    have h1 : h.num.natDegree ≤ h.denom.natDegree := hreg
    have h2 : h.denom.natDegree ≤ a + b := by
      rw [hden]
      refine (natDegree_mul_le).trans (Nat.add_le_add ?_ ?_) <;>
        exact (natDegree_pow_le).trans (by simp)
    have h3 : P.natDegree = h.num.natDegree := by
      rw [← hPmap, natDegree_map]
    omega
  have hPp : P.eval p ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := h.isCoprime_num_denom
    have := congrArg (fun R : K[X] => R.eval p') huv
    have hd : h.denom.eval p' = 0 := hp
    have hn : h.num.eval p' = 0 := by rw [hp', hev, h0, map_zero]
    simp [hd, hn] at this
  obtain ⟨M, hM0, hM⟩ := num_bound P p q a b ha hdeg hPp
  refine ⟨M, hM0, fun r hrq hnp x hx => hM r hrq x ?_⟩
  have hd : h.denom.eval (algebraMap ℚ K r) ≠ 0 := hnp
  have hx' : h.num.eval (algebraMap ℚ K r) = x * h.denom.eval (algebraMap ℚ K r) := by
    have : h.num.eval (algebraMap ℚ K r) / h.denom.eval (algebraMap ℚ K r) = x := hx
    rw [div_eq_iff hd] at this
    exact this
  apply hinj
  rw [← hev, hx', hden]
  simp [hp', hq', mul_assoc]

private lemma finite_dvd (M : ℤ) (hM : M ≠ 0) : {m : ℤ | m ∣ M}.Finite := by
  refine (Set.finite_Icc (-(M.natAbs : ℤ)) M.natAbs).subset fun m hm => ?_
  have := Int.natAbs_le_of_dvd_ne_zero hm hM
  constructor <;> omega

theorem two_rat {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) {p q : K} (hpq : p ≠ q) (hP : poles N.f N.g = {p, q})
    (hp : p ∈ ratPts) (hq : q ∈ ratPts) : False := by
  classical
  obtain ⟨hfr, hgr, hinf⟩ := hrat
  obtain ⟨p0, rfl⟩ := hp
  obtain ⟨q0, rfl⟩ := hq
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have hpq0 : p0 ≠ q0 := fun e => hpq (by rw [e])
  have hpol : ∀ τ, IsPole N.f τ ∨ IsPole N.g τ →
      τ = algebraMap ℚ K p0 ∨ τ = algebraMap ℚ K q0 := by
    intro τ hτ
    have : τ ∈ poles N.f N.g := hτ
    rw [hP] at this
    simpa using this
  -- uniform bound for a pole `a` with other pole `b`
  have key : ∀ a b : ℚ, a ≠ b →
      (∀ τ, IsPole N.f τ ∨ IsPole N.g τ → τ = algebraMap ℚ K a ∨ τ = algebraMap ℚ K b) →
      (IsPole N.f (algebraMap ℚ K a) ∨ IsPole N.g (algebraMap ℚ K a)) →
      ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ b → ¬ IsPole N.f (algebraMap ℚ K r) →
        ¬ IsPole N.g (algebraMap ℚ K r) → ∀ x y : ℕ, val N.f (algebraMap ℚ K r) = x →
        val N.g (algebraMap ℚ K r) = y → IsFractionRing.num ℤ ((r - a) / (r - b)) ∣ M := by
    intro a b hab hsub hpole
    rcases hpole with hpa | hpa
    · obtain ⟨M, hM0, hM⟩ := pole_bound N.f hfr N.inf.1 a b hab (fun τ hτ => hsub τ (Or.inl hτ)) hpa
      exact ⟨M, hM0, fun r hrb hnf _ x _ hx _ => hM r hrb hnf x hx⟩
    · obtain ⟨M, hM0, hM⟩ := pole_bound N.g hgr N.inf.2.1 a b hab
        (fun τ hτ => hsub τ (Or.inr hτ)) hpa
      exact ⟨M, hM0, fun r hrb _ hng _ y _ hy => hM r hrb hng y hy⟩
  have hpmem : algebraMap ℚ K p0 ∈ poles N.f N.g := by rw [hP]; simp
  have hqmem : algebraMap ℚ K q0 ∈ poles N.f N.g := by rw [hP]; simp
  obtain ⟨M1, hM1, hB1⟩ := key p0 q0 hpq0 hpol hpmem
  obtain ⟨M2, hM2, hB2⟩ := key q0 p0 hpq0.symm (fun τ hτ => (hpol τ hτ).symm) hqmem
  -- the finite set of admissible parameters
  let φ : ℤ × ℤ → ℚ := fun mn =>
    (q0 * ((mn.1 : ℚ) / mn.2) - p0) / ((mn.1 : ℚ) / mn.2 - 1)
  have hfinR : (φ '' ({m : ℤ | m ∣ M1} ×ˢ {n : ℤ | n ∣ M2})).Finite :=
    ((finite_dvd M1 hM1).prod (finite_dvd M2 hM2)).image φ
  have hR : ∀ r : ℚ, r ≠ p0 → r ≠ q0 →
      IsFractionRing.num ℤ ((r - p0) / (r - q0)) ∣ M1 →
      IsFractionRing.num ℤ ((r - q0) / (r - p0)) ∣ M2 →
      r ∈ φ '' ({m : ℤ | m ∣ M1} ×ˢ {n : ℤ | n ∣ M2}) := by
    intro r hrp hrq h1 h2
    have hrp' : r - p0 ≠ 0 := sub_ne_zero.mpr hrp
    have hrq' : r - q0 ≠ 0 := sub_ne_zero.mpr hrq
    set u : ℚ := (r - p0) / (r - q0) with hu
    have hu' : (r - q0) / (r - p0) = u⁻¹ := by rw [hu, inv_div]
    rw [hu'] at h2
    have hu0 : u ≠ 0 := div_ne_zero hrp' hrq'
    set n1 := IsFractionRing.num ℤ u
    set d1 : ℤ := (IsFractionRing.den ℤ u : ℤ) with hd1
    set n2 := IsFractionRing.num ℤ u⁻¹
    set d2 : ℤ := (IsFractionRing.den ℤ u⁻¹ : ℤ) with hd2
    have hd1' : (d1 : ℚ) ≠ 0 := by
      have : d1 ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ u).2
      exact_mod_cast this
    have hd2' : (d2 : ℚ) ≠ 0 := by
      have : d2 ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ u⁻¹).2
      exact_mod_cast this
    have e1 : (n1 : ℚ) / d1 = u := IsFractionRing.mk'_num_den' ℤ u
    have e2 : (n2 : ℚ) / d2 = u⁻¹ := IsFractionRing.mk'_num_den' ℤ u⁻¹
    have hprod : n1 * n2 = d1 * d2 := by
      have : (n1 : ℚ) * n2 = d1 * d2 := by
        have h3 : (n1 : ℚ) = u * d1 := by rw [← e1]; field_simp
        have h4 : (n2 : ℚ) = u⁻¹ * d2 := by rw [← e2]; field_simp
        rw [h3, h4]
        field_simp
      exact_mod_cast this
    have hcop : IsRelPrime n1 d1 := IsFractionRing.num_den_reduced ℤ u
    have hd1n2 : d1 ∣ n2 :=
      hcop.symm.dvd_of_dvd_mul_left (Dvd.intro _ hprod.symm)
    refine ⟨(n1, d1), ⟨h1, hd1n2.trans h2⟩, ?_⟩
    simp only [φ]
    rw [e1]
    have hu1 : u - 1 ≠ 0 := by
      intro h0
      have : u = 1 := sub_eq_zero.mp h0
      rw [hu, div_eq_one_iff_eq hrq'] at this
      exact hpq0 (by linarith)
    rw [div_eq_iff hu1, hu]
    field_simp
    ring
  apply hinf
  refine Set.Finite.subset
    (hfinR.biUnion (t := fun r => {v : ℕ × ℕ | val N.f (algebraMap ℚ K r) = v.1 ∧
      val N.g (algebraMap ℚ K r) = v.2}) ?_) ?_
  · intro r _
    refine Set.Subsingleton.finite ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    simp only at hx hy hx' hy'
    have ex : (x : K) = x' := hx.symm.trans hx'
    have ey : (y : K) = y' := hy.symm.trans hy'
    rw [Nat.cast_inj.mp ex, Nat.cast_inj.mp ey]
  · rintro ⟨x, y⟩ ⟨-, -, τ, ⟨r, rfl⟩, hnf, hng, hx, hy⟩
    have hrp : r ≠ p0 := by
      rintro rfl
      exact (hpmem : _ ∨ _).elim hnf hng
    have hrq : r ≠ q0 := by
      rintro rfl
      exact (hqmem : _ ∨ _).elim hnf hng
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨r, hR r hrp hrq (hB1 r hrq hnf hng x y hx hy) (hB2 r hrp hnf hng x y hx hy), hx, hy⟩

end JSP773.Glue
