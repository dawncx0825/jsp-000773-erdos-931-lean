import JSP773.Glue.Basic

/-! # Step 3 (Galois descent): rational coefficients and rational solution parameters -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

namespace Step3

noncomputable section

/-! ## Functions regular at a point -/

private lemma val_eq_eval (h : RatFunc K) (τ : K) : val h τ = RatFunc.eval (RingHom.id K) τ h := rfl

/-- The subalgebra of rational functions regular at `τ`. -/
def Reg (τ : K) : Subalgebra K (RatFunc K) where
  carrier := {h | h.denom.eval τ ≠ 0}
  mul_mem' := by
    intro a b ha hb hab
    have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) hab
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · exact hb h
  add_mem' := by
    intro a b ha hb hab
    have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) hab
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · exact hb h
  algebraMap_mem' := by
    intro c
    change (RatFunc.denom (algebraMap K (RatFunc K) c)).eval τ ≠ 0
    rw [RatFunc.algebraMap_eq_C, RatFunc.denom_C]
    simp

lemma mem_Reg {τ : K} {h : RatFunc K} : h ∈ Reg τ ↔ h.denom.eval τ ≠ 0 := Iff.rfl

lemma val_add {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) :
    val (a + b) τ = val a τ + val b τ := by
  simp only [val_eq_eval]
  exact RatFunc.eval_add _ _ ha hb

lemma val_mul {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) :
    val (a * b) τ = val a τ * val b τ := by
  simp only [val_eq_eval]
  exact RatFunc.eval_mul _ _ ha hb

lemma val_C (τ c : K) : val (RatFunc.C c) τ = c := by
  simp [val_eq_eval]

/-- Evaluation at `τ` on the regular functions. -/
def evalAt (τ : K) : Reg τ →ₐ[K] K where
  toFun h := val h.1 τ
  map_one' := by simp [val_eq_eval]
  map_mul' a b := val_mul a.2 b.2
  map_zero' := by simp [val_eq_eval]
  map_add' a b := val_add a.2 b.2
  commutes' c := by
    change val (algebraMap K (RatFunc K) c) τ = c
    rw [RatFunc.algebraMap_eq_C, val_C]

lemma evalAt_mk {τ : K} {h : RatFunc K} (hh : h ∈ Reg τ) : evalAt τ ⟨h, hh⟩ = val h τ := rfl

lemma reg_poly (τ : K) (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ Reg τ ∧ val (algebraMap K[X] (RatFunc K) p) τ = p.eval τ := by
  constructor
  · rw [mem_Reg, RatFunc.denom_algebraMap]; simp
  · simp [val]

lemma reg_X (τ : K) : (RatFunc.X : RatFunc K) ∈ Reg τ ∧ val (RatFunc.X : RatFunc K) τ = τ := by
  have := reg_poly τ (Polynomial.X)
  rwa [RatFunc.algebraMap_X, Polynomial.eval_X] at this

lemma reg_inv {τ : K} {b : RatFunc K} (hb : b ∈ Reg τ) (hv : val b τ ≠ 0) :
    b⁻¹ ∈ Reg τ ∧ val b⁻¹ τ = (val b τ)⁻¹ := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hv
    simp [val]
  have hnum : b.num.eval τ ≠ 0 := by
    intro h
    apply hv
    simp [val, h]
  have hreg : b⁻¹ ∈ Reg τ := by
    intro h
    exact hnum (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd hb0) h)
  refine ⟨hreg, ?_⟩
  have h1 : val (b⁻¹ * b) τ = val b⁻¹ τ * val b τ := val_mul hreg hb
  rw [inv_mul_cancel₀ hb0] at h1
  have h2 : val (1 : RatFunc K) τ = 1 := by simp [val]
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

lemma reg_div {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) (hv : val b τ ≠ 0) :
    a / b ∈ Reg τ ∧ val (a / b) τ = val a τ / val b τ := by
  obtain ⟨h1, h2⟩ := reg_inv hb hv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨(Reg τ).mul_mem ha h1, by rw [val_mul ha h1, h2]⟩

lemma reg_aeval {τ : K} {ν : RatFunc K} (hν : ν ∈ Reg τ) (p : K[X]) :
    aeval ν p ∈ Reg τ ∧ val (aeval ν p) τ = p.eval (val ν τ) := by
  have h1 : aeval ν p = ((aeval (⟨ν, hν⟩ : Reg τ) p : Reg τ) : RatFunc K) :=
    Polynomial.aeval_algHom_apply (Reg τ).val (⟨ν, hν⟩ : Reg τ) p
  have h2 := Polynomial.aeval_algHom_apply (evalAt τ) (⟨ν, hν⟩ : Reg τ) p
  rw [h1]
  refine ⟨Subtype.property _, ?_⟩
  change evalAt τ _ = _
  rw [← h2, evalAt_mk, Polynomial.coe_aeval_eq_eval]

lemma reg_mvaeval {τ : K} {v : Fin 2 → RatFunc K} (hv : ∀ i, v i ∈ Reg τ)
    (A : MvPolynomial (Fin 2) K) :
    MvPolynomial.aeval v A ∈ Reg τ ∧
      val (MvPolynomial.aeval v A) τ = MvPolynomial.eval (fun i => val (v i) τ) A := by
  set w : Fin 2 → Reg τ := fun i => ⟨v i, hv i⟩
  have key : ∀ {B : Type} [CommSemiring B] [Algebra K B] (φ : Reg τ →ₐ[K] B),
      φ (MvPolynomial.aeval w A) = MvPolynomial.aeval (fun i => φ (w i)) A := by
    intro B _ _ φ
    rw [← MvPolynomial.comp_aeval]
    rfl
  have h1 : MvPolynomial.aeval v A = ((MvPolynomial.aeval w A : Reg τ) : RatFunc K) :=
    (key (Reg τ).val).symm
  have h2 := key (evalAt τ)
  rw [h1]
  refine ⟨Subtype.property _, ?_⟩
  change evalAt τ _ = _
  rw [h2, MvPolynomial.aeval_eq_eval]
  rfl

/-- Identity principle. -/
lemma eq_of_val_eq {h₁ h₂ : RatFunc K} {S : Set K} (hS : S.Infinite)
    (h : ∀ τ ∈ S, h₁ ∈ Reg τ ∧ h₂ ∈ Reg τ ∧ val h₁ τ = val h₂ τ) : h₁ = h₂ := by
  have hD : h₁.num * h₂.denom - h₂.num * h₁.denom = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hS.mono ?_
    intro τ hτ
    obtain ⟨a, b, c⟩ := h τ hτ
    rw [mem_Reg] at a b
    simp only [val] at c
    rw [div_eq_div_iff a b] at c
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_mul]
    linear_combination c
  rw [← RatFunc.num_div_denom h₁, ← RatFunc.num_div_denom h₂,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)), ← map_mul, ← map_mul]
  congr 1
  linear_combination hD

/-- Pole and value from any representation whose terms do not vanish simultaneously. -/
lemma repr_at {h : RatFunc K} {P Q : K[X]} (hQ : Q ≠ 0)
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) {τ : K}
    (hτ : ¬ (P.eval τ = 0 ∧ Q.eval τ = 0)) :
    (IsPole h τ ↔ Q.eval τ = 0) ∧ val h τ = P.eval τ / Q.eval τ := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ), ← map_mul, ← map_mul] at this
    exact this
  have keyτ : h.num.eval τ * Q.eval τ = P.eval τ * h.denom.eval τ := by
    rw [← Polynomial.eval_mul, key, Polynomial.eval_mul]
  have hcop : ¬ (h.num.eval τ = 0 ∧ h.denom.eval τ = 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom h
    have := congrArg (Polynomial.eval τ) huv
    simp [h1, h2] at this
  have hiff : IsPole h τ ↔ Q.eval τ = 0 := by
    unfold IsPole
    constructor
    · intro hd
      rw [hd, mul_zero] at keyτ
      rcases mul_eq_zero.mp keyτ with h1 | h1
      · exact absurd ⟨h1, hd⟩ hcop
      · exact h1
    · intro hq
      rw [hq, mul_zero] at keyτ
      rcases mul_eq_zero.mp keyτ.symm with h1 | h1
      · exact absurd ⟨h1, hq⟩ hτ
      · exact h1
  refine ⟨hiff, ?_⟩
  by_cases hq : Q.eval τ = 0
  · have hd : h.denom.eval τ = 0 := hiff.mpr hq
    simp [val, hq, hd]
  · have hd : h.denom.eval τ ≠ 0 := fun hd => hq (hiff.mp hd)
    unfold val
    rw [div_eq_div_iff hd hq]
    exact keyτ

/-! ## Möbius substitution `t ↦ (a t + b) / (t + d)` -/

/-- The Möbius map on points. -/
def Mb (a b d τ : K) : K := (a * τ + b) / (τ + d)

/-- Homogenised substitution. -/
def hom (a b d : K) (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * (C a * X + C b) ^ i * (X + C d) ^ (n - i)

lemma hom_eval_ne (a b d : K) {n : ℕ} {p : K[X]} (hn : p.natDegree ≤ n) {τ : K}
    (hτ : τ + d ≠ 0) : (hom a b d n p).eval τ = (τ + d) ^ n * p.eval (Mb a b d τ) := by
  simp only [hom, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (τ + d) ^ n = (τ + d) ^ i * (τ + d) ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, Mb, div_pow]
  field_simp

lemma hom_eval_eq (a b d : K) (n : ℕ) (p : K[X]) {τ : K} (hτ : τ + d = 0) :
    (hom a b d n p).eval τ = p.coeff n * (a * τ + b) ^ n := by
  simp only [hom, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : n - i ≠ 0 := by omega
    rw [hτ, zero_pow this, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma hom_term_deg (a b d : K) (c : K) {n i : ℕ} (_hi : i ≤ n) :
    (C c * (C a * X + C b) ^ i).natDegree ≤ i ∧ ((X + C d : K[X]) ^ (n - i)).natDegree ≤ n - i := by
  constructor
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_pow_le).trans ?_
    have : (C a * X + C b : K[X]).natDegree ≤ 1 := natDegree_linear_le
    calc i * (C a * X + C b : K[X]).natDegree ≤ i * 1 := Nat.mul_le_mul_left _ this
      _ = i := mul_one i
  · refine (natDegree_pow_le).trans ?_
    have : (X + C d : K[X]).natDegree ≤ 1 := (natDegree_X_add_C d).le
    calc (n - i) * (X + C d : K[X]).natDegree ≤ (n - i) * 1 := Nat.mul_le_mul_left _ this
      _ = n - i := mul_one _

lemma hom_natDegree_le (a b d : K) (n : ℕ) (p : K[X]) : (hom a b d n p).natDegree ≤ n := by
  unfold hom
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨h1, h2⟩ := hom_term_deg a b d (p.coeff i) hi'
  refine (natDegree_mul_le).trans ?_
  omega

lemma hom_coeff (a b d : K) {n : ℕ} {p : K[X]} (hn : p.natDegree ≤ n) :
    (hom a b d n p).coeff n = p.eval a := by
  unfold hom
  rw [finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨h1, h2⟩ := hom_term_deg a b d (p.coeff i) hi'
  have hn' : n = i + (n - i) := by omega
  have hmul := coeff_mul_add_eq_of_natDegree_le h1 h2
  rw [← hn'] at hmul
  rw [hmul, coeff_C_mul]
  have e1 : ((C a * X + C b : K[X]) ^ i).coeff i = a ^ i := by
    have := coeff_pow_of_natDegree_le (p := (C a * X + C b : K[X])) (n := 1) (m := i)
      natDegree_linear_le
    rw [mul_one] at this
    rw [this]; simp
  have e2 : ((X + C d : K[X]) ^ (n - i)).coeff (n - i) = 1 := by
    have := coeff_pow_of_natDegree_le (p := (X + C d : K[X])) (n := 1) (m := n - i)
      ((natDegree_X_add_C d).le)
    rw [mul_one] at this
    rw [this]; simp
  rw [e1, e2, mul_one]

/-- Pole and value at infinity from a representation. -/
lemma repr_inf {h : RatFunc K} {P Q : K[X]} {n : ℕ} (hQ : Q ≠ 0)
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)
    (hP : P.natDegree ≤ n) (hQn : Q.natDegree ≤ n) (hPQ : ¬ (P.coeff n = 0 ∧ Q.coeff n = 0)) :
    (RegInf h ↔ Q.coeff n ≠ 0) ∧ (Q.coeff n ≠ 0 → valInf h = P.coeff n / Q.coeff n) := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ), ← map_mul, ← map_mul] at this
    exact this
  have hmon := RatFunc.monic_denom h
  have hc : h.num.natDegree ≤ h.denom.natDegree →
      h.num.coeff h.denom.natDegree * Q.coeff n = P.coeff n := by
    intro hr
    have h1 := coeff_mul_add_eq_of_natDegree_le hr hQn
    have h2 := coeff_mul_add_eq_of_natDegree_le hP (le_refl h.denom.natDegree)
    rw [key, add_comm, h2] at h1
    rw [← h1, coeff_natDegree, hmon.leadingCoeff, mul_one]
  have hreg : RegInf h ↔ Q.coeff n ≠ 0 := by
    unfold RegInf
    constructor
    · intro hr hq
      have := hc hr
      rw [hq, mul_zero] at this
      exact hPQ ⟨this.symm, hq⟩
    · intro hq
      by_cases h0 : h.num = 0
      · rw [h0]; simp
      have hQd : Q.natDegree = n := le_antisymm hQn (le_natDegree_of_ne_zero hq)
      have e1 : (h.num * Q).natDegree = h.num.natDegree + n := by
        rw [natDegree_mul h0 hQ, hQd]
      have e2 : (P * h.denom).natDegree ≤ n + h.denom.natDegree :=
        (natDegree_mul_le).trans (by omega)
      rw [key] at e1
      omega
  refine ⟨hreg, fun hq => ?_⟩
  have := hc (hreg.mpr hq)
  unfold valInf
  rw [hmon.leadingCoeff, div_one, eq_div_iff hq, this]

/-- Substitution of the Möbius map in a rational function. -/
def mob (a b d : K) (h : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (hom a b d (max h.num.natDegree h.denom.natDegree) h.num) /
    algebraMap K[X] (RatFunc K) (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom)

lemma Mb_sub (a b d : K) {τ : K} (hτ : τ + d ≠ 0) : Mb a b d τ - a = (b - a * d) / (τ + d) := by
  unfold Mb; field_simp; ring

lemma Mb_ne {a b d : K} (hD : b - a * d ≠ 0) {τ : K} (hτ : τ + d ≠ 0) : Mb a b d τ ≠ a := by
  intro h
  have := Mb_sub a b d hτ
  rw [h, sub_self] at this
  exact (div_ne_zero hD hτ) this.symm

lemma Mb_inj {a b d : K} (hD : b - a * d ≠ 0) {τ τ' : K} (hτ : τ + d ≠ 0) (hτ' : τ' + d ≠ 0)
    (h : Mb a b d τ = Mb a b d τ') : τ = τ' := by
  unfold Mb at h
  rw [div_eq_div_iff hτ hτ'] at h
  have : (b - a * d) * (τ - τ') = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hD
  · exact sub_eq_zero.mp h1

lemma Mb_surj {a b d : K} (hD : b - a * d ≠ 0) {w : K} (hw : w ≠ a) :
    ∃ τ, τ + d ≠ 0 ∧ Mb a b d τ = w := by
  have hw' : w - a ≠ 0 := sub_ne_zero.mpr hw
  have e : (b - d * w) / (w - a) + d = (b - a * d) / (w - a) := by field_simp; ring
  refine ⟨(b - d * w) / (w - a), ?_, ?_⟩
  · rw [e]; exact div_ne_zero hD hw'
  · unfold Mb
    rw [e]
    field_simp
    ring

lemma coprime_eval (h : RatFunc K) (τ : K) : ¬ (h.num.eval τ = 0 ∧ h.denom.eval τ = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom h
  have := congrArg (Polynomial.eval τ) huv
  simp [h1, h2] at this

lemma hom_denom_ne_zero {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    hom a b d (max h.num.natDegree h.denom.natDegree) h.denom ≠ 0 := by
  intro h0
  have hfin : ({w | h.denom.eval w = 0} ∪ {a} : Set K).Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton a)
    exact Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero h)
  obtain ⟨w, hw⟩ := (hfin.infinite_compl).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hw
  obtain ⟨τ, hτ, rfl⟩ := Mb_surj hD hw.2
  have := hom_eval_ne a b d (le_max_right h.num.natDegree h.denom.natDegree) hτ
  rw [h0, eval_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · exact pow_ne_zero _ hτ h1
  · exact hw.1 h1

lemma mob_pv {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) {τ : K} (hτ : τ + d ≠ 0) :
    (IsPole (mob a b d h) τ ↔ IsPole h (Mb a b d τ)) ∧
      val (mob a b d h) τ = val h (Mb a b d τ) := by
  have hpow : (τ + d) ^ (max h.num.natDegree h.denom.natDegree) ≠ 0 := pow_ne_zero _ hτ
  have eP := hom_eval_ne a b d (le_max_left h.num.natDegree h.denom.natDegree) hτ
  have eQ := hom_eval_ne a b d (le_max_right h.num.natDegree h.denom.natDegree) hτ
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).eval τ = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).eval τ = 0) := by
    rw [eP, eQ]
    rintro ⟨h1, h2⟩
    exact coprime_eval h _ ⟨(mul_eq_zero.mp h1).resolve_left hpow,
      (mul_eq_zero.mp h2).resolve_left hpow⟩
  obtain ⟨r1, r2⟩ := repr_at (hom_denom_ne_zero hD h) (rfl : mob a b d h = _) hnb
  constructor
  · rw [r1, eQ]
    unfold IsPole
    constructor
    · intro h2; exact (mul_eq_zero.mp h2).resolve_left hpow
    · intro h2; rw [h2, mul_zero]
  · rw [r2, eP, eQ, mul_div_mul_left _ _ hpow]
    rfl

lemma coeff_max_not_both (h : RatFunc K) :
    ¬ (h.num.coeff (max h.num.natDegree h.denom.natDegree) = 0 ∧
      h.denom.coeff (max h.num.natDegree h.denom.natDegree) = 0) := by
  rintro ⟨h1, h2⟩
  rcases le_total h.num.natDegree h.denom.natDegree with hle | hle
  · rw [max_eq_right hle, coeff_natDegree] at h2
    exact (RatFunc.monic_denom h).leadingCoeff ▸ one_ne_zero <| h2
  · rw [max_eq_left hle, coeff_natDegree, leadingCoeff_eq_zero] at h1
    rw [h1, natDegree_zero, max_eq_right (Nat.zero_le _), coeff_natDegree] at h2
    exact (RatFunc.monic_denom h).leadingCoeff ▸ one_ne_zero <| h2

lemma mob_at_d {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    (IsPole (mob a b d h) (-d) ↔ ¬ RegInf h) ∧
      (RegInf h → val (mob a b d h) (-d) = valInf h) := by
  have hτ : -d + d = 0 := by ring
  have hlin : a * -d + b = b - a * d := by ring
  have hpow : (b - a * d) ^ (max h.num.natDegree h.denom.natDegree) ≠ 0 := pow_ne_zero _ hD
  have eP := hom_eval_eq a b d (max h.num.natDegree h.denom.natDegree) h.num hτ
  have eQ := hom_eval_eq a b d (max h.num.natDegree h.denom.natDegree) h.denom hτ
  rw [hlin] at eP eQ
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).eval (-d) = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).eval (-d) = 0) := by
    rw [eP, eQ]
    rintro ⟨h1, h2⟩
    exact coeff_max_not_both h ⟨(mul_eq_zero.mp h1).resolve_right hpow,
      (mul_eq_zero.mp h2).resolve_right hpow⟩
  obtain ⟨r1, r2⟩ := repr_at (hom_denom_ne_zero hD h) (rfl : mob a b d h = _) hnb
  have hmon := RatFunc.monic_denom h
  constructor
  · rw [r1, eQ]
    unfold RegInf
    constructor
    · intro h2 hr
      rw [max_eq_right hr] at h2 hpow
      rw [coeff_natDegree, hmon.leadingCoeff, one_mul] at h2
      exact hpow h2
    · intro hr
      rw [not_le] at hr
      rw [max_eq_left hr.le, coeff_eq_zero_of_natDegree_lt hr, zero_mul]
  · intro hr
    unfold RegInf at hr
    rw [r2, eP, eQ, mul_div_mul_right _ _ hpow, max_eq_right hr]
    rfl

lemma mob_inf {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    (RegInf (mob a b d h) ↔ ¬ IsPole h a) ∧
      (¬ IsPole h a → valInf (mob a b d h) = val h a) := by
  have cP := hom_coeff a b d (le_max_left h.num.natDegree h.denom.natDegree)
  have cQ := hom_coeff a b d (le_max_right h.num.natDegree h.denom.natDegree)
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).coeff
        (max h.num.natDegree h.denom.natDegree) = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).coeff
        (max h.num.natDegree h.denom.natDegree) = 0) := by
    rw [cP, cQ]; exact coprime_eval h a
  obtain ⟨r1, r2⟩ := repr_inf (hom_denom_ne_zero hD h) (rfl : mob a b d h = _)
    (hom_natDegree_le _ _ _ _ _) (hom_natDegree_le _ _ _ _ _) hnb
  rw [cQ] at r1 r2
  rw [cP] at r2
  exact ⟨r1, r2⟩

/-! ## Transfer of the curve data through the Möbius substitution -/

lemma marked_mob {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K) {τ : K}
    (hτ : τ + d ≠ 0) : Marked k (mob a b d h) τ ↔ Marked k h (Mb a b d τ) := by
  obtain ⟨h1, h2⟩ := mob_pv hD h hτ
  unfold Marked
  rw [h1, h2]

lemma marked_mob_d {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K) (hr : RegInf h) :
    Marked k (mob a b d h) (-d) ↔ MarkedInf k h := by
  obtain ⟨h1, h2⟩ := mob_at_d hD h
  unfold Marked MarkedInf
  rw [h1, h2 hr]
  simp [hr]

lemma markedInf_mob {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K)
    (hp : ¬ IsPole h a) : MarkedInf k (mob a b d h) ↔ Marked k h a := by
  obtain ⟨h1, h2⟩ := mob_inf hD h
  unfold Marked MarkedInf
  rw [h2 hp]
  simp [hp]

lemma bad_mob {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hinf : GoodInf k ℓ f g) {τ : K} (hτ : τ ∈ Bad k ℓ (mob a b d f) (mob a b d g)) :
    τ + d ≠ 0 ∧ Mb a b d τ ∈ Bad k ℓ f g \ {a} := by
  obtain ⟨rf, rg, hm⟩ := hinf
  have hτd : τ + d ≠ 0 := by
    intro h0
    have : τ = -d := by linear_combination h0
    subst this
    rcases hτ with h | h | h
    · exact ((mob_at_d hD f).1.mp h) rf
    · exact ((mob_at_d hD g).1.mp h) rg
    · apply h
      rw [marked_mob_d hD k f rf, marked_mob_d hD ℓ g rg]
      exact hm
  refine ⟨hτd, ?_, fun h => Mb_ne hD hτd h⟩
  rcases hτ with h | h | h
  · exact Or.inl ((mob_pv hD f hτd).1.mp h)
  · exact Or.inr (Or.inl ((mob_pv hD g hτd).1.mp h))
  · refine Or.inr (Or.inr ?_)
    rwa [marked_mob hD k f hτd, marked_mob hD ℓ g hτd] at h

lemma goodInf_mob {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (ha : a ∉ Bad k ℓ f g) : GoodInf k ℓ (mob a b d f) (mob a b d g) := by
  have h1 : ¬ IsPole f a := fun h => ha (Or.inl h)
  have h2 : ¬ IsPole g a := fun h => ha (Or.inr (Or.inl h))
  have h3 : Marked k f a ↔ Marked ℓ g a := by
    by_contra h
    exact ha (Or.inr (Or.inr h))
  refine ⟨(mob_inf hD f).1.mpr h1, (mob_inf hD g).1.mpr h2, ?_⟩
  rw [markedInf_mob hD k f h1, markedInf_mob hD ℓ g h2]
  exact h3

lemma mob_bad {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hbf : (Bad k ℓ f g).Finite) (hbc : (Bad k ℓ f g).ncard ≤ 2) (hinf : GoodInf k ℓ f g) :
    (Bad k ℓ (mob a b d f) (mob a b d g)).Finite ∧
      badCount k ℓ (mob a b d f) (mob a b d g) ≤ 2 := by
  have hmaps : ∀ τ ∈ Bad k ℓ (mob a b d f) (mob a b d g), Mb a b d τ ∈ Bad k ℓ f g \ {a} :=
    fun τ hτ => (bad_mob hD f g hinf hτ).2
  have hinj : Set.InjOn (Mb a b d) (Bad k ℓ (mob a b d f) (mob a b d g)) := by
    intro τ hτ τ' hτ' h
    exact Mb_inj hD (bad_mob hD f g hinf hτ).1 (bad_mob hD f g hinf hτ').1 h
  have hfin' : (Bad k ℓ f g \ {a}).Finite := hbf.subset Set.sdiff_subset
  have hcard := Set.ncard_le_ncard_of_injOn (Mb a b d) hmaps hinj hfin'
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin', ?_⟩
  unfold badCount
  split_ifs with hg
  · have := Set.ncard_le_ncard (Set.sdiff_subset : Bad k ℓ f g \ {a} ⊆ Bad k ℓ f g) hbf
    omega
  · have ha : a ∈ Bad k ℓ f g := by
      by_contra ha
      exact hg (goodInf_mob hD f g ha)
    have := Set.ncard_sdiff_singleton_add_one ha hbf
    omega

lemma values_singleton_finite (k ℓ : ℕ) (f g : RatFunc K) (τ : K) :
    (Values k ℓ f g {τ}).Finite := by
  apply Set.Subsingleton.finite
  rintro q ⟨-, -, τ1, hτ1, -, -, h1, h2⟩ q' ⟨-, -, τ2, hτ2, -, -, h1', h2'⟩
  rw [Set.mem_singleton_iff] at hτ1 hτ2
  subst hτ1 hτ2
  apply Prod.ext
  · exact Nat.cast_injective (R := K) (h1.symm.trans h1')
  · exact Nat.cast_injective (R := K) (h2.symm.trans h2')

lemma values_finite (k ℓ : ℕ) (f g : RatFunc K) {S : Set K} (hS : S.Finite) :
    (Values k ℓ f g S).Finite := by
  refine (hS.biUnion (fun τ _ => values_singleton_finite k ℓ f g τ)).subset ?_
  rintro q ⟨c1, c2, τ, hτ, c3⟩
  simp only [Set.mem_iUnion]
  exact ⟨τ, hτ, c1, c2, τ, rfl, c3⟩

lemma mob_values {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hv : (Values k ℓ f g Set.univ).Infinite) :
    (Values k ℓ (mob a b d f) (mob a b d g) Set.univ).Infinite := by
  intro hfin
  apply hv
  refine (hfin.union (values_singleton_finite k ℓ f g a)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases hτ : τ = a
  · right
    exact ⟨c1, c2, τ, hτ, c3, c4, c5, c6⟩
  · left
    obtain ⟨τ', hτ', rfl⟩ := Mb_surj hD hτ
    refine ⟨c1, c2, τ', Set.mem_univ _, ?_, ?_, ?_, ?_⟩
    · rwa [(mob_pv hD f hτ').1]
    · rwa [(mob_pv hD g hτ').1]
    · rwa [(mob_pv hD f hτ').2]
    · rwa [(mob_pv hD g hτ').2]

/-! ## Recovering the parameter from the values -/

/-- The value pair at `τ`. -/
def vv (f g : RatFunc K) (τ : K) : Fin 2 → K := fun i => val (![f, g] i) τ

/-- Away from the finite set `E`, the parameter is `A(f, g) / B(f, g)`. -/
def Rec (f g : RatFunc K) (A B : MvPolynomial (Fin 2) K) (E : Set K) : Prop :=
  E.Finite ∧ ∀ τ, τ ∉ E → ¬ IsPole f τ ∧ ¬ IsPole g τ ∧
    MvPolynomial.eval (vv f g τ) B ≠ 0 ∧
    τ * MvPolynomial.eval (vv f g τ) B = MvPolynomial.eval (vv f g τ) A

lemma reg_pair {f g : RatFunc K} {τ : K} (hf : ¬ IsPole f τ) (hg : ¬ IsPole g τ) :
    ∀ i, ![f, g] i ∈ Reg τ := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma finite_poles (h : RatFunc K) : {τ : K | IsPole h τ}.Finite :=
  Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero h)

lemma rec_of_gen {f g : RatFunc K} (hgen : Gen f g) : ∃ A B E, Rec f g A B E := by
  have hX : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin K (Set.range ![f, g]) := by
    rw [Matrix.range_cons_cons_empty]
    unfold Gen at hgen
    rw [hgen]
    exact IntermediateField.mem_top
  obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff K ![f, g] _).mp hX
  have hb0 : MvPolynomial.aeval ![f, g] B ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hAB
    exact RatFunc.X_ne_zero hAB
  have hXb : RatFunc.X * MvPolynomial.aeval ![f, g] B = MvPolynomial.aeval ![f, g] A := by
    rw [hAB, div_mul_cancel₀ _ hb0]
  refine ⟨A, B, {τ | IsPole f τ} ∪ {τ | IsPole g τ} ∪
    {τ | (MvPolynomial.aeval ![f, g] B : RatFunc K).num.eval τ = 0}, ?_, ?_⟩
  · exact ((finite_poles f).union (finite_poles g)).union
      (Polynomial.finite_setOfPred_isRoot (RatFunc.num_ne_zero hb0))
  · intro τ hτ
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hτ
    obtain ⟨⟨hf, hg⟩, hn⟩ := hτ
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) A
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) B
    have hvB : val (MvPolynomial.aeval ![f, g] B) τ ≠ 0 := by
      unfold val
      exact div_ne_zero hn rB
    refine ⟨hf, hg, ?_, ?_⟩
    · change MvPolynomial.eval (fun i => val (![f, g] i) τ) B ≠ 0
      rwa [← vB]
    · change τ * MvPolynomial.eval (fun i => val (![f, g] i) τ) B =
        MvPolynomial.eval (fun i => val (![f, g] i) τ) A
      rw [← vA, ← vB, ← hXb, val_mul (reg_X τ).1 rB, (reg_X τ).2]

lemma vv_mob {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K) {τ : K} (hτ : τ + d ≠ 0) :
    vv (mob a b d f) (mob a b d g) τ = vv f g (Mb a b d τ) := by
  funext i
  fin_cases i
  · exact (mob_pv hD f hτ).2
  · exact (mob_pv hD g hτ).2

lemma rec_mob {a b d : K} (hD : b - a * d ≠ 0) {f g : RatFunc K} {A B : MvPolynomial (Fin 2) K}
    {E : Set K} (hrec : Rec f g A B E) :
    Rec (mob a b d f) (mob a b d g) (MvPolynomial.C b * B - MvPolynomial.C d * A)
      (A - MvPolynomial.C a * B) {τ | τ + d = 0 ∨ Mb a b d τ ∈ E} := by
  obtain ⟨hE, hrec⟩ := hrec
  constructor
  · have h1 : ({τ | τ + d ≠ 0 ∧ Mb a b d τ ∈ E} : Set K).Finite := by
      refine Set.Finite.of_injOn (f := Mb a b d) (t := E) (fun τ hτ => hτ.2) ?_ hE
      intro τ hτ τ' hτ' h
      exact Mb_inj hD hτ.1 hτ'.1 h
    refine ((Set.finite_singleton (-d)).union h1).subset ?_
    intro τ hτ
    by_cases h0 : τ + d = 0
    · left
      rw [Set.mem_singleton_iff]
      linear_combination h0
    · right
      exact ⟨h0, hτ.resolve_left h0⟩
  · intro τ hτ
    simp only [Set.mem_ofPred_eq, not_or] at hτ
    obtain ⟨hτd, hτE⟩ := hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec _ hτE
    have hw : Mb a b d τ * (τ + d) = a * τ + b := by
      unfold Mb
      rw [div_mul_cancel₀ _ hτd]
    refine ⟨fun h => hf ((mob_pv hD f hτd).1.mp h), fun h => hg ((mob_pv hD g hτd).1.mp h), ?_, ?_⟩
    · rw [vv_mob hD f g hτd]
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      rw [← hAB, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Mb_ne hD hτd)) hB
    · rw [vv_mob hD f g hτd]
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      linear_combination (MvPolynomial.eval (vv f g (Mb a b d τ)) B) * hw - (τ + d) * hAB

lemma exists_mob {τ₁ τ₂ τ₃ : K} (h12 : τ₁ ≠ τ₂) (h13 : τ₁ ≠ τ₃) (h23 : τ₂ ≠ τ₃)
    (he : 2 * τ₂ - τ₁ - τ₃ ≠ 0) :
    ∃ a b d : K, b - a * d ≠ 0 ∧ ∀ n : ℕ, n < 3 →
      (n : K) + d ≠ 0 ∧ (Mb a b d n = τ₁ ∨ Mb a b d n = τ₂ ∨ Mb a b d n = τ₃) := by
  set e := 2 * τ₂ - τ₁ - τ₃ with he'
  set d := 2 * (τ₃ - τ₂) / e with hd'
  have hd : d * e = 2 * (τ₃ - τ₂) := by rw [hd', div_mul_cancel₀ _ he]
  have h0 : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    have : τ₃ - τ₂ = 0 := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp hd.symm).resolve_left h2
    exact h23 (sub_eq_zero.mp this).symm
  have h1 : 1 + d ≠ 0 := by
    intro h
    have : (1 + d) * e = τ₃ - τ₁ := by linear_combination hd
    rw [h, zero_mul] at this
    exact h13 (sub_eq_zero.mp this.symm).symm
  have h2 : 2 + d ≠ 0 := by
    intro h
    have : (2 + d) * e = 2 * (τ₂ - τ₁) := by linear_combination hd
    rw [h, zero_mul] at this
    have h2' : (2 : K) ≠ 0 := two_ne_zero
    exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left h2')).symm
  refine ⟨τ₂ * (1 + d) - τ₁ * d, τ₁ * d, d, ?_, ?_⟩
  · have : τ₁ * d - (τ₂ * (1 + d) - τ₁ * d) * d = d * (1 + d) * (τ₁ - τ₂) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h0 h1) (sub_ne_zero.mpr h12)
  · intro n hn
    interval_cases n
    · refine ⟨by simpa using h0, Or.inl ?_⟩
      unfold Mb
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [mul_div_assoc, div_self h0, mul_one]
    · refine ⟨by simpa using h1, Or.inr (Or.inl ?_)⟩
      unfold Mb
      simp only [Nat.cast_one, mul_one]
      rw [div_eq_iff h1]
      ring
    · refine ⟨by simpa using h2, Or.inr (Or.inr ?_)⟩
      unfold Mb
      simp only [Nat.cast_ofNat]
      rw [div_eq_iff h2]
      linear_combination hd

/-! ## Galois descent -/

lemma mvaeval_mem (S : Subalgebra K (RatFunc K)) {v : Fin 2 → RatFunc K} (hv : ∀ i, v i ∈ S)
    (A : MvPolynomial (Fin 2) K) : MvPolynomial.aeval v A ∈ S := by
  set w : Fin 2 → S := fun i => ⟨v i, hv i⟩
  have key : S.val (MvPolynomial.aeval w A) = MvPolynomial.aeval (fun i => S.val (w i)) A := by
    rw [← MvPolynomial.comp_aeval]
    rfl
  have h2 : MvPolynomial.aeval v A = ((MvPolynomial.aeval w A : S) : RatFunc K) := key.symm
  rw [h2]
  exact Subtype.property _

lemma eval_conj (s : K →+* K) (v : Fin 2 → K) (hv : ∀ i, s (v i) = v i)
    (A : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval v (MvPolynomial.map s A) = s (MvPolynomial.eval v A) := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.eval₂_comp_left s (RingHom.id K) v A
  have hv' : s ∘ v = v := funext hv
  rw [hv', RingHom.comp_id, MvPolynomial.eval₂_id] at h
  exact h.symm

lemma num_denom_unique {h : RatFunc K} {P Q : K[X]}
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) (hQ : Q.Monic)
    (hc : IsCoprime P Q) : P = h.num ∧ Q = h.denom := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ.ne_zero), ← map_mul, ← map_mul] at this
    exact this
  have d1 : h.denom ∣ Q := by
    apply (RatFunc.isCoprime_num_denom h).symm.dvd_of_dvd_mul_left
    exact ⟨P, by linear_combination key⟩
  have d2 : Q ∣ h.denom := by
    apply hc.symm.dvd_of_dvd_mul_left
    exact ⟨h.num, by linear_combination -key⟩
  have e : Q = h.denom :=
    Polynomial.eq_of_monic_of_associated hQ (RatFunc.monic_denom h) (associated_of_dvd_dvd d2 d1)
  refine ⟨?_, e⟩
  rw [← e] at key
  exact (mul_right_cancel₀ hQ.ne_zero key).symm

lemma descent_step (s : K →+* K) {f g : RatFunc K} {A B : MvPolynomial (Fin 2) K} {E : Set K}
    (hrec : Rec f g A B E) {Sol : Set K} (hSol : Sol.Infinite)
    (hS : ∀ τ ∈ Sol, τ ∉ E ∧ s (val f τ) = val f τ ∧ s (val g τ) = val g τ)
    (h3 : ∀ n : ℕ, n < 3 → (n : K) ∈ Sol) :
    (∀ τ ∈ Sol, s τ = τ) ∧ f.num.map s = f.num ∧ f.denom.map s = f.denom ∧
      g.num.map s = g.num ∧ g.denom.map s = g.denom := by
  obtain ⟨hEfin, hrec⟩ := hrec
  set ν : RatFunc K := MvPolynomial.aeval ![f, g] (MvPolynomial.map s A) /
    MvPolynomial.aeval ![f, g] (MvPolynomial.map s B) with hνdef
  have hν : ∀ τ ∈ Sol, ν ∈ Reg τ ∧ val ν τ = s τ := by
    intro τ hτ
    obtain ⟨hE, hs1, hs2⟩ := hS τ hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec τ hE
    have hv : ∀ i, s (vv f g τ i) = vv f g τ i := by
      intro i
      fin_cases i
      · exact hs1
      · exact hs2
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) (MvPolynomial.map s A)
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) (MvPolynomial.map s B)
    have vA' : val (MvPolynomial.aeval ![f, g] (MvPolynomial.map s A)) τ =
        s (MvPolynomial.eval (vv f g τ) A) := by
      rw [vA]; exact eval_conj s _ hv A
    have vB' : val (MvPolynomial.aeval ![f, g] (MvPolynomial.map s B)) τ =
        s (MvPolynomial.eval (vv f g τ) B) := by
      rw [vB]; exact eval_conj s _ hv B
    have hsB : s (MvPolynomial.eval (vv f g τ) B) ≠ 0 := (map_ne_zero s).mpr hB
    obtain ⟨r, v⟩ := reg_div rA rB (by rw [vB']; exact hsB)
    refine ⟨r, ?_⟩
    rw [v, vA', vB', ← hAB, map_mul, mul_div_assoc, div_self hsB, mul_one]
  have hcomp : ∀ h : RatFunc K, (∀ τ ∈ Sol, h ∈ Reg τ ∧ s (val h τ) = val h τ) →
      h = aeval ν (h.num.map s) / aeval ν (h.denom.map s) := by
    intro h hh
    apply eq_of_val_eq hSol
    intro τ hτ
    obtain ⟨hr, hsv⟩ := hh τ hτ
    obtain ⟨rν, vν⟩ := hν τ hτ
    obtain ⟨rP, vP⟩ := reg_aeval rν (h.num.map s)
    obtain ⟨rQ, vQ⟩ := reg_aeval rν (h.denom.map s)
    rw [vν, Polynomial.eval_map, Polynomial.eval₂_at_apply] at vP vQ
    have hsd : s (h.denom.eval τ) ≠ 0 := (map_ne_zero s).mpr hr
    obtain ⟨r, v⟩ := reg_div rP rQ (by rw [vQ]; exact hsd)
    refine ⟨hr, r, ?_⟩
    rw [v, vP, vQ, ← map_div₀]
    exact hsv.symm
  have hfν := hcomp f (fun τ hτ => ⟨(hrec τ (hS τ hτ).1).1, (hS τ hτ).2.1⟩)
  have hgν := hcomp g (fun τ hτ => ⟨(hrec τ (hS τ hτ).1).2.1, (hS τ hτ).2.2⟩)
  have hXrec : (RatFunc.X : RatFunc K) =
      MvPolynomial.aeval ![f, g] A / MvPolynomial.aeval ![f, g] B := by
    apply eq_of_val_eq hEfin.infinite_compl
    intro τ hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec τ hτ
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) A
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) B
    have hB' : (MvPolynomial.eval fun i => val (![f, g] i) τ) B ≠ 0 := hB
    obtain ⟨r, v⟩ := reg_div rA rB (by rw [vB]; exact hB')
    refine ⟨(reg_X τ).1, r, ?_⟩
    rw [(reg_X τ).2, v, vA, vB, eq_div_iff hB']
    exact hAB
  have hfmem : f ∈ IntermediateField.adjoin K {ν} :=
    (IntermediateField.mem_adjoin_simple_iff K f).mpr ⟨_, _, hfν⟩
  have hgmem : g ∈ IntermediateField.adjoin K {ν} :=
    (IntermediateField.mem_adjoin_simple_iff K g).mpr ⟨_, _, hgν⟩
  have hpair : ∀ i, ![f, g] i ∈ (IntermediateField.adjoin K {ν}).toSubalgebra := by
    intro i
    fin_cases i
    · exact hfmem
    · exact hgmem
  have hXmem : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin K {ν} := by
    have : MvPolynomial.aeval ![f, g] A / MvPolynomial.aeval ![f, g] B ∈
        IntermediateField.adjoin K {ν} :=
      div_mem (mvaeval_mem _ hpair A) (mvaeval_mem _ hpair B)
    rwa [← hXrec] at this
  have htop : IntermediateField.adjoin K {ν} = ⊤ := by
    rw [eq_top_iff, ← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr hXmem
  have hdeg := RatFunc.finrank_eq_max_natDegree ν
  rw [htop, IntermediateField.finrank_top] at hdeg
  have hnum : ν.num.natDegree ≤ 1 := (le_max_left _ _).trans hdeg.symm.le
  have hden : ν.denom.natDegree ≤ 1 := (le_max_right _ _).trans hdeg.symm.le
  have hD : ν.num - Polynomial.X * ν.denom = 0 := by
    have hdegD : (ν.num - Polynomial.X * ν.denom).natDegree ≤ 2 := by
      have h2 : (Polynomial.X * ν.denom).natDegree ≤ 1 + 1 :=
        natDegree_mul_le_of_le natDegree_X_le hden
      have h3 := natDegree_sub_le_of_le (p := ν.num) (q := Polynomial.X * ν.denom) hnum h2
      exact h3.trans (by simp)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin 3 => (((i : ℕ) : K)))
    · exact Nat.cast_injective.comp Fin.val_injective
    · intro i
      obtain ⟨r, v⟩ := hν _ (h3 i i.2)
      rw [map_natCast] at v
      unfold val at v
      rw [div_eq_iff r] at v
      simp only [eval_sub, eval_mul, eval_X]
      rw [v]; ring
    · simp only [Fintype.card_fin]
      omega
  have hνX : ν = RatFunc.X := by
    rw [← RatFunc.num_div_denom ν, sub_eq_zero.mp hD, map_mul, mul_div_assoc,
      div_self (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)), mul_one,
      RatFunc.algebraMap_X]
  have hfix : ∀ τ ∈ Sol, s τ = τ := by
    intro τ hτ
    rw [← (hν τ hτ).2, hνX, (reg_X τ).2]
  rw [hνX, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at hfν hgν
  have cf := num_denom_unique hfν ((RatFunc.monic_denom f).map s)
    ((RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom s))
  have cg := num_denom_unique hgν ((RatFunc.monic_denom g).map s)
    ((RatFunc.isCoprime_num_denom g).map (Polynomial.mapRingHom s))
  exact ⟨hfix, cf.1, cf.2, cg.1, cg.2⟩

lemma sol_infinite {k ℓ : ℕ} {f g : RatFunc K} {E : Set K} (hE : E.Finite)
    (hv : (Values k ℓ f g Set.univ).Infinite) :
    {τ : K | τ ∉ E ∧ ∃ x y : ℕ, val f τ = x ∧ val g τ = y}.Infinite := by
  intro hfin
  apply hv
  refine ((values_finite k ℓ f g hfin).union (values_finite k ℓ f g hE)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases h : τ ∈ E
  · right
    exact ⟨c1, c2, τ, h, c3, c4, c5, c6⟩
  · left
    exact ⟨c1, c2, τ, ⟨h, q.1, q.2, c5, c6⟩, c3, c4, c5, c6⟩

lemma exists_three {T : Set K} (hT : T.Infinite) :
    ∃ τ₁ ∈ T, ∃ τ₂ ∈ T, ∃ τ₃ ∈ T, τ₁ ≠ τ₂ ∧ τ₁ ≠ τ₃ ∧ τ₂ ≠ τ₃ ∧ 2 * τ₂ - τ₁ - τ₃ ≠ 0 := by
  obtain ⟨τ₁, h1⟩ := hT.nonempty
  obtain ⟨τ₂, h2, h2'⟩ := (hT.sdiff (Set.finite_singleton τ₁)).nonempty
  obtain ⟨τ₃, h3, h3'⟩ := (hT.sdiff (((Set.finite_singleton τ₁).insert τ₂).insert
    (2 * τ₂ - τ₁))).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2' h3'
  refine ⟨τ₁, h1, τ₂, h2, τ₃, h3, fun h => h2' h.symm, fun h => h3'.2.2 h.symm,
    fun h => h3'.2.1 h.symm, ?_⟩
  intro h
  apply h3'.1
  linear_combination -h

end

end Step3

theorem exists_curve_rat {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : Normal k ℓ) (hgen : Gen N.f N.g) :
    ∃ C : Curve k ℓ, RatData k ℓ C.f C.g := by
  obtain ⟨A, B, E, hrec⟩ := Step3.rec_of_gen hgen
  obtain ⟨τ₁, h1, τ₂, h2, τ₃, h3, h12, h13, h23, he⟩ :=
    Step3.exists_three (Step3.sol_infinite hrec.1 N.vals)
  obtain ⟨a, b, d, hD, hM⟩ := Step3.exists_mob h12 h13 h23 he
  have hbad := Step3.mob_bad hD N.f N.g N.bad_fin N.bad_card N.inf
  have hvals := Step3.mob_values hD N.f N.g N.vals
  refine ⟨⟨Step3.mob a b d N.f, Step3.mob a b d N.g, hbad.1, hbad.2, hvals⟩, ?_⟩
  change RatData k ℓ (Step3.mob a b d N.f) (Step3.mob a b d N.g)
  have hrec' := Step3.rec_mob hD hrec
  have hSol := Step3.sol_infinite hrec'.1 hvals
  have hn : ∀ n : ℕ, n < 3 → (n : K) ∈ {τ : K | τ ∉ {τ | τ + d = 0 ∨ Step3.Mb a b d τ ∈ E} ∧
      ∃ x y : ℕ, val (Step3.mob a b d N.f) τ = x ∧ val (Step3.mob a b d N.g) τ = y} := by
    intro n hn
    obtain ⟨hnd, hMn⟩ := hM n hn
    have hMT : Step3.Mb a b d n ∈ {τ : K | τ ∉ E ∧ ∃ x y : ℕ, val N.f τ = x ∧ val N.g τ = y} := by
      rcases hMn with h | h | h <;> rw [h] <;> assumption
    obtain ⟨hME, x, y, hx, hy⟩ := hMT
    refine ⟨?_, x, y, ?_, ?_⟩
    · rintro (h | h)
      · exact hnd h
      · exact hME h
    · rw [(Step3.mob_pv hD N.f hnd).2]; exact hx
    · rw [(Step3.mob_pv hD N.g hnd).2]; exact hy
  have hdesc : ∀ σ : K ≃ₐ[ℚ] K, _ := fun σ =>
    Step3.descent_step (σ : K →+* K) hrec' hSol (by
      rintro τ ⟨hτ, x, y, hx, hy⟩
      refine ⟨hτ, ?_, ?_⟩
      · rw [hx]; exact map_natCast _ x
      · rw [hy]; exact map_natCast _ y) hn
  have hcoef : ∀ (p : K[X]), (∀ σ : K ≃ₐ[ℚ] K, p.map (σ : K →+* K) = p) →
      ∀ i, p.coeff i ∈ ratPts := by
    intro p hp i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have := congrArg (fun q => q.coeff i) (hp σ)
    simpa [coeff_map] using this
  refine ⟨⟨hcoef _ fun σ => (hdesc σ).2.1, hcoef _ fun σ => (hdesc σ).2.2.1⟩,
    ⟨hcoef _ fun σ => (hdesc σ).2.2.2.1, hcoef _ fun σ => (hdesc σ).2.2.2.2⟩, ?_⟩
  intro hfin
  apply hvals
  refine (hfin.union (Step3.values_finite k ℓ (Step3.mob a b d N.f) (Step3.mob a b d N.g)
    hrec'.1)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases h : τ ∈ {τ | τ + d = 0 ∨ Step3.Mb a b d τ ∈ E}
  · right
    exact ⟨c1, c2, τ, h, c3, c4, c5, c6⟩
  · left
    refine ⟨c1, c2, τ, ?_, c3, c4, c5, c6⟩
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact (hdesc σ).1 τ ⟨h, q.1, q.2, c5, c6⟩

end JSP773.Glue
