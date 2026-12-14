import JSP773.Glue.Basic

/-! # Step 1: the parametrisation `τ ↦ (pf(τ)/(τ-a)^m, pg(τ)/(τ-a)^m)` as a `Curve` -/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

private noncomputable def mk (a : K) (m : ℕ) (p : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) ((X - C a) ^ m)

private lemma mk_spec (a : K) (m : ℕ) (p : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0) :
    ¬ IsPole (mk a m p) τ ∧ val (mk a m p) τ = p.eval τ / (τ - a) ^ m := by
  have hD : ((X - C a) ^ m : K[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have hdvd : (mk a m p).denom ∣ (X - C a) ^ m := RatFunc.denom_div_dvd p _
  have heq : (mk a m p).num * (X - C a) ^ m = p * (mk a m p).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hD).2 rfl
  have hDe : ((X - C a) ^ m : K[X]).eval τ = (τ - a) ^ m := by simp
  have hden : (mk a m p).denom.eval τ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hdvd
    apply hτ
    rw [← hDe, hc, eval_mul, h0, zero_mul]
  refine ⟨hden, ?_⟩
  have h2 := congrArg (eval τ) heq
  rw [eval_mul, eval_mul, hDe] at h2
  unfold val
  rw [div_eq_div_iff hden hτ]
  exact h2

private lemma marked_iff (k : ℕ) (a : K) (m : ℕ) (p : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0) :
    Marked k (mk a m p) τ ↔ (numPoly k a m p).eval τ = 0 := by
  obtain ⟨hp, hv⟩ := mk_spec a m p hτ
  unfold Marked numPoly
  rw [eval_prod, Finset.prod_eq_zero_iff, hv]
  constructor
  · rintro ⟨-, i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [div_eq_iff hτ] at h
    simp [h]
  · rintro ⟨i, hi, h⟩
    refine ⟨hp, i, hi, ?_⟩
    rw [div_eq_iff hτ]
    simp at h
    linear_combination h

private lemma bad_sub (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0)
    (hb : τ ∈ Bad k ℓ (mk a m pf) (mk a m pg)) : τ ∈ badSet k ℓ a m pf pg := by
  rcases hb with h | h | h
  · exact absurd h (mk_spec a m pf hτ).1
  · exact absurd h (mk_spec a m pg hτ).1
  · rw [marked_iff k a m pf hτ, marked_iff ℓ a m pg hτ] at h
    unfold badSet
    simp only [Set.mem_setOf_eq]
    tauto

theorem exists_curve {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) {a : K} {m : ℕ} {pf pg : K[X]}
    (hf : numPoly k a m pf ≠ 0) (hg : numPoly ℓ a m pg ≠ 0)
    (hbad : (m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a})
    (hinf : (ParamSet k ℓ a m pf pg).Infinite) : Nonempty (Curve k ℓ) := by
  have key : (Bad k ℓ (mk a m pf) (mk a m pg)).Finite ∧
      (Bad k ℓ (mk a m pf) (mk a m pg)).ncard ≤ 1 := by
    rcases hbad with ⟨hm, hfin, hcard⟩ | hsub
    · have hs : Bad k ℓ (mk a m pf) (mk a m pg) ⊆ badSet k ℓ a m pf pg := by
        intro τ hτ
        exact bad_sub k ℓ a m pf pg (by simp [hm]) hτ
      exact ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans hcard⟩
    · have hs : Bad k ℓ (mk a m pf) (mk a m pg) ⊆ {a} := by
        intro τ hτ
        by_contra hne
        have hne' : τ ≠ a := hne
        exact hne (hsub (bad_sub k ℓ a m pf pg (pow_ne_zero _ (sub_ne_zero.2 hne')) hτ))
      refine ⟨(Set.finite_singleton a).subset hs, ?_⟩
      exact (Set.ncard_le_ncard hs (Set.finite_singleton a)).trans (by simp)
  refine ⟨⟨mk a m pf, mk a m pg, key.1, ?_, ?_⟩⟩
  · unfold badCount
    split_ifs <;> omega
  · refine hinf.mono ?_
    rintro q ⟨h1, h2, τ, hτ, hpf, hpg⟩
    have hτ' : (τ - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hτ)
    obtain ⟨hp1, hv1⟩ := mk_spec a m pf hτ'
    obtain ⟨hp2, hv2⟩ := mk_spec a m pg hτ'
    refine ⟨h1, h2, τ, Set.mem_univ _, hp1, hp2, ?_, ?_⟩
    · rw [hv1, hpf, mul_div_cancel_right₀ _ hτ']
    · rw [hv2, hpg, mul_div_cancel_right₀ _ hτ']

end JSP773.Glue
