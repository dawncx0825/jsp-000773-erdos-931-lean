import JSP773.DTwoPole

/-!
# Appendix D §2, two-pole (Laurent) case: the relation carried by a least-slack group

`no_unique_least_slack_two` is the special case of `least_slack_relation_two` in which the
least-slack group is a single monomial. The proof is the same as in the one-pole case
(`DGroup.least_slack_relation`), with two changes:

* the prefactor `(X - t*)^(w-1)` of the one-pole case is replaced by `X^U`, so the degree count
  is `deg Den + U ≤ E₀` against `deg Den + U = E₀ + slack p₀`, and one monomial of positive
  slack at the top exponent already gives the contradiction;
* `X^U ∣ Φ♭` needs regularity at `t = 0`, i.e. **every** monomial of `R` must have slack `≥ 0`
  (hypothesis `hsl`). The one-pole chain never needed this: a polynomial has no pole at `0`.
  This is the manuscript's "all new slacks are positive" (Unequal-lengths.md, §2 last paragraph).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

/-- The leading coefficient of a padded term factorises over its three parts. -/
lemma leadingCoeff_termH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X])
    (p : ℕ × ℕ × ℕ) :
    (termH R A B w f₀ f₁ g₀ g₁ α β p).leadingCoeff
      = (f₀.leadingCoeff ^ p.1 * f₁.leadingCoeff ^ (A - p.1)) *
        (g₀.leadingCoeff ^ p.2.1 * g₁.leadingCoeff ^ (B - p.2.1)) *
        ((R p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
  simp only [termH, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C]
  ring

/-- In the Laurent setting the degree of a term is `expoH`. -/
lemma natDegree_termH_expoH {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ) p).natDegree = expoH k ℓ m n A B w p := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  rw [natDegree_termH hFne (pow_ne_zero _ X_ne_zero) hGne (pow_ne_zero _ X_ne_zero)
      (alphaL_ne_zero hm hn hF hF0 hG0 hcA) (betaL_ne_zero hm hn hG hF0 hG0 hcB) hc,
    hF, hG, natDegree_X_pow, natDegree_X_pow, natDegree_alphaL hm hn hF hG hF0 hG0 hcA,
    natDegree_betaL hm hn hF hG hF0 hG0 hcB, expoH]

/-- At a maximal exponent only the monomials reaching it contribute to the coefficient of `Φ♭`,
and each contributes its leading coefficient. -/
lemma phiH_coeff_top {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {E₀ : ℕ}
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p ≤ E₀) :
    (PhiH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ)).coeff E₀
      = ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expoH k ℓ m n A B w p = E₀),
        (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
          (betaL cB xs F G m n k ℓ) p).leadingCoeff := by
  rw [phiH_eq_sum, finset_sum_coeff,
    ← sum_filter_add_sum_filter_not (range A ×ˢ (range B ×ˢ range (w + 1)))
      (fun p => expoH k ℓ m n A B w p = E₀)]
  have h2 : ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => ¬ expoH k ℓ m n A B w p = E₀),
      (termH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
        (betaL cB xs F G m n k ℓ) p).coeff E₀ = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [mem_filter] at hp
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc]
      exact lt_of_le_of_ne (hmax p hp.1 hc) hp.2
  rw [h2, add_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [termH_eq_zero hc, coeff_zero, leadingCoeff_zero]
  · rw [← hp.2, ← natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc, coeff_natDegree]

/-- **Appendix D §2, two-pole (Laurent) case: the relation.** The top coefficient of `Φ♭`
vanishes. -/
theorem least_slack_relation_two {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    -- `hsl` is redundant: `hmax` (the expo of `p₀` is maximal on the support) together with
    -- `hpos₀` (`slack` is positive at `p₀`) already forces `0 ≤ slack` — indeed `0 < slack` — at
    -- every point of the support, because `expo + slack` is constant on the index box
    -- (`slack_identityH`).  See `DSlackSupp.slack_pos_of_expoH_max`.  It is kept as a hypothesis
    -- because the shape below is the one the independent review checked, and because dropping it
    -- would change this theorem's signature and every caller's.
    (hsl : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 ≤ slack k ℓ m n w x y p)
    {E₀ : ℕ} {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (hE₀ : expoH k ℓ m n A B w p₀ = E₀)
    (hpos₀ : 0 < slack k ℓ m n w x y p₀)
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p ≤ E₀) :
    (PhiH R A B w F (X ^ m) G (X ^ n) (alphaL cA ys F G m n k ℓ)
      (betaL cB xs F G m n k ℓ)).coeff E₀ = 0 := by
  by_contra hcoeff
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  set α := alphaL cA ys F G m n k ℓ with hαdef
  set β := betaL cB xs F G m n k ℓ with hβdef
  set U := m * A + n * B + m * k * x + n * ℓ * y with hU
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n) α β with hΦdef
  have hrange : ∀ p ∈ S, p.1 < A ∧ p.2.1 < B ∧ p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega
  have hdegt : ∀ p, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      (termH R A B w F (X ^ m) G (X ^ n) α β p).natDegree = expoH k ℓ m n A B w p :=
    fun p hc => natDegree_termH_expoH hm hn hF hG hF0 hG0 hcA hcB R A B w hc
  -- the degree of `Φ♭` is exactly `E₀`
  have hdegle : Φ.natDegree ≤ E₀ := by
    rw [hΦdef, phiH_eq_sum, ← hS]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [hdegt p hc]; exact hmax p hp hc
  have hΦ : Φ ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  -- regularity at `0` and the denominator
  have hXU : (X : 𝕜[X]) ^ U ∣ Φ := by
    rw [hΦdef, hαdef, hβdef]
    exact X_pow_dvd_PhiH hk hl hU hsl
  have hdvd := denL_dvd hm hn hF hG hF0 hG0 hxs hys hcB hR hxw hyw hmatch hXU hT
  have hDenne : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))
  have hle := natDegree_le_of_dvd hdvd hΦ
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U := ⟨_, rfl⟩
  rw [natDegree_mul hDenne (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_DenL hm hn hF hG hF0 hG0, natDegree_X_pow, ← hD] at hle
  obtain ⟨ha, hb, hr⟩ := hrange p₀ hp₀
  have hid : ((expoH k ℓ m n A B w p₀ : ℕ) : ℤ) + slack k ℓ m n w x y p₀ =
      (((w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U : ℕ) : ℤ) :=
    slack_identityH hk hl hxw hyw hU ha hb hr
  rw [hE₀, ← hD] at hid
  have hdeg : Φ.natDegree = E₀ := natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  rw [hdeg] at hle
  push_cast at hid
  omega

end JSP773.DSec1
