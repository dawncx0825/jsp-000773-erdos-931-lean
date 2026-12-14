import JSP773.DGlobal

/-!
# Appendix D §2: the relation carried by a least-slack group

`JSP773.DSec1.no_unique_least_slack` is the special case of this in which the least-slack group is a
single monomial. In general, if `E₀` is the largest exponent `expo` reached by a monomial of `R`,
and some monomial reaching it has positive slack, then the coefficient of `Φ` at `E₀` has to
vanish: otherwise `deg Φ = E₀`, and `Den ∣ (X - t*)^(w-1) Φ` would force
`deg Den ≤ w - 1 + E₀`, while the slack identity gives `deg Den = E₀ + w + D` with `D ≥ 1`.

That vanishing coefficient is Peilin Liu's "the vanished differential gives a relation among the
least-slack coefficients": by `phi_eq_sum` only the monomials reaching `E₀` contribute to it.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

/-- **Appendix D §2, the relation.** The top coefficient of `Φ` vanishes. -/
theorem least_slack_relation {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    {E₀ : ℕ} {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (hE₀ : expo k ℓ f.natDegree g.natDegree w p₀ = E₀)
    (hpos₀ : 0 < slack k ℓ f.natDegree g.natDegree w x y p₀)
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀) :
    (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff E₀ = 0 := by
  by_contra hcoeff
  have hr₀ : p₀.2.2 ≤ w := by
    simp only [mem_product, mem_range] at hp₀; omega
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) := ⟨_, rfl⟩
  have hid : ((expo k ℓ f.natDegree g.natDegree w p₀ + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p₀ = (D : ℤ) :=
    hD ▸ slack_identity hf hg hxw hyw hr₀
  have hdegle : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).natDegree ≤ E₀ := by
    rw [phi_eq_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      exact hmax p hp hc
  have hdeg : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).natDegree = E₀ :=
    natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) ≠ 0 := by
    intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hq : (X - C tstar) ^ (w - 1) *
      Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ
  have hdvd := den_dvd hf hg hxs hys hcB hR hx hy hxw hyw hlone hT
  have hle := natDegree_le_of_dvd hdvd hq
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hΦ, natDegree_pow, natDegree_X_sub_C,
    mul_one, hdeg, natDegree_den hf hg, ← hD] at hle
  rw [hE₀] at hid
  push_cast at hid
  omega

/-- The single-monomial case of `least_slack_relation` is `no_unique_least_slack`: a check that the
group statement really generalises §1. -/
theorem no_unique_least_slack' {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP xs f k ∧ τ ∉ marksP ys g ℓ) ∨ (τ ∈ marksP ys g ℓ ∧ τ ∉ marksP xs f k) → τ = tstar)
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ f.natDegree g.natDegree w x y p₀ < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  have hr : ∀ p ∈ S, p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega
  have hid : ∀ p ∈ S, ((expo k ℓ f.natDegree g.natDegree w p + w : ℕ) : ℤ) +
      slack k ℓ f.natDegree g.natDegree w x y p
      = (((w - x) * (k * f.natDegree) + (w - y) * (ℓ * g.natDegree) : ℕ) : ℤ) :=
    fun p hp => slack_identity hf hg hxw hyw (hr p hp)
  -- the unique least slack is the strict maximum of `expo`
  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p < expo k ℓ f.natDegree g.natDegree w p₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    push_cast at h1 h2; omega
  have hmax : ∀ p ∈ S, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ expo k ℓ f.natDegree g.natDegree w p₀ := by
    intro p hp hc
    by_cases hpp : p = p₀
    · rw [hpp]
    · exact (hlt p hp hpp hc).le
  -- only the `p₀` summand reaches `E₀`, so the coefficient there is nonzero
  have hcoeff : (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff
      (expo k ℓ f.natDegree g.natDegree w p₀) ≠ 0 := by
    rw [phi_eq_sum, finsetSum_coeff, ← hS, sum_eq_single p₀]
    · have hd := natDegree_term (xs := xs) (ys := ys) (k := k) (ℓ := ℓ) hf hg hcA hcB R w p₀ hc₀
      rw [← hd, coeff_natDegree, leadingCoeff_ne_zero]
      exact term_ne_zero (xs := xs) (ys := ys) hf hg hcA hcB R w p₀ hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [term_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  exact hcoeff (least_slack_relation hf hg hxs hys hcA hcB hR hx hy hxw hyw hlone hT hp₀ hc₀ rfl
    (hpos p₀ hp₀ hc₀) hmax)

/-! ### The relation as a sum over the least-slack group -/

/-- The leading coefficient of a term factorises over its three parts. -/
lemma leadingCoeff_term (R : ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) :
    (term R w f g α β p).leadingCoeff
      = f.leadingCoeff ^ p.1 * g.leadingCoeff ^ p.2.1 *
        ((R p.1 p.2.1).coeff p.2.2 * (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
  simp only [term, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C]
  ring

/-- **Appendix D §2.** At a maximal exponent only the monomials reaching it contribute to the
coefficient of `Φ`, and each contributes its leading coefficient. -/
lemma phi_coeff_top {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {cA cB : 𝕜}
    (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) {E₀ : ℕ}
    (hmax : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀) :
    (Phi R A B w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k)).coeff E₀
      = ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀),
        (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).leadingCoeff := by
  rw [phi_eq_sum, finsetSum_coeff,
    ← sum_filter_add_sum_filter_not (range A ×ˢ (range B ×ˢ range (w + 1)))
      (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀)]
  have h2 : ∑ p ∈ (range A ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => ¬ expo k ℓ f.natDegree g.natDegree w p = E₀),
      (term R w f g (alphaP cA ys f g ℓ) (betaP cB xs f g k) p).coeff E₀ = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [mem_filter] at hp
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [term_eq_zero hc, coeff_zero]
    · refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc]
      exact lt_of_le_of_ne (hmax p hp.1 hc) hp.2
  rw [h2, add_zero]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [term_eq_zero hc, coeff_zero, leadingCoeff_zero]
  · rw [← hp.2, ← natDegree_term (xs := xs) (ys := ys) hf hg hcA hcB R w p hc, coeff_natDegree]

end JSP773.DSec1
