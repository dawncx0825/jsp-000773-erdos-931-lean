import JSP773.DConsGenXY
import JSP773.DTwoPoleExpo
import JSP773.DTwoPoleChange

/-!
# Appendix D §2, consequence 2 from the double tower, two-pole (Laurent) case

The Laurent instance of `consequence_two_of_tower_gen`: the vanishing comes from
`least_slack_relation_two` expanded by `phiH_coeff_top`, exactly as in `consequence_one_two`.
As there, the one extra hypothesis over the one-pole case is `hsl`: every monomial of every level
of the tower has slack `≥ 0` (regularity at `t = 0`), which `DTwoPoleSlack.slack_nonneg_of_le`
discharges from the manuscript's iteration bound.

The filters are stated on `expoH`; by `DTwoPoleExpo.filter_expoH_eq_filter_expo` they are the same
sets as the `expo` filters of §3, so the combinatorial hypotheses proved there carry over.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Appendix D §2, consequence 2 from the double tower, two-pole case.**

This is §2's own statement, with the filters on `expoH`, kept because that is the form the
manuscript states.  §3.1's chain does not go through it: `DTwoPoleExcl.exclusion_of_tower_two`
calls `consequence_two_of_tower_gen` directly with `ex := expo`, so that §3's combinatorial
hypotheses are reused verbatim instead of being transported level by level. -/
theorem consequence_two_of_tower_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
        ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expoH k ℓ m n (A i) (B j) w p = E i j))
    (hzero : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
            (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p ≤ E i j)
    (hwit : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p₀ ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p₀ = E i j →
          0 < slack k ℓ m n w x y p₀)
    -- `hsl` is redundant: `hmaxE` (level-wise maximality of the expo) together with the positive
    -- branch of `hwit` already forces `0 < slack` on the whole support of each level, because
    -- `expo + slack` is constant on the index box (`slack_identityH`).  See
    -- `DSlackSupp.slack_pos_of_expoH_max`.  It is kept as a hypothesis because the shape below is
    -- the one the independent review checked, and because dropping it would change this theorem's
    -- signature and every caller's.
    (hsl : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)),
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, p.2.2 = r₀ → (R p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hFne : F₀ ≠ 0 := fun hh => hF0 (by simp [hh])
  have hGne : G₀ ≠ 0 := fun hh => hG0 (by simp [hh])
  set gi : ℕ → 𝕜 := fun t : ℕ => (t : 𝕜) with hgi
  have hinjg : ∀ j : ℕ, Set.InjOn gi (range j : Set ℕ) :=
    fun _ i _ j _ hij => Nat.cast_injective hij
  set α := alphaL cA gi F₀ G₀ m n k ℓ with hαdef
  set β := betaL cB gi F₀ G₀ m n k ℓ with hβdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hL : ∀ i j p,
      (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i j p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]
  have hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β
          p).leadingCoeff = 0 := by
    intro i j hj hij
    by_cases hex : ∃ p₀ ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) (B j) w p = E i j),
        (iterFamXY R Ag Bg w h A B i j p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0
    · obtain ⟨p₀, hp₀f, hc₀⟩ := hex
      have hp₀mem := (Finset.mem_filter.1 hp₀f).1
      have hE₀ := (Finset.mem_filter.1 hp₀f).2
      have hpos₀ := hwit i j hj hij p₀ hp₀mem hc₀ hE₀
      rw [hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB
          (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w (hmaxE i j hj hij)]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => iterFamY_natDegree_le (iterFam_natDegree_le hR Ag h A i) Bg h B j a b)
        hxw hyw hmatch (hT i j) (hsl i j hj hij) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i j hj hij)
    · push_neg at hex
      refine Finset.sum_eq_zero fun p hp => ?_
      have hc : (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := hex p hp
      simp [termH, hc]
  exact consequence_two_of_tower_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i j p => (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n)
      α β p).leadingCoeff)
    (ex := fun i j => expoH k ℓ m n (A i) (B j) w)
    hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hr hcol hrow hA hB
    hsub hzero hvan hρ hlin hle₀ hcard₀ hinj₀

end JSP773.DSec1
