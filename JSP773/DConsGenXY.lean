import JSP773.DCut31
import JSP773.DConsGen

/-!
# Appendix D §2, consequence 2 from the double tower, with the vanishing as a hypothesis

`DCut31.consequence_two_of_tower` is the `X`,`Y` analogue of `DCons1.consequence_one`: iterating
(7) in both directions turns the vanishing of the top coefficient of `Φ` into the bivariate moments
that `DCons2.consequence_two` consumes. Like `consequence_one`, it mentions `f` and `g` only
through the exponent function, the leading coefficients and the two theorems that produce the
vanishing, so this file states it with

* an abstract, level-dependent exponent function `ex i j`,
* an abstract leading-coefficient function `L i j` with the factorisation `hL`, and
* **the vanishing itself as a hypothesis** (`hvan`).

`DCons2.consequence_two` needs no two-pole version at all: it is stated over an abstract index
type with abstract `α, β, d, rv`, and never sees `f` or `g`. `DCut31.lean` is read-only here.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- `group_sum_eq_xy_weak` with the leading coefficients and the exponent function abstracted. -/
lemma group_sum_eq_xy_gen {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) {cf cg cα cβ : 𝕜} {L : ℕ → ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i j p, L i j p = cf ^ p.1 * cg ^ p.2.1 *
      ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
        (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i j : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
      ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j))
    (hzero : ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
          (fun p => ex i j p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
      L i j p
      = cf ^ (i * (w + h - 1)) * cg ^ (j * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ (fun _ => R) w p *
          ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
            ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) := by
  rw [← Finset.sum_subset hsub (fun q hq hnot => by
        rw [hL, hzero q hq hnot]; ring),
      Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [hL]
    have hco := iterFamXY_corner (R := R) (Ag := Ag) (Bg := Bg) (A := A) (B := B)
      (hr p hp) hwh (hcol p hp) (hrow p hp) (fun i' => hA p hp i') (fun j' => hB p hp j') i j
    rw [hco, xwt_eq, ywt_eq, pow_add, pow_add]
    simp only [dVg]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, b₁, r₁⟩ := p
    obtain ⟨a₂, b₂, r₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, by omega, hpq.2.2⟩

/-- **Appendix D §2, consequence 2 from the double tower, generic form.** -/
theorem consequence_two_of_tower_gen {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i j p, L i j p = cf ^ p.1 * cg ^ p.2.1 *
      ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
        (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0)
    (hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    (hsub : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2)))
        ⊆ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j))
    (hzero : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∀ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
        p ∉ G.image (fun p => (p.1 + i * (w + h - 1), (p.2.1 + j * (w + h - 1), p.2.2))) →
        (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0)
    (hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter (fun p => ex i j p = E i j),
        L i j p = 0)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, p.2.2 = r₀ → (R p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hrel : ∀ i j : ℕ, (j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀) →
      ∑ p ∈ G, dVg cf cg cα cβ (fun _ => R) w p *
        ((∏ u ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * u + shiftK Ag w h))) *
          ∏ v ∈ range j, (betaV Bg p + (((w : 𝕜) + h - 1) * v + shiftKY Bg w h))) = 0 := by
    rintro i j ⟨hj, hij⟩
    have hzero' := hvan i j hj hij
    rw [group_sum_eq_xy_gen hwh hL i j hr hcol hrow hA hB (hsub i j hj hij)
      (hzero i j hj hij)] at hzero'
    rcases mul_eq_zero.mp hzero' with h1 | h1
    · exact absurd h1 (mul_ne_zero (pow_ne_zero _ hcf) (pow_ne_zero _ hcg))
    · exact h1
  have hmom := moments_of_biv_shift_relations_gen (S := G)
    (α := fun p => (alphaV Ag p : 𝕜)) (β := fun p => (betaV Bg p : 𝕜))
    (d := fun p => dVg cf cg cα cβ (fun _ => R) w p)
    (c₁ := (w : 𝕜) + h - 1) (K₁ := shiftK Ag w h)
    (c₂ := (w : 𝕜) + h - 1) (K₂ := shiftKY Bg w h)
    (Allowed := fun i j => j ≤ r₀ ∧ i + j + 1 ≤ r₀ + s₀)
    (fun i j i' j' hi hj hij => ⟨le_trans hj hij.1, by omega⟩) hrel
  intro p hp hpr
  have hd : dVg cf cg cα cβ (fun _ => R) w p = 0 :=
    consequence_two (S := G) (α := fun q => (alphaV Ag q : 𝕜))
      (β := fun q => (betaV Bg q : 𝕜)) (d := fun q => dVg cf cg cα cβ (fun _ => R) w q)
      (rv := fun q => q.2.2) hρ hlin hle₀ hcard₀ hinj₀
      (fun i j hj hij => hmom i j ⟨hj, hij⟩) p hp hpr
  rw [dVg] at hd
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 (pow_ne_zero _ hcf)
    · exact absurd h6 (pow_ne_zero _ hcg)
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 (pow_ne_zero _ hcα)
      · exact absurd h7 (pow_ne_zero _ hcβ)

end JSP773.DSec1
