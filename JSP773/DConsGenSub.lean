import JSP773.DConsGen

/-!
# Consequence 1 in the shape the single tower provides, generic form

`DX32.group_sum_eq_sub` and `DX32.consequence_one_sub` are `group_sum_eq` and `consequence_one`
with the exact description of a level set weakened to a containment plus the vanishing outside it,
and with the witness allowed to be absent at a level that is already zero.  This file repeats them
in the generic form of `DConsGen`: the leading coefficients are four scalars, the level function is
abstract, and the vanishing of the top coefficient of `Φ` is a hypothesis.

The two-pole (Laurent) case instantiates them in `DTwoPoleCons1Sub.lean`; the one-pole case is
`DX32`'s own pair, which stays read-only.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **`group_sum_eq_gen` with the level set only contained in the group's image.** -/
lemma group_sum_eq_sub_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i))
    (hz : ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p
      = cf ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ F w p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  classical
  have hsplit : ∑ p ∈ G.image (fun p => (p.1 + i * (w + h - 1), p.2)), L i p
      = ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p :=
    Finset.sum_subset hsub fun p hp hnp => by rw [hL, hz p hp hnp]; ring
  rw [← hsplit, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [hL]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dVg]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

/-- **Consequence 1 in the tower's shape, generic form.** -/
theorem consequence_one_sub_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => ex i p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0)
    (hvan : ∀ i < s,
      ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p = 0)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
  have hrel : ∀ i < s, ∑ p ∈ G, dVg cf cg cα cβ F w p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    have hzero := hvan i hi
    rw [group_sum_eq_sub_gen hF hwh hL i hr hmaxcol hAcol (hsub i hi) (hz i hi)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hcf)
  intro p hp
  have hd : dVg cf cg cα cβ F w p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dVg cf cg cα cβ F w q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
  rw [dVg] at hd
  have h1 : (cf : 𝕜) ^ p.1 ≠ 0 := pow_ne_zero _ hcf
  have h2 : (cg : 𝕜) ^ p.2.1 ≠ 0 := pow_ne_zero _ hcg
  have h3 : (cα : 𝕜) ^ p.2.2 ≠ 0 := pow_ne_zero _ hcα
  have h4 : (cβ : 𝕜) ^ (w - p.2.2) ≠ 0 := pow_ne_zero _ hcβ
  rcases mul_eq_zero.mp hd with h5 | h5
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 h1
    · exact absurd h6 h2
  · rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · rcases mul_eq_zero.mp h6 with h7 | h7
      · exact absurd h7 h3
      · exact absurd h7 h4

end JSP773.DSec1
