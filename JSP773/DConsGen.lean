import JSP773.DCons1

/-!
# Appendix D §2, consequence 1, with the vanishing as a hypothesis

`DCons1.consequence_one` mentions `f` and `g` in only three places: the exponent function `expo`
(inside `hfil`, `hmaxE`, `hwit`), the leading coefficients `f.leadingCoeff`, `g.leadingCoeff`, and
the two theorems that produce the vanishing of the top coefficient of `Φ`
(`least_slack_relation`, `phi_coeff_top`). Everything after that vanishing — `dx_iter_top`, the
Vandermonde argument of `eq_zero_of_shift_relations_one` — is pure bookkeeping on the group.

So this file states the same conclusion with

* an abstract, level-dependent exponent function `ex` in place of
  `expo k ℓ f.natDegree g.natDegree w` (level-dependent because `expoH` carries the padding
  exponents `A - a` and `B - b`, so it changes with the level's own `A i`), and
* an abstract leading-coefficient function `L` with the factorisation `hL`, and
* **the vanishing itself as a hypothesis** (`hvan`).

The one-pole case instantiates `ex := fun _ => expo …`, `L i := (term (F i) w f g α β ·).leadingCoeff` and
discharges `hvan` by `least_slack_relation` + `phi_coeff_top`; the two-pole (Laurent) case
instantiates `ex := fun i => expoH k ℓ m n (A i) B w`, `L i := (termH (F i) A B w F (X^m) G (X^n) α β ·).leadingCoeff` and
discharges `hvan` by `least_slack_relation_two` + `phiH_coeff_top` (file `DTwoPoleCons1`). Note
that in the Laurent case the two padding factors `X^m`, `X^n` are monic, so they contribute `1` to
every leading coefficient and the factorisation `hL` has exactly the same shape in both cases.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- `dV` with the four leading coefficients abstracted into scalars. -/
def dVg (cf cg cα cβ : 𝕜) (F : ℕ → ℕ → ℕ → 𝕜[X]) (w : ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  cf ^ p.1 * cg ^ p.2.1 *
    ((F 0 p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2)))

/-- `group_sum_eq` with the leading coefficients and the exponent function abstracted. -/
lemma group_sum_eq_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2))) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p
      = cf ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dVg cf cg cα cβ F w p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  rw [hfil, sum_image, mul_sum]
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

/-- **Appendix D §2, consequence 1, generic form.** Given the vanishing of the top coefficient at
every level `i < s` (`hvan`), a group with `s` distinct `α`'s has all its coefficients zero. -/
theorem consequence_one_gen {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {cf cg cα cβ : 𝕜} (hcf : cf ≠ 0) (hcg : cg ≠ 0) (hcα : cα ≠ 0) (hcβ : cβ ≠ 0)
    {L : ℕ → ℕ × ℕ × ℕ → 𝕜} {ex : ℕ → ℕ × ℕ × ℕ → ℕ}
    (hL : ∀ i p, L i p = cf ^ p.1 * cg ^ p.2.1 *
      ((F i p.1 p.2.1).coeff p.2.2 * (cα ^ p.2.2 * cβ ^ (w - p.2.2))))
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : ∀ i < s, (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2)))
    (hvan : ∀ i < s,
      ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter (fun p => ex i p = E i), L i p = 0)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  have hrel : ∀ i < s, ∑ p ∈ G, dVg cf cg cα cβ F w p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    have hzero := hvan i hi
    rw [group_sum_eq_gen hF hwh hL i hr hmaxcol hAcol (hfil i hi)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hcf)
  intro p hp
  have hd : dVg cf cg cα cβ F w p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dVg cf cg cα cβ F w q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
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
