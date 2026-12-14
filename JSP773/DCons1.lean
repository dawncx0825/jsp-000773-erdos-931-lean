import JSP773.DGroup
import JSP773.DTop
import JSP773.DVander
import JSP773.DPresY

/-!
# Appendix D §2, consequence 1

Peilin Liu: *"If the least-slack group has `s` distinct `α`'s, one per term, and `D > c(s-1)`, the
Vandermonde matrix is invertible. This is impossible."*

Here `α = a - k r` and, on the step-1 grid of `JSP773.Strict.lev`, one application of `Δ_X` raises
the `X` exponent by `c = w + h - 1` and multiplies the coefficient at that exponent by
`α + (w - h A)` with `A = k - 1` (`JSP773.DSec1.dxFam_top`). So `i` applications multiply it by a
product of `i` linear factors in `α` with successive increments `c`
(`JSP773.DSec1.dx_iter_top`), and the vanishing of the top coefficient of `Φ`
(`JSP773.DSec1.least_slack_relation`, expanded by `JSP773.DSec1.phi_coeff_top`) becomes one
Vandermonde-type relation for each `i`. With `s` relations and `s` distinct `α`'s every coefficient
of the group vanishes (`JSP773.DSec1.eq_zero_of_shift_relations_one`), contradicting that the
relation is nonzero.

Two bookkeeping facts are hypotheses of `group_sum_eq`: that the monomials of `F i` reaching the
raised exponent are exactly the `i`-shift of the group (`hfil`), and that within each column of the
group the exponent stays maximal (`hmaxcol`). Both are supplied by the slack arithmetic of §3,
where the cuts are chosen so that all new slacks stay positive.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

/-- `α = a - k r`, the invariant of a monomial that the `X` operator acts on. -/
def alphaV (Ag : ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 := (p.1 : 𝕜) - ((Ag : 𝕜) + 1) * p.2.2

/-- The constant `w - h A` added at every level. -/
def shiftK (Ag w h : ℕ) : 𝕜 := (w : 𝕜) - h * Ag

/-- The coefficient of a monomial of the original relation, with its nonzero leading constants. -/
def dV (F : ℕ → ℕ → ℕ → 𝕜[X]) (w : ℕ) (f g α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  f.leadingCoeff ^ p.1 * g.leadingCoeff ^ p.2.1 *
    ((F 0 p.1 p.2.1).coeff p.2.2 * (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2)))

/-- The weight polynomial of `dx_iter_top`, written in the form `eq_zero_of_shift_relations_one`
expects: a product of `i` linear factors in `α` with increments `c = w + h - 1`. -/
lemma xwt_eq (Ag w h : ℕ) (p : ℕ × ℕ × ℕ) (i : ℕ) :
    (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
        + ((w : 𝕜) - h * Ag)))
      = ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  refine prod_congr rfl fun t _ => ?_
  unfold alphaV shiftK
  ring

/-- **The relation carried by the group after `i` applications of `Δ_X`.** -/
lemma group_sum_eq {f g : 𝕜[X]} {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {α β : 𝕜[X]} {k ℓ : ℕ} {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2))) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      (term (F i) w f g α β p).leadingCoeff
      = f.leadingCoeff ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dV F w f g α β p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  rw [hfil, sum_image, mul_sum]
  · refine sum_congr rfl fun p hp => ?_
    rw [leadingCoeff_term]
    have hco : (F i (p.1 + i * (w + h - 1)) p.2.1).coeff p.2.2
        = (∏ t ∈ range i, (((p.1 : 𝕜) + t * ((w : 𝕜) + h - 1) - ((Ag : 𝕜) + 1) * p.2.2)
            + ((w : 𝕜) - h * Ag))) * (F 0 p.1 p.2.1).coeff p.2.2 :=
      dx_iter_top hF (hr p hp) hwh (fun j => hmaxcol p hp j) (fun j => hAcol p hp j) i
    rw [hco, xwt_eq, pow_add, dV]
    ring
  · intro p _ q _ hpq
    obtain ⟨a₁, rest₁⟩ := p
    obtain ⟨a₂, rest₂⟩ := q
    simp only [Prod.mk.injEq] at hpq ⊢
    exact ⟨by omega, hpq.2⟩

/-- **Appendix D §2, consequence 1.** A least-slack group with `s` distinct `α`'s, one per term,
has all its coefficients zero — so no such group exists in a nonzero relation. The grids are the
step-1 grids `0, 1, …` of `JSP773.Strict.lev`, the ones condition (3) is stated on. -/
theorem consequence_one {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ}
    {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h x y : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    (hR : ∀ i a b, (F i a b).natDegree ≤ w)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hT : ∀ i, Cond3 (F i) cA cB k ℓ (A i) B w x y)
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hfil : ∀ i < s, (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i)
      = G.image (fun p => (p.1 + i * (w + h - 1), p.2)))
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≤ E i)
    (hwit : ∀ i < s, ∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
        expo k ℓ f.natDegree g.natDegree w p₀ = E i ∧
        0 < slack k ℓ f.natDegree g.natDegree w x y p₀)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hxs : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range k : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hys : Set.InjOn (fun n : ℕ => (n : 𝕜)) (range ℓ : Set ℕ) :=
    fun i _ j _ hij => Nat.cast_injective hij
  have hα := alphaP_ne_zero (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA ℓ
  have hβ := betaP_ne_zero (xs := fun n : ℕ => (n : 𝕜)) hf hg hcB k
  set αP := alphaP cA (fun n : ℕ => (n : 𝕜)) f g ℓ with hαdef
  set βP := betaP cB (fun n : ℕ => (n : 𝕜)) f g k with hβdef
  have hrel : ∀ i < s, ∑ p ∈ G, dV F w f g αP βP p *
      ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) = 0 := by
    intro i hi
    obtain ⟨p₀, hp₀mem, hc₀, hE₀, hpos₀⟩ := hwit i hi
    have hzero : ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g αP βP p).leadingCoeff = 0 := by
      rw [hαdef, hβdef, ← phi_coeff_top (xs := fun n : ℕ => (n : 𝕜))
        (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA hcB (F i) (A i) B w (hmaxE i hi)]
      exact least_slack_relation (A := A i) (B := B) hf hg hxs hys hcA hcB
        (fun a b => hR i a b) hx hy hxw hyw hlone (hT i) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i hi)
    rw [group_sum_eq hF hwh i hr hmaxcol hAcol (hfil i hi)] at hzero
    have hpow : (f.leadingCoeff : 𝕜) ^ (i * (w + h - 1)) ≠ 0 :=
      pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
    exact (mul_eq_zero.mp hzero).resolve_left hpow
  intro p hp
  have hd : dV F w f g αP βP p = 0 :=
    eq_zero_of_shift_relations_one (α := fun q => (alphaV Ag q : 𝕜))
      (d := fun q => dV F w f g αP βP q) (c := (w : 𝕜) + h - 1) (K := shiftK Ag w h)
      hcard hinj hrel p hp
  rw [dV] at hd
  have h1 : (f.leadingCoeff : 𝕜) ^ p.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0)
  have h2 : (g.leadingCoeff : 𝕜) ^ p.2.1 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)
  have h3 : (αP.leadingCoeff : 𝕜) ^ p.2.2 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hα)
  have h4 : (βP.leadingCoeff : 𝕜) ^ (w - p.2.2) ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hβ)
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
