import JSP773.DConsGenSub
import JSP773.DTwoPoleGroup
import JSP773.DTwoPoleChange
import JSP773.DTwoPoleSlack

/-!
# Appendix D §2, consequence 1 in the single tower's shape, two-pole (Laurent) case

`DX32.consequence_one_sub` is the form §3.2's single `X` tower uses: the level set is only
*contained* in the group's image, the coefficients vanish on the rest of it, and the witness may be
missing at a level where every coefficient of the level set already vanishes.  This file is its
Laurent instance, built from `DConsGenSub.consequence_one_sub_gen` exactly as
`DTwoPoleCons1.consequence_one_two` is built from `DConsGen.consequence_one_gen`.

Callers replace only `F₀`: the relation `R`, condition (3) (`Cond3`) and the counting are the
one-pole ones, unchanged.  The one extra hypothesis over `DX32`'s is `hsl` (slack `≥ 0` at every
nonvanishing monomial), which is regularity at `t = 0`; `DTwoPoleSlack.slack_nonneg_of_le`
discharges it from the iteration bound.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Consequence 1 in the single tower's shape, two-pole case.** -/
theorem consequence_one_sub_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h x y : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hFam : ∀ i, R (i + 1) = dxFam (R i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    (hR : ∀ i a b, (R i a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i, Cond3 (R i) cA cB k ℓ (A i) B w x y)
    {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} {s : ℕ} (hcard : G.card ≤ s)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (R j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) B w p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n (A i) B w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (R i p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → expoH k ℓ m n (A i) B w p ≤ E i)
    (hwit : ∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → expoH k ℓ m n (A i) B w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (R i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧ expoH k ℓ m n (A i) B w p₀ = E i ∧
          0 < slack k ℓ m n w x y p₀))
    -- `hsl` is redundant: `hmaxE` (level-wise maximality of the expo) together with the positive
    -- branch of `hwit` already forces `0 < slack` on the whole support of each level, because
    -- `expo + slack` is constant on the index box (`slack_identityH`).  See
    -- `DSlackSupp.slack_pos_of_expoH_max`.  It is kept as a hypothesis because the shape below is
    -- the one the independent review checked, and because dropping it would change this theorem's
    -- signature and every caller's.
    (hsl : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (R i p.1 p.2.1).coeff p.2.2 ≠ 0 → 0 ≤ slack k ℓ m n w x y p)
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (R 0 p.1 p.2.1).coeff p.2.2 = 0 := by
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
  have hL : ∀ i p, (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((R i p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]
  have hvan : ∀ i < s, ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
      (fun p => expoH k ℓ m n (A i) B w p = E i),
      (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff = 0 := by
    intro i hi
    rcases hwit i hi with hnone | ⟨p₀, hp₀, hc₀, hE₀, hpos₀⟩
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      by_cases hc : (R i p.1 p.2.1).coeff p.2.2 = 0
      · rw [hL, hc]; ring
      · exact absurd hp.2 (hnone p hp.1 hc)
    · rw [hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB (R i) (A i) B w
          (hmaxE i hi)]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => hR i a b) hxw hyw hmatch (hT i) (hsl i hi) hp₀ hc₀ hE₀ hpos₀ (hmaxE i hi)
  exact consequence_one_sub_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i p => (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff)
    (ex := fun i => expoH k ℓ m n (A i) B w)
    hFam hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hcard hr hmaxcol hAcol
    hsub hz hvan hinj

end JSP773.DSec1
