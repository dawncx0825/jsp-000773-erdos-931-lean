import JSP773.DX32
import JSP773.DTwoPoleCons1Sub
import JSP773.DTwoPoleExpo

/-!
# §3.2's `X` tower with the vanishing abstracted

`DX32`'s chain enters `f` and `g` at exactly one place, `consequence_one_sub`, and everything
above it reads only the two degrees.  `XCons1` is that one place as a proposition: "consequence 1
in the single tower's shape holds for these parameters".  `xCons1_of_lone` discharges it in the
one-pole case (it *is* `DX32.consequence_one_sub`) and `xCons1_two` in the two-pole (Laurent)
case.  `DX32.lean` itself is untouched.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Consequence 1 in the single tower's shape, as a proposition in the two degrees alone.**
Exactly `DX32.consequence_one_sub`'s statement with `f.natDegree, g.natDegree` replaced by `m, n`
and the one-pole hypothesis `hlone` removed. -/
def XCons1 (cA cB : 𝕜) (k ℓ m n : ℕ) : Prop :=
  ∀ (F : ℕ → ℕ → ℕ → 𝕜[X]) (Ag w h x y : ℕ) (A : ℕ → ℕ) (B : ℕ),
    (∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) → 1 ≤ w + h →
    (∀ i a b, (F i a b).natDegree ≤ w) → 1 ≤ x → 1 ≤ y → x ≤ w → y ≤ w →
    (∀ i, Cond3 (F i) cA cB k ℓ (A i) B w x y) →
    ∀ (E : ℕ → ℕ) (G : Finset (ℕ × ℕ × ℕ)) (s : ℕ), G.card ≤ s →
    (∀ p ∈ G, p.2.2 ≤ w) →
    (∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0) →
    (∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j) →
    (∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E i)) →
    (∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) →
    (∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ m n w p ≤ E i) →
    (∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ m n w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧ expo k ℓ m n w p₀ = E i ∧
          0 < slack k ℓ m n w x y p₀)) →
    (∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) →
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0

/-- **The one-pole case discharges `XCons1`.**  A thin wrapper around
`DX32.consequence_one_sub`. -/
theorem xCons1_of_lone {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar) :
    XCons1 cA cB k ℓ f.natDegree g.natDegree := by
  intro F Ag w h x y A B hF hwh hR hx hy hxw hyw hT E G s hcard hr hmaxcol hAcol hsub hz
    hmaxE hwit hinj
  exact consequence_one_sub hf hg hcA hcB hF hwh hR hx hy hxw hyw hlone hT hcard hr hmaxcol
    hAcol hsub hz hmaxE hwit hinj

/-- **The two-pole (Laurent) case discharges `XCons1`.**  Built from
`DConsGenSub.consequence_one_sub_gen` with the level sets read through `expo`, so §3.2's
combinatorics is reused verbatim; `DTwoPoleExpo.filter_expoH_eq_filter_expo` transports each level
set to the `expoH` one that `phiH_coeff_top` and `least_slack_relation_two` speak about.

As in `DTwoPoleExcl.exclusion_of_tower_two`, the regularity obligation (slack `≥ 0` everywhere) is
not an extra hypothesis: at a level carrying a witness of positive slack every other monomial has
a no larger exponent, hence a no smaller slack. -/
theorem xCons1_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0) {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0)) :
    XCons1 cA cB k ℓ m n := by
  classical
  intro R Ag w h x y A B hFam hwh hR _hx _hy hxw hyw hT E G s hcard hr hmaxcol hAcol hsub hz
    hmaxE hwit hinj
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
      (fun p => expo k ℓ m n w p = E i),
      (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff = 0 := by
    intro i hi
    set box := range (A i) ×ˢ (range B ×ˢ range (w + 1)) with hbox
    rcases hwit i hi with hnone | ⟨q, hqbox, hcq, hqE, hposq⟩
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_filter] at hp
      by_cases hc : (R i p.1 p.2.1).coeff p.2.2 = 0
      · rw [hL, hc]; ring
      · exact absurd hp.2 (hnone p hp.1 hc)
    · have hqa : q.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hqbox).1
      have hqb : q.2.1 < B := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).1
      have hqr : q.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).2)
      have hidq := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hqr
      -- every monomial of the box has a no larger exponent, hence a no smaller slack
      have hslq : ∀ p ∈ box, (R i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p := by
        intro p hp hcp
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE i hi p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      -- the same level set, read through `expoH`
      have hmaxH : ∀ p ∈ box, (R i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) B w p ≤ expoH k ℓ m n (A i) B w q := by
        intro p hp hcp
        have hpa : p.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        have hpb : p.2.1 < B := Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).1
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        rw [expoH_le_iff_slack_le (x := x) (y := y) hk hl hxw hyw hpa hpb hpr hqa hqb hqr]
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE i hi p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      have hfeq : box.filter (fun p => expo k ℓ m n w p = E i)
          = box.filter (fun p => expoH k ℓ m n (A i) B w p = expoH k ℓ m n (A i) B w q) := by
        rw [hbox, filter_expoH_eq_filter_expo (x := x) (y := y) hm hn hk hl hxw hyw hqa hqb hqr]
        exact Finset.filter_congr fun p _ => by rw [hqE]
      rw [hfeq, hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB (R i) (A i) B w hmaxH]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => hR i a b) hxw hyw hmatch (hT i) hslq hqbox hcq rfl hposq hmaxH
  exact consequence_one_sub_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i p => (termH (R i) (A i) B w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff)
    (ex := fun _ => expo k ℓ m n w)
    hFam hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hcard hr hmaxcol hAcol
    hsub hz hvan hinj

end JSP773.DSec1
