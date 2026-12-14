import JSP773.DGen31
import JSP773.DTwoPoleCons2

/-!
# The exclusion step of §3, two-pole (Laurent) case

`DCut31.exclusion_of_tower` is the one place where §3.1's chain touches `f` and `g`: everything
above it (`no_relation_three`, the counting, the cuts) only reads `m`, `n`.  `DGen31` made that
chain abstract in `m`, `n` with the exclusion as the hypothesis `TowerExclAll`; this file
discharges that hypothesis in the Laurent case, from `hmatch` instead of `hlone`.

The vanishing is stated over a level set of `expo`, so §3's combinatorics is reused verbatim;
`DTwoPoleExpo.filter_expoH_eq_filter_expo` transports it to the `expoH` level set that
`phiH_coeff_top` and `least_slack_relation_two` speak about.

The regularity obligation `hsl` (every monomial has slack `≥ 0`) is **not** an extra hypothesis
here: the cut at the group gives `0 < slack` at the maximal level, and every other monomial has
a smaller exponent, hence a larger slack.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **The exclusion step, two-pole case.**  Same shape as `DCut31.exclusion_of_tower`, with
`f`, `g`, `hlone` replaced by `F₀`, `G₀`, `hmatch` and the pole orders `m`, `n`. -/
theorem exclusion_of_tower_two {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    {R : ℕ → ℕ → 𝕜[X]} {Ag Bg w h x y : ℕ} {A B : ℕ → ℕ}
    (hwh : 1 ≤ w + h) (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    (hT : ∀ i j, Cond3 (iterFamXY R Ag Bg w h A B i j) cA cB k ℓ (A i) (B j) w x y)
    {E₀ : ℕ} {G : Finset (ℕ × ℕ × ℕ)} {r₀ s₀ : ℕ}
    (hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) ≤ E₀)
    (hGset : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) = E₀ → (a, b, r) ∈ G)
    (hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n w p = E₀)
    (hA : ∀ p ∈ G, ∀ i', p.1 + i' * (w + h - 1) < A i')
    (hB : ∀ p ∈ G, ∀ j', p.2.1 + j' * (w + h - 1) < B j')
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ G)
    (hcut : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ((i * (w + h - 1) * m + j * (w + h - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n w x y p₀)
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜))
    (hle₀ : ∀ p ∈ G, p.2.2 ≤ r₀)
    (hcard₀ : (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀)
    (hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q)
    {p₁ : ℕ × ℕ × ℕ} (hp₁ : p₁ ∈ G) (hp₁r : p₁.2.2 = r₀) : False := by
  classical
  have hcw : w + h = (w + h - 1) + 1 := by omega
  have hFne : F₀ ≠ 0 := fun hh => hF0 (by simp [hh])
  have hGne : G₀ ≠ 0 := fun hh => hG0 (by simp [hh])
  set gi : ℕ → 𝕜 := fun t : ℕ => (t : 𝕜) with hgi
  have hinjg : ∀ j : ℕ, Set.InjOn gi (range j : Set ℕ) :=
    fun _ i _ j _ hij => Nat.cast_injective hij
  set α := alphaL cA gi F₀ G₀ m n k ℓ with hαdef
  set β := betaL cB gi F₀ G₀ m n k ℓ with hβdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hrG : ∀ p ∈ G, p.2.2 ≤ w := fun p hp => (hGmem p hp).1
  have hEG : ∀ p ∈ G, expo k ℓ m n w p = E₀ := fun p hp => (hGmem p hp).2.2
  have hcol : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0 := fun p hp =>
    hcol_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hrow : ∀ p ∈ G, ∀ a₁ b₁, p.2.1 < b₁ → p.1 ≤ a₁ → (R a₁ b₁).coeff p.2.2 = 0 := fun p hp =>
    hrow_of_maxE hm hn (hrG p hp) hmax (hEG p hp)
  have hzero := fun (i j : ℕ) =>
    hzero_of_tower (A := A) (B := B) (Ag := Ag) (Bg := Bg) hcw hm hn hmax hGset i j
  have hL : ∀ i j p,
      (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β p).leadingCoeff
      = F₀.leadingCoeff ^ p.1 * G₀.leadingCoeff ^ p.2.1 *
        ((iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 *
          (α.leadingCoeff ^ p.2.2 * β.leadingCoeff ^ (w - p.2.2))) := by
    intro i j p
    rw [leadingCoeff_termH, (monic_X_pow (R := 𝕜) m).leadingCoeff,
      (monic_X_pow (R := 𝕜) n).leadingCoeff, one_pow, one_pow, mul_one, mul_one]
  -- the vanishing, level by level
  have hvan : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ p ∈ (range (A i) ×ˢ (range (B j) ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E₀ + i * (w + h - 1) * m + j * (w + h - 1) * n),
        (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n) α β
          p).leadingCoeff = 0 := by
    intro i j hj hij
    set c := w + h - 1 with hcdef
    set Eij := E₀ + i * c * m + j * c * n with hEij
    set box := range (A i) ×ˢ (range (B j) ×ˢ range (w + 1)) with hbox
    have hmaxE : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
        expo k ℓ m n w p ≤ Eij :=
      hmaxE_of_tower (A := A) (B := B) (Ag := Ag) (Bg := Bg) hcw hmax i j
    by_cases hex : ∃ q ∈ box.filter (fun p => expo k ℓ m n w p = Eij),
        (iterFamXY R Ag Bg w h A B i j q.1 q.2.1).coeff q.2.2 ≠ 0
    · obtain ⟨q, hqf, hcq⟩ := hex
      have hqbox : q ∈ box := (Finset.mem_filter.1 hqf).1
      have hqE : expo k ℓ m n w q = Eij := (Finset.mem_filter.1 hqf).2
      have hqa : q.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hqbox).1
      have hqb : q.2.1 < B j := Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).1
      have hqr : q.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
        (Finset.mem_product.1 hqbox).2).2)
      -- the cut makes the slack positive at the maximal level
      have hidq := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hqr
      have hid₀ := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw (hrG p₀ hp₀)
      have hE₀' := hEG p₀ hp₀
      have hcij := hcut i j hj hij
      have hposq : 0 < slack k ℓ m n w x y q := by
        rw [hqE, hEij] at hidq
        push_cast at hidq hid₀ hcij ⊢
        omega
      -- hence at every monomial of the box, whose exponent is no larger
      have hslq : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          0 ≤ slack k ℓ m n w x y p := by
        intro p hp hcp
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      -- the same level set, read through `expoH`
      have hmaxH : ∀ p ∈ box, (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expoH k ℓ m n (A i) (B j) w p ≤ expoH k ℓ m n (A i) (B j) w q := by
        intro p hp hcp
        have hpa : p.1 < A i := Finset.mem_range.1 (Finset.mem_product.1 hp).1
        have hpb : p.2.1 < B j := Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).1
        have hpr : p.2.2 ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1
          (Finset.mem_product.1 hp).2).2)
        rw [expoH_le_iff_slack_le (x := x) (y := y) hk hl hxw hyw hpa hpb hpr hqa hqb hqr]
        have hidp := slack_identity (k := k) (ℓ := ℓ) (x := x) (y := y) hm hn hxw hyw hpr
        have hle := hmaxE p hp hcp
        rw [← hqE] at hle
        have hle' : ((expo k ℓ m n w p : ℕ) : ℤ) ≤ ((expo k ℓ m n w q : ℕ) : ℤ) := by
          exact_mod_cast hle
        omega
      have hfeq : box.filter (fun p => expo k ℓ m n w p = Eij)
          = box.filter (fun p => expoH k ℓ m n (A i) (B j) w p
              = expoH k ℓ m n (A i) (B j) w q) := by
        rw [hbox, filter_expoH_eq_filter_expo (x := x) (y := y) hm hn hk hl hxw hyw hqa hqb hqr]
        exact Finset.filter_congr fun p _ => by rw [hqE]
      rw [hfeq, hαdef, hβdef,
        ← phiH_coeff_top (xs := gi) (ys := gi) hm hn hF hG hF0 hG0 hcA hcB
          (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w hmaxH]
      exact least_slack_relation_two hm hn hk hl hF hG hF0 hG0 (hinjg k) (hinjg ℓ) hcA hcB
        (fun a b => iterFamY_natDegree_le (iterFam_natDegree_le hR Ag h A i) Bg h B j a b)
        hxw hyw hmatch (hT i j) hslq hqbox hcq rfl hposq hmaxH
    · push_neg at hex
      refine Finset.sum_eq_zero fun p hp => ?_
      have hc : (iterFamXY R Ag Bg w h A B i j p.1 p.2.1).coeff p.2.2 = 0 := hex p hp
      simp [termH, hc]
  refine absurd ?_ ((hGmem p₁ hp₁).2.1)
  exact consequence_two_of_tower_gen (cf := F₀.leadingCoeff) (cg := G₀.leadingCoeff)
    (cα := α.leadingCoeff) (cβ := β.leadingCoeff)
    (L := fun i j p => (termH (iterFamXY R Ag Bg w h A B i j) (A i) (B j) w F₀ (X ^ m) G₀ (X ^ n)
      α β p).leadingCoeff)
    (ex := fun _ _ => expo k ℓ m n w)
    (E := fun i j => E₀ + i * (w + h - 1) * m + j * (w + h - 1) * n)
    hwh (leadingCoeff_ne_zero.mpr hFne) (leadingCoeff_ne_zero.mpr hGne)
    (leadingCoeff_ne_zero.mpr hαne) (leadingCoeff_ne_zero.mpr hβne) hL hrG hcol hrow hA hB
    (fun i j _ _ => image_subset_level (A := A) (B := B) hrG hA hB hEG i j)
    (fun i j _ _ => hzero i j) hvan hρ hlin hle₀ hcard₀ hinj₀ p₁ hp₁ hp₁r

end JSP773.DSec1
