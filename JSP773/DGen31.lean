import JSP773.DCut31

/-!
# §3.1 with the pole orders abstract

`DCut31.no_relation_three` and `excluded_of_cut_count` use `f` and `g` only through
`m = f.natDegree`, `n = g.natDegree` and the final call to `exclusion_of_tower`.  This file
repeats them with `m`, `n` abstract and that last call replaced by a hypothesis `hexcl`, so the
same combinatorics serves the two-pole (Laurent) case, where the exclusion comes from
`DTwoPoleExcl.exclusion_of_tower_two` instead.  `DCut31.lean` is read-only.

`towerExcl_three` is the thin wrapper that gives `hexcl` back in the one-pole case, so the
generic statements really do subsume `DCut31`'s.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The exclusion step of §3.1, as a hypothesis: at `w = 3`, `x = y = h = 1` no family with
condition (3) can carry a maximal level with the linear relation (4) on it. -/
def TowerExcl3 (cA cB : 𝕜) (k ℓ Ag Bg m n A₀ B₀ s₀ : ℕ) : Prop :=
  ∀ (R : ℕ → ℕ → 𝕜[X]), (∀ a b, (R a b).natDegree ≤ 3) →
    (∀ i j, Cond3 (iterFamXY R Ag Bg 3 1 (widths A₀ 3 1) (widths B₀ 3 1) i j) cA cB k ℓ
      (widths A₀ 3 1 i) (widths B₀ 3 1 j) 3 1 1) →
    ∀ (E₀ : ℕ) (G : Finset (ℕ × ℕ × ℕ)) (r₀ : ℕ),
    (∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 → expo k ℓ m n 3 (a, b, r) ≤ E₀) →
    (∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 → expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G) →
    (∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) →
    (∀ p ∈ G, ∀ i', p.1 + i' * (3 + 1 - 1) < widths A₀ 3 1 i') →
    (∀ p ∈ G, ∀ j', p.2.1 + j' * (3 + 1 - 1) < widths B₀ 3 1 j') →
    ∀ p₀ ∈ G,
    (∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 p₀) →
    ∀ κ ρ : 𝕜, ρ - 1 ≠ 0 →
    (∀ p ∈ G, alphaV Ag p + ρ * betaV Bg p = κ + (ρ - 1) * (p.2.2 : 𝕜)) →
    (∀ p ∈ G, p.2.2 ≤ r₀) →
    (G.filter (fun p => p.2.2 = r₀)).card ≤ s₀ →
    (∀ p ∈ G.filter (fun p => p.2.2 = r₀), ∀ q ∈ G.filter (fun p => p.2.2 = r₀),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) →
    ∀ p₁ ∈ G, p₁.2.2 = r₀ → False

/-- The same, for every box and every slice bound: this is the form the chain needs, because the
widths are chosen inside the proofs. -/
def TowerExclAll (cA cB : 𝕜) (k ℓ Ag Bg m n : ℕ) : Prop :=
  ∀ A₀ B₀ s₀, TowerExcl3 cA cB k ℓ Ag Bg m n A₀ B₀ s₀

/-- **One-pole case: `exclusion_of_tower` is exactly `TowerExcl3`.** -/
theorem towerExcl_three {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    : TowerExclAll cA cB k ℓ Ag Bg f.natDegree g.natDegree := by
  intro A₀ B₀ s₀ R hR hT E₀ G r₀ hmax hG hGmem hA hB p₀ hp₀ hcut κ ρ hρ hlin hle₀ hcard₀ hinj₀ p₁ hp₁ hp₁r
  exact exclusion_of_tower hf hg hcA hcB (by norm_num) hR le_rfl le_rfl (by norm_num)
    (by norm_num) hlone hT hmax hG hGmem hA hB hp₀ hcut hρ hlin hle₀ hcard₀ hinj₀ hp₁ hp₁r

/-- **`no_relation_three` with the pole orders abstract.** -/
theorem no_relation_three_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ m n 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨R, hRdeg, ⟨a₁, ha₁, b₁, hb₁, hRne⟩, hT0, hsupp⟩ :=
    cond3_of_class_overflow cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hR : ∀ a b, (R a b).natDegree ≤ 3 := hRdeg
  -- the support of the family sits inside the box
  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  -- the group: the monomials of the support with the largest exponent
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  -- the top row of the group
  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega
  -- condition (3) on the whole double tower
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hR
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)
  -- the cut, carried from the relation's support to the maximal monomial
  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + s₀ →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 q₀ := by
    intro i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp p₁.1 p₁.2.1 p₁.2.2 (hGmem p₁ hp₁).2.1
    have hs := slack_anti k ℓ m n 3 1 1 (r := p₁.2.2) h1 h2
    have hp' : (p.1, p.2.1, p₁.2.2) = p := by rw [h3]
    rw [hp'] at hs
    have hlev : slack k ℓ m n 3 1 1 p₁
        = slack k ℓ m n 3 1 1 q₀ :=
      slack_eq_of_level hm hn (by norm_num) (by norm_num)
        (hGmem p₁ hp₁).1 (hGmem q₀ hq₀G).1
        (by rw [(hGmem p₁ hp₁).2.2, (hGmem q₀ hq₀G).2.2])
    have hjp : j ≤ p.2.2 := h3 ▸ hj
    have hijp : i + j + 1 ≤ p.2.2 + s₀ := h3 ▸ hij
    have hlt := hcut p hpS i j hjp hijp
    have heq : ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        = ((i * 3 * m + j * 3 * n : ℕ) : ℤ) := by norm_num
    rw [heq, ← hlev]
    exact lt_of_lt_of_le hlt hs
  -- the count of the top row, and the injectivity on it
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ s₀ := by
    refine le_trans (Finset.card_le_card ?_) (hslice E₀ p₁.2.2)
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨⟨h1, h2, h3⟩, _, h5⟩ := (hGiff q).1 hq.1
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 h1,
      Finset.mem_product.2 ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h3⟩⟩, hq.2, h5⟩
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hm hn
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2), ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
  -- `ρ = n / m ≠ 1`: the unequal-lengths hypothesis
  have hm0 : ((m : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (n : 𝕜) / (m : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (n : 𝕜) / (m : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact hexcl A₀ B₀ s₀ R hR hT E₀ G p₁.2.2 hmax hG hGmem (hAcol_widths hGA) hBcol q₀ hq₀G
    hcutq _ ((n : 𝕜) / (m : 𝕜)) hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hm hn
      (ρ := (n : 𝕜) / (m : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ p₁ hp₁ rfl

end JSP773.DSec1
