import JSP773.DGen32

/-!
# §3.2's chain in the two degrees alone

`DX32`'s twelve `f`, `g`-carrying theorems, repeated with the degrees replaced by `m`, `n` and the
one-pole hypothesis `hlone` replaced by `XCons1`.  Everything else in `DX32` — the classes
`S4D`, `S4E`, `S5A`, `S5B`, the layer indices, the counting lemmas `colsOf_*`, `layerQ_*`,
`bnd521_add` — reads only the degrees and is imported, not copied.

Instantiating `XCons1` with `xCons1_of_lone` gives `DX32`'s own statements back; instantiating it
with `xCons1_two` gives the two-pole (Laurent) ones, which `DX32Two.lean` records.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **No nonzero family with condition (3) survives the `X` tower.**  `exclusion_of_cond3` with
`consequence_two` replaced by `consequence_one`: no `Y` steps, so the cut costs `i c m` only, but
it has to hold up to the size of the maximal level set rather than up to `s₀`. -/
theorem exclusion_of_cond3_X_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i : ℕ,
      i < ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
            expo k ℓ m n w q
              = expo k ℓ m n w (a, b, r))).card →
      ((i * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne'⟩ := hRne
  have hmemq : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne'
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree), hmemq _ _ _ (hR a₁ b₁) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := w) R hex
  have hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n w p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < w + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n w p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx', hy'⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
      exact ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx', hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx',
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ w ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n w p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ m n w (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < w + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  -- the cut, transported to `q₀`
  have hGcard : G.card = ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
        expo k ℓ m n w q
          = expo k ℓ m n w q₀)).card := by
    rw [hGdef]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [hq₀E]
  have hcutq : ∀ i < G.card,
      ((i * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y q₀ := by
    intro i hi
    refine hcutR q₀.1 q₀.2.1 q₀.2.2 (hGmem q₀ hq₀G).1 (hGmem q₀ hq₀G).2.1 i ?_
    calc i < G.card := hi
      _ = _ := hGcard
  -- the tower
  have hlastX : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y := by
    intro e d he hd
    have h1 : x + h ≤ e * (x + h) := Nat.le_mul_of_pos_left _ he
    have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
    omega
  have hT : ∀ i, Cond3 (iterFam R Ag w h (widths A₀ w h) i) cA cB k ℓ (widths A₀ w h i) B₀ w x y :=
    iterFam_cond3 (B := B₀) hcB hAg hR (widths_step A₀ w h) hlastX
      (by rw [widths_zero]; exact hT0)
  have hAcol : ∀ p ∈ G, ∀ i' : ℕ, p.1 + i' * (w + h - 1) < widths A₀ w h i' := by
    intro p hp i'
    have h1 := hGA p hp
    simp only [widths]
    have h2 : i' * (w + h - 1) ≤ i' * (w + h) := Nat.mul_le_mul (le_refl i') (by omega)
    omega
  have hmaxcol := hmaxcol_iterFam_gen (R := R) (Ag := Ag) (w := w) (h := h)
    (A := widths A₀ w h) (G := G)
    (by omega) (fun p hp => (hGmem p hp).1)
    (fun p hp => hcol_of_maxE hm hn (hGmem p hp).1 hmax (hGmem p hp).2.2)
  -- `hz`, `hmaxE` from the double tower at `j = 0`
  have hzT := hzero_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (G := G) (w := w) (h := h) (k := k) (ℓ := ℓ)
    (m := m) (n := n) (by omega) hm hn hmax hG
  have hmaxET := hmaxE_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (E₀ := E₀) (h := h) (w := w) (by omega)
    (m := m) (n := n) (k := k) (ℓ := ℓ) hmax
  have hsub : ∀ i < G.card, G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p
          = E₀ + i * (w + h - 1) * m) := by
    intro i _ z hz
    obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
          Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
    · have hsh := expo_shift' k ℓ m n w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
      have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
          = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
      rw [hp2, hsh, (hGmem p hpG).2.2]
      simp
  have hz : ∀ i < G.card, ∀ p ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = E₀ + i * (w + h - 1) * m),
      p ∉ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) →
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 = 0 := by
    intro i _ p hp hnot
    rw [← image_shift_right_zero G i (w + h - 1)] at hnot
    refine hzT i 0 p ?_ hnot
    simpa using hp
  have hmaxE : ∀ i < G.card, ∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ m n w p ≤ E₀ + i * (w + h - 1) * m := by
    intro i _ p hp hne
    have := hmaxET i 0 p (by simpa using hp) hne
    simpa using this
  have hwit : ∀ i < G.card,
      (∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expo k ℓ m n w p ≠ E₀ + i * (w + h - 1) * m) ∨
      (∃ p₀ ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ m n w p₀ = E₀ + i * (w + h - 1) * m ∧
          0 < slack k ℓ m n w x y p₀) := by
    intro i hi
    by_cases hexi : ∃ p ∈ G, (iterFam R Ag w h (widths A₀ w h) i (p.1 + i * (w + h - 1))
        p.2.1).coeff p.2.2 ≠ 0
    · obtain ⟨p, hpG, hpne⟩ := hexi
      refine Or.inr ⟨(p.1 + i * (w + h - 1), p.2), ?_, hpne, ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
            Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
      · have hsh := expo_shift' k ℓ m n w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh, (hGmem p hpG).2.2]
        simp
      · have hsh := slack_shift' k ℓ m n w x y p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hlev : slack k ℓ m n w x y p
            = slack k ℓ m n w x y q₀ :=
          slack_eq_of_level hm hn hxw hyw (hGmem p hpG).1 (hGmem q₀ hq₀G).1
            (by rw [(hGmem p hpG).2.2, (hGmem q₀ hq₀G).2.2])
        have hc := hcutq i hi
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh]
        have hpq : slack k ℓ m n w x y (p.1, p.2.1, p.2.2)
            = slack k ℓ m n w x y q₀ := hlev
        rw [hpq]
        push_cast at hc ⊢
        omega
    · refine Or.inl ?_
      intro q hqbox hqne hqE
      push_neg at hexi
      have hmemf : q ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ m n w p
            = E₀ + i * (w + h - 1) * m) :=
        Finset.mem_filter.2 ⟨hqbox, hqE⟩
      by_cases hin : q ∈ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2))
      · obtain ⟨p, hpG, hpq⟩ := Finset.mem_image.mp hin
        rw [← hpq] at hqne
        exact hqne (hexi p hpG)
      · exact hqne (hz i hi q hmemf hin)
  have hinjG : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
    rcases hAk with hAk | ⟨hAk, hmn⟩
    · exact hinj_of_expo (𝕜 := 𝕜) hAg hm hn (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
    · exact hinj_of_expo_two (𝕜 := 𝕜) hAg hm hn hmn
        (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
  refine absurd ?_ (hGmem q₀ hq₀G).2.1
  exact hcons _ _ _ _ _ _ _ _
    (fun i => iterFam_succ R Ag w h (widths A₀ w h) i) (by omega)
    (iterFam_natDegree_le hR Ag h (widths A₀ w h)) hx hy hxw hyw hT
    (fun i => E₀ + i * (w + h - 1) * m) G G.card le_rfl
    (fun p hp => (hGmem p hp).1) hmaxcol hAcol hsub hz hmaxE hwit
    hinjG q₀ hq₀G


/-- **`exclusion_of_cond3_X_abs` with the cut charged through a layer index.**  `idx r b` is the
index of the layer `(r, b)`; it must be injective on the box, and every monomial of `R` on the
layer `(r, b)` must have slack above `idx r b * (w + h - 1) * deg f`.  This is §3.2's
"for a given slack each layer supplies at most one term, and among the terms of any least-slack
group the largest layer index is at least its size minus one". -/
theorem exclusion_of_cond3_X_idx_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False := by
  classical
  refine exclusion_of_cond3_X_abs w x y h hx hy hh hwh hxw hyw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
    hR hRne hT0 hRbox ?_
  intro a b r hr hne i hi
  obtain ⟨q, hqL, hqi⟩ :=
    exists_big_index (idx := idx)
      (hnem := by
        refine ⟨(a, b, r), ?_⟩
        obtain ⟨ha, hb⟩ := hRbox a b r hne
        refine Finset.mem_filter.2 ⟨?_, hne, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
          Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
            Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩)
      (hinj := by
        intro p hp q hq hpq
        obtain ⟨hpbox, hp4, hp5⟩ := Finset.mem_filter.1 hp
        obtain ⟨hqbox, hq4, hq5⟩ := Finset.mem_filter.1 hq
        obtain ⟨hp1, hp23⟩ := Finset.mem_product.1 hpbox
        obtain ⟨hp2, hp3⟩ := Finset.mem_product.1 hp23
        obtain ⟨hq1, hq23⟩ := Finset.mem_product.1 hqbox
        obtain ⟨hq2, hq3⟩ := Finset.mem_product.1 hq23
        rw [Finset.mem_range] at hp1 hp2 hp3 hq1 hq2 hq3
        obtain ⟨hrr, hbb⟩ :=
          hidxinj p.2.2 (by omega) p.2.1 hp2 q.2.2 (by omega) q.2.1 hq2 hpq
        have hwt := weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := w) hm hn
          (p := p) (q := q) (by omega) (by omega) hrr (hp5.trans hq5.symm)
        rw [hbb] at hwt
        have hm : (m : ℤ) ≠ 0 := by
          have : (0 : ℤ) < m := by exact_mod_cast hm
          omega
        have hfst : p.1 = q.1 := by
          have hmul : (p.1 : ℤ) * m = (q.1 : ℤ) * m := by linarith
          exact_mod_cast mul_right_cancel₀ hm hmul
        exact Prod.ext hfst (Prod.ext hbb hrr))
      hi
  obtain ⟨hqbox, hq4, hq5⟩ := Finset.mem_filter.1 hqL
  obtain ⟨hq1, hq23⟩ := Finset.mem_product.1 hqbox
  obtain ⟨hq2, hq3⟩ := Finset.mem_product.1 hq23
  rw [Finset.mem_range] at hq1 hq2 hq3
  have hcq := hcutidx q.1 q.2.1 q.2.2 (by omega) hq4
  have hqeq : (q.1, q.2.1, q.2.2) = q := rfl
  rw [hqeq] at hcq
  have hsl : slack k ℓ m n w x y q
      = slack k ℓ m n w x y (a, b, r) :=
    (expo_eq_iff_slack_eq hm hn hxw hyw (by omega) (by simpa using hr)).1 hq5
  calc ((i * (w + h - 1) * m : ℕ) : ℤ)
      ≤ ((idx q.2.2 q.2.1 * (w + h - 1) * m : ℕ) : ℤ) := by
        have := Nat.mul_le_mul_right (m)
          (Nat.mul_le_mul_right (w + h - 1) hqi)
        exact_mod_cast this
    _ < slack k ℓ m n w x y q := hcq
    _ = _ := hsl


/-- **§3.2 at `w = x + y + 1` (so `h = 1`, `c = w`), `X` direction only.** -/
theorem no_relation_X_gen_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ u v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen_top cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx_abs w x y 1 hx hy le_rfl (by omega) (by omega) (by omega)
    hm hn hcA hcB hAg hcons hA₀ hB₀ hAk hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  simp only [Nat.add_sub_cancel]
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ m n w x y (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs


/-- **§3.2 at `(w, x, y) = (5, 2, 1)` (so `h = 2`, `c = 6`), `X` direction only.** -/
theorem no_relation_X_521_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ u v : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ 5, ∀ b < B₀, ∀ r' ≤ 5, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * 6 * m : ℕ) : ℤ)
        < slack k ℓ m n 5 2 1 (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521_top cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx_abs 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hm hn hcA hcB hAg hcons (by omega) (by omega) hAk
    hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  norm_num
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ m n 5 2 1 (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs


/-- **§3.2's exclusion from the two parity classes together.**  The columns of the two first
parities together number `∑ layerCnt`, and the two classes' equation bounds together number
`k * H_ℓ(v)`; so if the first beats the second, one of the two classes overflows. -/
theorem no_relation_X_cols_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k)
    (hcons : XCons1 cA cB k ℓ m n)
    {A₀ B₀ v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    (S : Finset (ℕ × ℕ)) (idx : ℕ → ℕ → ℕ)
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hSr : ∀ q ∈ S, q.1 ≤ w) (hSb : ∀ q ∈ S, q.2 < B₀)
    (hSv : ∀ q ∈ S, (q.2 + (ℓ - 1) * q.1) % 2 = v % 2)
    (hA : ∀ u, ∀ p ∈ colsOf k ℓ m n w x y w idx S u, p.1 < A₀)
    (hcut : ∀ u, ∀ p ∈ colsOf k ℓ m n w x y w idx S u, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (p.1, b, p.2.2))
    (hcount : k * Hn ℓ v
      < ∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y w idx q)) :
    False := by
  classical
  have hsum := colsOf_card_add k ℓ m n w x y w idx S
  have hH := Hn_add k
  have hpig : Hn k 0 * Hn ℓ v < (colsOf k ℓ m n w x y w idx S 0).card ∨
      Hn k 1 * Hn ℓ v < (colsOf k ℓ m n w x y w idx S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hle : (colsOf k ℓ m n w x y w idx S 0).card
        + (colsOf k ℓ m n w x y w idx S 1).card
        ≤ Hn k 0 * Hn ℓ v + Hn k 1 * Hn ℓ v := by omega
    rw [← add_mul, hH] at hle
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_gen_abs w x y hx hy hw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
      (colsOf k ℓ m n w x y w idx S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 0)
  · exact no_relation_X_gen_abs w x y hx hy hw hm hn hcA hcB hAg hcons hA₀ hB₀ hAk
      (colsOf k ℓ m n w x y w idx S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 1)


/-- **§3.2 for `ℓ = 4`, the branch where `g` is much longer than `f`** (`n > 37 m`): the six
layers of `S4D` carry more columns than the two classes' equations can kill. -/
theorem excluded_32_four_D_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m)
    (h37 : 37 * (m : ℤ) < n) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  have hQ := layerQ_S4D_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_abs 4 2 1 (by norm_num) (by norm_num) (by norm_num) hm hn hcA hcB hAg
    hcons (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4D idx4D idx4D_inj
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · -- every column of a chosen layer has order below `k`
    intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < k
    omega
  · -- the cut, in its down-set form
    intro u p hp b hb
    have hlay := colsOf_layer hp
    have h12 : 12 * (m : ℤ) ≤ n := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4D h12 hlay) b hb
    have heq : idx4D p.2.2 b * 4 * m = 4 * idx4D p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · -- the columns outnumber the equations
    have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := m) hm k 4 n 4 2 1 4 idx4D S4D
    have hgt : ((k * 2 * m : ℕ) : ℤ)
        < ∑ q ∈ S4D, layerQ k 4 m n 4 2 1 4 idx4D q := by
      rw [sum_S4D]
      simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * m
        < ((∑ q ∈ S4D, layerCnt m
            (layerQ k 4 m n 4 2 1 4 idx4D q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4D, layerCnt m
        (layerQ k 4 m n 4 2 1 4 idx4D q) := by exact_mod_cast hlt
    omega


/-- **§3.2 for `ℓ = 4`, the branch where `g` is not much longer than `f`** (`n ≤ 37 m`, so
`k ≥ 128` bites): the five layers of `S4E`. -/
theorem excluded_32_four_E_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m)
    (h37 : (n : ℤ) ≤ 37 * m) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk128 : (128 : ℤ) * m ≤ (k : ℤ) * m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hQ := layerQ_S4E_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_abs 4 2 1 (by norm_num) (by norm_num) (by norm_num) hm hn hcA hcB hAg
    hcons (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4E idx4E idx4E_inj
    (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have h8 : 8 * (m : ℤ) ≤ n := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4E h8 hlay) b hb
    have heq : idx4E p.2.2 b * 4 * m = 4 * idx4E p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := m) hm k 4 n 4 2 1 4 idx4E S4E
    have hgt : ((k * 2 * m : ℕ) : ℤ)
        < ∑ q ∈ S4E, layerQ k 4 m n 4 2 1 4 idx4E q := by
      rw [sum_S4E]
      simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * m
        < ((∑ q ∈ S4E, layerCnt m
            (layerQ k 4 m n 4 2 1 4 idx4E q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4E, layerCnt m
        (layerQ k 4 m n 4 2 1 4 idx4E q) := by exact_mod_cast hlt
    omega


/-- **§3.2's large-`k` table for `ℓ = 4`:** no relation for any `k ≥ 128` in the cone (1). -/
theorem excluded_32_four_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hcons : XCons1 cA cB k 4 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False := by
  by_cases h : 37 * (m : ℤ) < n
  · exact excluded_32_four_D_abs hm hn hcA hcB hAg (by omega) hcons hρL hρH h
  · exact excluded_32_four_E_abs hm hn hcA hcB hAg hk hcons hρL hρH (by linarith)


/-- **§3.2's exclusion for `ℓ = 3` from the two parity classes together.** -/
theorem no_relation_X_cols_521_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hmn : m < n)
    (S : Finset (ℕ × ℕ))
    (hSr : ∀ q ∈ S, q.1 ≤ 5) (hSb : ∀ q ∈ S, q.2 < 5) (hSv : ∀ q ∈ S, q.2 % 2 = 0)
    (hA : ∀ u, ∀ p ∈ colsOf k 3 m n 5 2 1 6 idx5 S u, p.1 < 2 * k)
    (hcut : ∀ u, ∀ p ∈ colsOf k 3 m n 5 2 1 6 idx5 S u, ∀ b ≤ p.2.1,
      ((idx5 p.2.2 b * 6 * m : ℕ) : ℤ)
        < slack k 3 m n 5 2 1 (p.1, b, p.2.2))
    (hcount : 9 * k
      < ∑ q ∈ S, layerCnt m (layerQ k 3 m n 5 2 1 6 idx5 q)) :
    False := by
  classical
  have hsum := colsOf_card_add k 3 m n 5 2 1 6 idx5 S
  have hbs := bnd521_add (k := k) hk
  have hpig : bnd521 k 0 < (colsOf k 3 m n 5 2 1 6 idx5 S 0).card ∨
      bnd521 k 1 < (colsOf k 3 m n 5 2 1 6 idx5 S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_521_abs hm hn hcA hcB hAg hcons (A₀ := 2 * k) (B₀ := 5) (u := 0) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 m n 5 2 1 6 idx5 S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 0)
  · exact no_relation_X_521_abs hm hn hcA hcB hAg hcons (A₀ := 2 * k) (B₀ := 5) (u := 1) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 m n 5 2 1 6 idx5 S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 1)


/-- **§3.2 for `ℓ = 3`, the branch where `g` is much longer than `f`** (`4 n > 299 m`). -/
theorem excluded_32_three_A_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m)
    (h299 : 299 * (m : ℤ) < 4 * n) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have h30 : 30 * (m : ℤ) ≤ n := by linarith
  have hmn : m < n := by
    have : (m : ℤ) < n := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5A_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_521_abs hm hn hcA hcB hAg hk hcons hmn S5A (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < 2 * k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have hcd := colsOf_cut_down hm hp (fill_S5A h30 hlay) b hb
    have heq : idx5 p.2.2 b * 6 * m = 6 * idx5 p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := m) hm k 3 n 5 2 1 6 idx5 S5A
    have hgt : ((9 * k * m : ℕ) : ℤ)
        < ∑ q ∈ S5A, layerQ k 3 m n 5 2 1 6 idx5 q := by
      rw [sum_S5A]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * m
        < ((∑ q ∈ S5A, layerCnt m
            (layerQ k 3 m n 5 2 1 6 idx5 q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt


/-- **§3.2 for `ℓ = 3`, the branch where `g` is not much longer than `f`** (`4 n ≤ 299 m`, so
`k ≥ 197` bites): the eleven layers of `S5B`. -/
theorem excluded_32_three_B_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m)
    (h299 : 4 * (n : ℤ) ≤ 299 * m) :
    False := by
  classical
  have hm : 0 < m := hm
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk197 : (197 : ℤ) * m ≤ (k : ℤ) * m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have h30 : 30 * (m : ℤ) ≤ n := by linarith
  have hmn : m < n := by
    have : (m : ℤ) < n := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5B_le (k := k) (n := n) hm hρL hρH
  refine no_relation_X_cols_521_abs hm hn hcA hcB hAg (by omega) hcons hmn S5B (by decide) (by decide)
    (by decide) ?_ ?_ ?_
  · intro u p hp
    obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
    have h1 := lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
    have h2 := layerCnt_le hm (hQ q hq)
    have h3 := parA_le_one k u q.1
    show 2 * t + parA k u q.1 < 2 * k
    omega
  · intro u p hp b hb
    have hlay := colsOf_layer hp
    have hcd := colsOf_cut_down hm hp (fill_S5B h30 hlay) b hb
    have heq : idx5 p.2.2 b * 6 * m = 6 * idx5 p.2.2 b * m := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := m) hm k 3 n 5 2 1 6 idx5 S5B
    have hgt : ((9 * k * m : ℕ) : ℤ)
        < ∑ q ∈ S5B, layerQ k 3 m n 5 2 1 6 idx5 q := by
      rw [sum_S5B]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52, idx5_54]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * m
        < ((∑ q ∈ S5B, layerCnt m
            (layerQ k 3 m n 5 2 1 6 idx5 q) : ℕ) : ℤ) * m := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt


/-- **§3.2's large-`k` table for `ℓ = 3`:** no relation for any `k ≥ 197` in the cone (1). -/
theorem excluded_32_three_abs [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hcons : XCons1 cA cB k 3 m n)
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False := by
  by_cases h : 299 * (m : ℤ) < 4 * n
  · exact excluded_32_three_A_abs hm hn hcA hcB hAg (by omega) hcons hρL hρH h
  · exact excluded_32_three_B_abs hm hn hcA hcB hAg hk hcons hρL hρH (by linarith)


end JSP773.DSec1
