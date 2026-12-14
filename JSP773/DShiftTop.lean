import JSP773.DGen32
import JSP773.DShiftData

/- The tower proof follows DGen32b with the cut restricted to maximal exponent.
   The two applications of shift_support below retain the original column there. -/
noncomputable section
namespace JSP773.DSec1
open Polynomial Finset JSP773.Strict
variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **No nonzero family with condition (3) survives the `X` tower.**  `exclusion_of_cond3` with
`consequence_two` replaced by `consequence_one`: no `Y` steps, so the cut costs `i c m` only, but
it has to hold up to the size of the maximal level set rather than up to `s₀`. -/
theorem topX (w x y h : ℕ)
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
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      (∀ a' b' r', r' ≤ w → (R a' b').coeff r' ≠ 0 →
        expo k ℓ m n w (a',b',r') ≤ expo k ℓ m n w (a,b,r)) → ∀ i : ℕ,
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
    refine hcutR q₀.1 q₀.2.1 q₀.2.2 (hGmem q₀ hq₀G).1 (hGmem q₀ hq₀G).2.1 ?_ i ?_
    · intro a' b' r' h1 h2
      exact (hmax _ _ _ h1 h2).trans_eq hq₀E.symm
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
      push Not at hexi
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



theorem centeredTop (cA cB : 𝕜) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {k ℓ A B u v w x y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ w) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B w x y ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → a < A ∧ b < B ∧
        ((∀ a' b', (R a' b').coeff r ≠ 0 →
           expo k ℓ m n w (a',b',r) ≤ expo k ℓ m n w (a,b,r)) → (a,b,r) ∈ Sset)) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := w + 1) (by omega) Sset g
      (fun q hq => by have := hr q hq; omega) a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_gen_iff _ cA cB k ℓ A B w x y hA hB hx hy hw]
    intro i hi j hj
    rw [shift_centred, eval_shift_famOf Sset g hbox, ← hrel i hi j hj]
    exact Finset.sum_congr rfl fun q _ => by simp only [colC]
  · intro a b r hne
    obtain ⟨a',b',ha',hb',la,lb,ne⟩ := shift_support hne
    refine ⟨lt_of_le_of_lt la ha',lt_of_le_of_lt lb hb',?_⟩
    intro maxr
    have inv : (shift (fun i j => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B i j)
        (ctr k) (ctr ℓ) A B a' b').coeff r ≠ 0 := by
      rw [shift_centred, sub_self, sub_self, shift_zero_base _ ha' hb']
      exact ne
    obtain ⟨a'',b'',_,_,la',lb',ne'⟩ := shift_support inv
    have eq := expo_eq_imp hm hn (la.trans la') (lb.trans lb')
      ((expo_mono _ _ _ _ _ (la.trans la') (lb.trans lb')).antisymm (maxr _ _ ne'))
    have ea : a = a' := by omega
    have eb : b = b' := by omega
    rw [ea,eb]
    by_contra hmem
    exact ne (coeff_famOf_eq_zero Sset g hmem)

private def rot (z : ℕ × ℕ × ℕ) := (z.2.1,z.2.2,z.1)
private def back (z : ℕ × ℕ × ℕ) := (z.2.2,z.1,z.2.1)

private lemma aBound {A B m n q u : ℕ} (hm : 1 ≤ m)
    (lo : A*m ≤ (B+1)*n) (hi : B*n < (A+1)*m)
    {z : ℕ × ℕ × ℕ} (hz : z ∈ shCols A B m n 3 1 1 u B q) :
    z.2.1 < A+1 := by
  have l : (A:ℤ)*m ≤ ((B:ℤ)+1)*n := by exact_mod_cast lo
  have h : (B:ℤ)*n < ((A:ℤ)+1)*m := by exact_mod_cast hi
  have hp := shCols_pos hm hz
  have hr := shCols_r_le hz
  by_contra! hh
  have g : ((A:ℤ)+1)*m ≤ (z.2.1:ℤ)*m := by exact_mod_cast Nat.mul_le_mul_right m hh
  have b : 0 ≤ (z.2.2:ℤ)*n := by positivity
  have pm : (0:ℤ) < m := by exact_mod_cast hm
  have pn : (0:ℤ) ≤ n := by positivity
  unfold slackT at hp
  generalize z.1 = r at hr hp
  interval_cases r <;> norm_num at hp <;> linarith only [hp,h,l,g,b,pm,pn]

private lemma vParity {B r b : ℕ} (hr : r ≤ 3)
    (h : (b+B*(3-r))%2 = B%2) : (b+B*r)%2 = 0 := by
  interval_cases r <;> norm_num at * <;> omega

/-- A cubic overflow on the odd-J layers contradicts the X tower. The shifted
    family need only pay for the top level. -/
theorem shifted_cubic_X {A B m n q p u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hb : 0 < B) (lo : A*m ≤ (B+1)*n) (hi : B*n < (A+1)*m)
    (hq : 0 < q) (cop : Nat.Coprime p q) (eq : n*q = m*p)
    (cons : XCons1 (1:𝕜) 1 (A+1) (B+1) m n)
    (win : Erows A B u B 3 1 1 < (shCols A B m n 3 1 1 u B q).card) : False := by
  classical
  let C := shCols A B m n 3 1 1 u B q
  let S := C.image rot
  have box : ∀ z ∈ S, z.1 < A+1 ∧ z.2.1 < B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨aBound hm lo hi hx,shCols_b_lt hx⟩
  have hr : ∀ z ∈ S, z.2.2 ≤ 3 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact shCols_r_le hx
  have hu : ∀ z ∈ S, (z.1+(A+1-1)*z.2.2)%2 = u%2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact shCols_parX hx
  have hv : ∀ z ∈ S, (z.2.1+(B+1-1)*z.2.2)%2 = 0%2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact vParity (shCols_r_le hx) (shCols_parY hx)
  have count : Hn (A+1) u * Hn (B+1) 0 < S.card := by
    have s : ijSet 3 1 1 = {(0,0)} := by decide +kernel
    have t : Nraw 3 1 1 0 0 = 1 := by decide +kernel
    have e : Erows A B u B 3 1 1 = Hc A u * Hc B B := by simp [Erows,s,t]
    have he : Hn (B+1) 0 = Hc B B := by unfold Hn Hc; omega
    have hi' : Function.Injective rot := Function.LeftInverse.injective (g := back) (fun _ => rfl)
    rw [he,show S.card = C.card from card_image_of_injective _ hi']
    rw [e] at win
    exact win
  obtain ⟨R,hR,ne,hT,supp⟩ := centeredTop (1:𝕜) 1 hm hn (Nat.succ_pos A) hb
    (le_refl 1) (le_refl 1) rfl S box hr hu hv count
  refine topX 3 1 1 1 le_rfl le_rfl le_rfl (by decide) (by decide) (by decide)
    hm hn one_ne_zero one_ne_zero (Ag := A) rfl cons (Nat.succ_pos A) hb
    (.inl le_rfl) hR ne hT (fun a b r h => ⟨(supp a b r h).1,(supp a b r h).2.1⟩) ?_
  intro a b r hr0 ne0 maxr i lt
  let z := (r,a,b)
  let G := C.filter fun x => slackT A B m n 3 1 1 x = slackT A B m n 3 1 1 z
  have inv : ∀ y ∈ S, back y ∈ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hx
  have hz : z ∈ G := mem_filter.mpr ⟨inv (a,b,r)
    ((supp a b r ne0).2.2 (fun a' b' h => maxr a' b' r hr0 h)),rfl⟩
  have mg := shifted_margin hm hq cop eq (G := G) (filter_subset _ _)
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hz
  have le : i < G.card := by
    refine lt_of_lt_of_le lt (card_le_card_of_injOn back ?_ ?_)
    · intro y hy
      obtain ⟨box',hyne,hye⟩ := mem_filter.mp hy
      have yr := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp box').2).2)
      refine mem_filter.mpr ⟨inv y ((supp _ _ _ hyne).2.2 ?_),?_⟩
      · intro a' b' h
        exact (maxr a' b' y.2.2 yr h).trans_eq hye.symm
      · have es := (expo_eq_iff_slack_eq hm hn (x := 1) (y := 1)
          (by decide : 1 ≤ 3) (by decide) (p := y) (q := (a,b,r)) yr hr0).mp hye
        rw [slack_eq_slackT,slack_eq_slackT] at es
        exact es
    · exact (show Function.Injective back from
        Function.LeftInverse.injective (g := rot) (fun _ => rfl)).injOn
  rw [slack_eq_slackT]
  change 3*((G.card:ℤ)-1)*m < slackT A B m n 3 1 1 (r,a,b) at mg
  push_cast
  have em : (i:ℤ) ≤ (G.card:ℤ)-1 := by omega
  have tt := mul_le_mul_of_nonneg_right em (show (0:ℤ) ≤ m by positivity)
  linarith only [tt,mg]

end JSP773.DSec1
