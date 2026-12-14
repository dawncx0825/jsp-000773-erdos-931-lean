import JSP773.DCut31

/-!
# Appendix D §3.2: the other three parameter sets `(w, x, y)`

Peilin, §3.2 (*Large first length*): *"Choose `(w, x, y)` from `(3,1,1), (4,2,1), (5,3,1),
(5,2,1)`. The slack at `a = b = 0` is less than `k` for the first three choices and less than `2k`
for the last."*

`JSP773.DCut31` builds the whole chain — overflow of a parity class, the double tower, the
exclusion — at `(w, x, y) = (3, 1, 1)`.  Three of the four parameter sets share one feature that
makes the chain go through verbatim:

```
w = x + y + 1 ,
```

for then the **only** Taylor datum that condition (3) constrains is `e = d = 1` at order `(0,0)`,
with a simple root (`forcing_gen`, `cond3_gen_iff`).  This file proves the chain once under that
hypothesis and instantiates it at `(4,2,1)` and `(5,3,1)`; `(3,1,1)` comes out as a special case
too, and is kept here as a consistency check against `DCut31`.

Nothing in `DCut31` is edited: where a lemma there is hard-coded to `w = 3` (`hAcol_widths`,
`hlast_three`, `hlastY_three`, `cond3_three_iff`, `cond3_of_class_overflow`, `no_relation_three`),
the general form is proved here under a new name.

* `forcing_gen`, `exp_gen` — the forcing of `(e, d, a', b') = (1, 1, 0, 0)` and its exponent `1`.
* `cond3_gen_iff` — condition (3) collapses to one evaluation per grid pair.
* `cond3_of_class_overflow_gen` — a parity class with more monomials than equations gives a
  nonzero family of degree `< w` satisfying condition (3).
* `hlast_gen`, `hlastY_gen`, `hAcol_widths_gen` — the tower hypotheses at `h = 1`.
* `no_relation_gen` — §3.2's exclusion, with only arithmetic in `(k, ℓ, p, q)` left to the caller.
* `no_relation_421`, `no_relation_531`, `no_relation_311` — the instances.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### `w = x + y + 1`: only one Taylor datum survives -/

/-- **The forcing, in general.**  With `e, d ≥ 1` and `w = x + y + 1`, the exponent
`w - (e(x + a') + d(y + b'))` is positive only at `e = d = 1`, `a' = b' = 0`. -/
lemma forcing_gen {w x y e d a b : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (he : 1 ≤ e) (hd : 1 ≤ d) (h : e * (x + a) + d * (y + b) < w) :
    e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 0 := by
  have h1 : x + a ≤ e * (x + a) := Nat.le_mul_of_pos_left _ he
  have h2 : y + b ≤ d * (y + b) := Nat.le_mul_of_pos_left _ hd
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha; subst hb
  simp only [Nat.add_zero] at h h1 h2
  refine ⟨?_, ?_, rfl, rfl⟩
  · by_contra hne
    have he2 : 2 ≤ e := by omega
    have : 2 * x ≤ e * x := Nat.mul_le_mul he2 (le_refl x)
    omega
  · by_contra hne
    have hd2 : 2 ≤ d := by omega
    have : 2 * y ≤ d * y := Nat.mul_le_mul hd2 (le_refl y)
    omega

/-- The surviving exponent is `1`. -/
lemma exp_gen {w x y : ℕ} (hw : x + y + 1 = w) : w - (1 * (x + 0) + 1 * (y + 0)) = 1 := by
  omega

/-- **Condition (3) collapses at `w = x + y + 1`** to one evaluation per grid pair: the
coefficient family vanishes at each pole `μ_{ij}` with weights `e = d = 1`. -/
lemma cond3_gen_iff (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B w x y : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w) :
    Cond3 R cA cB k ℓ A B w x y ↔
      ∀ i < k, ∀ j < ℓ,
        (shift R (i : 𝕜) (j : 𝕜) A B 0 0).eval (muP cA cB k ℓ 1 1 i j) = 0 := by
  constructor
  · intro h i hi j hj
    have hdvd := h i hi j hj 1 1 le_rfl le_rfl 0 hA 0 hB
    rw [exp_gen hw, pow_one] at hdvd
    exact dvd_iff_isRoot.1 hdvd
  · intro h i hi j hj e d he hd a' ha' b' hb'
    rcases Nat.lt_or_ge (e * (x + a') + d * (y + b')) w with hlt | hge
    · obtain ⟨he1, hd1, ha0, hb0⟩ := forcing_gen hx hy hw he hd hlt
      subst he1; subst hd1; subst ha0; subst hb0
      rw [exp_gen hw, pow_one]
      exact dvd_iff_isRoot.2 (h i hi j hj)
    · rw [Nat.sub_eq_zero_of_le hge, pow_zero]
      exact one_dvd _

/-- **The wiring of §3.2 at `w = x + y + 1`.**  A parity class carrying more monomials than the
class has equations yields a nonzero coefficient family of degree `< w` satisfying condition (3).
This is `cond3_of_class_overflow` with `(3, 1, 1)` replaced by any `(w, x, y)` with
`w = x + y + 1`. -/
theorem cond3_of_class_overflow_gen (cA cB : 𝕜) {k ℓ A B u v w x y : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ w - 1) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B w x y ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_colC (cA := cA) (cB := cB) k ℓ u v hu hv hcard
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := w) (by omega) Sset g hr a' b'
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
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

/-! ### The tower hypotheses at `h = 1` -/

/-- At `h = 1` and `w = x + y + 1` the last-level bound of `dxFam_cond3` is automatic. -/
lemma hlast_gen {w x y : ℕ} (hw : x + y + 1 = w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + 1) + d * y := by
  intro e d he hd
  have h1 : x + 1 ≤ e * (x + 1) := Nat.le_mul_of_pos_left _ he
  have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
  omega

/-- At `h = 1` and `w = x + y + 1` the last-level bound of `dyFam_cond3` is automatic. -/
lemma hlastY_gen {w x y : ℕ} (hw : x + y + 1 = w) :
    ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + 1) := by
  intro e d he hd
  have h1 : x ≤ e * x := Nat.le_mul_of_pos_left _ he
  have h2 : y + 1 ≤ d * (y + 1) := Nat.le_mul_of_pos_left _ hd
  omega

/-- `hAcol_widths` for a general `w`, at `h = 1`. -/
theorem hAcol_widths_gen {A₀ w : ℕ} {G : Finset (ℕ × ℕ × ℕ)} (hG : ∀ p ∈ G, p.1 < A₀) :
    ∀ p ∈ G, ∀ j, p.1 + j * (w + 1 - 1) < widths A₀ w 1 j := by
  intro p hp j
  have h1 := hG p hp
  simp only [widths]
  have h2 : j * (w + 1) = j * w + j := by ring
  have h3 : j * (w + 1 - 1) = j * w := by rw [Nat.add_sub_cancel]
  omega

/-! ### The exclusion, with the tower height `h` free

`exclusion_of_tower` is general in `(w, x, y, h)`; what `no_relation_gen` adds is the bookkeeping
that turns one family with condition (3) into the tower's hypotheses.  That bookkeeping is general
in `h` too, so it is proved once here, taking the family as input.  The two last-level bounds of
`dxFam_cond3`/`dyFam_cond3` hold exactly when `w ≤ x + y + h`, which is why `(5, 2, 1)`, with
`w = x + y + 2`, runs its tower at `h = 2`.
-/

/-- **From one family with condition (3) to a contradiction.**  The hypotheses are: the family is
nonzero inside the box `A₀ × B₀`, has degree `≤ w`, satisfies condition (3) at `(w, x, y)` and has
its support in the box; `w ≤ x + y + h`; and the arithmetic of §3.2 — the two weight conditions,
the count `s₀` of one row of a level set, and the cut on the family's own support. -/
theorem exclusion_of_cond3 [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree w p = E)).card ≤ s₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i j : ℕ, j ≤ r → i + j + 1 ≤ r + s₀ →
      ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  have hmemq : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < w + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree), hmemq _ _ _ (hR a₁ b₁) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := f.natDegree) (n := g.natDegree) (w := w) R hex
  have hmax : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < w + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ f.natDegree g.natDegree w p = E₀) := by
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
      expo k ℓ f.natDegree g.natDegree w p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ w → (R a b).coeff r ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hRbox a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < w + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx', hy'⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy'
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx', Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  have hAcol : ∀ p ∈ G, ∀ i' : ℕ, p.1 + i' * (w + h - 1) < widths A₀ w h i' := by
    intro p hp i'
    have h1 := hGA p hp
    simp only [widths]
    have h2 : i' * (w + h - 1) ≤ i' * (w + h) :=
      Nat.mul_le_mul (le_refl i') (by omega)
    omega
  have hBcol : ∀ p ∈ G, ∀ j' : ℕ, p.2.1 + j' * (w + h - 1) < widths B₀ w h j' := by
    intro p hp j'
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j' * (w + h - 1) ≤ j' * (w + h) :=
      Nat.mul_le_mul (le_refl j') (by omega)
    omega
  have hlastX : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * (x + h) + d * y := by
    intro e d he hd
    have h1 : x + h ≤ e * (x + h) := Nat.le_mul_of_pos_left _ he
    have h2 : y ≤ d * y := Nat.le_mul_of_pos_left _ hd
    omega
  have hlastY : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → w ≤ e * x + d * (y + h) := by
    intro e d he hd
    have h1 : x ≤ e * x := Nat.le_mul_of_pos_left _ he
    have h2 : y + h ≤ d * (y + h) := Nat.le_mul_of_pos_left _ hd
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hR
    (fun i => widths_step A₀ w h i) (fun j => widths_step B₀ w h j)
    hlastX hlastY (by rw [widths_zero, widths_zero]; exact hT0)
  have hr1 : p₁.2.2 ≤ w := (hGmem p₁ hp₁).1
  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + s₀ →
      ((i * (w + h - 1) * f.natDegree + j * (w + h - 1) * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y q₀ := by
    intro i j hj hij
    have hlev : slack k ℓ f.natDegree g.natDegree w x y p₁
        = slack k ℓ f.natDegree g.natDegree w x y q₀ :=
      slack_eq_of_level hf hg hxw hyw (hGmem p₁ hp₁).1 (hGmem q₀ hq₀G).1
        (by rw [(hGmem p₁ hp₁).2.2, (hGmem q₀ hq₀G).2.2])
    rw [← hlev]
    exact hcutR p₁.1 p₁.2.1 p₁.2.2 (hGmem p₁ hp₁).1 (hGmem p₁ hp₁).2.1 i j hj hij
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ s₀ := by
    refine le_trans (Finset.card_le_card ?_) (hslice E₀ p₁.2.2)
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨⟨h1, h2, h3⟩, _, h5⟩ := (hGiff q).1 hq.1
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 h1,
      Finset.mem_product.2 ⟨Finset.mem_range.2 h2, Finset.mem_range.2 h3⟩⟩, hq.2, h5⟩
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hf hg
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2), ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq hqq =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hqq
  have hm0 : ((f.natDegree : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) - 1 ≠ 0 := by
    intro hcon
    have h' : (g.natDegree : 𝕜) / (f.natDegree : 𝕜) = 1 := eq_of_sub_eq_zero hcon
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact exclusion_of_tower hf hg hcA hcB (by omega) hR hx hy hxw hyw
    hlone hT hmax hG hGmem hAcol hBcol hq₀G
    hcutq hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hf hg
      (ρ := (g.natDegree : 𝕜) / (f.natDegree : 𝕜))
      (κ := ((E₀ : 𝕜) - w * ((g.natDegree : 𝕜) - 1 + k * f.natDegree)) / (f.natDegree : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ hp₁ rfl

/-! ### §3.2, assembled at `w = x + y + 1` -/

/-- **§3.2's exclusion.**  A parity class of the box carrying more monomials than it has equations
cannot exist, for any parameter set with `w = x + y + 1`: the overflow produces a nonzero family
with condition (3) at `(w, x, y)` and `h = 1`, the double tower carries condition (3) to every
level, and `exclusion_of_tower` contradicts it.  What is left to the caller is pure arithmetic in
`(k, ℓ, p, q)`: the two weight conditions, the count of one row of a level set, and the cut on the
relation's own support.  This is `no_relation_three` with `(3, 1, 1)` replaced by `(w, x, y)`. -/
theorem no_relation_gen [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree w p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * w * f.natDegree + j * w * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y p) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3 w x y 1 hx hy (by norm_num) (by omega) (by omega) (by omega)
    hf hg hcA hcB hAg hBg hlone hA₀ hB₀ hAk
    (fun a b => by have := hRdeg a b; omega) hRne hT0 hRbox hmn hslice ?_
  · intro a b r hr hne i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
    have hs := slack_anti k ℓ f.natDegree g.natDegree w x y (r := r) h1 h2
    have hp' : (p.1, p.2.1, r) = p := by rw [h3]
    rw [hp'] at hs
    have heq : ((i * (w + 1 - 1) * f.natDegree + j * (w + 1 - 1) * g.natDegree : ℕ) : ℤ)
        = ((i * w * f.natDegree + j * w * g.natDegree : ℕ) : ℤ) := by
      rw [Nat.add_sub_cancel]
    rw [heq]
    exact lt_of_lt_of_le (hcut p hpS i j (h3 ▸ hj) (h3 ▸ hij)) hs

/-! ### The three instances §3.2 uses -/

/-- **§3.2 at `(w, x, y) = (3, 1, 1)`.** `no_relation_gen`, instantiated. -/
theorem no_relation_311 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 3)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * f.natDegree + j * 3 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 3 1 1 p) :
    False := by
  refine no_relation_gen 3 1 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut
/-- **§3.2 at `(w, x, y) = (4, 2, 1)`.** `no_relation_gen`, instantiated. -/
theorem no_relation_421 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (4 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 4 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 4 * f.natDegree + j * 4 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 4 2 1 p) :
    False := by
  refine no_relation_gen 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut
/-- **§3.2 at `(w, x, y) = (5, 3, 1)`.** `no_relation_gen`, instantiated. -/
theorem no_relation_531 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (5 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 5 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 5 * f.natDegree + j * 5 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 3 1 p) :
    False := by
  refine no_relation_gen 5 3 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg
    hlone hA₀ hB₀ hAk Sset hbox hrw hu hv hcard hmn hslice hcut
/-! ### `(5, 2, 1)`: four Taylor data survive

At `(w, x, y) = (5, 2, 1)` one has `w = x + y + 2`, and the forcing of `forcing_gen` fails: the
data `(e, d, a', b')` with `e, d ≥ 1` and `e(2 + a') + d(1 + b') < 5` are

```
(1,1,0,0) → exponent 2 ,   (1,1,1,0) → 1 ,   (1,1,0,1) → 1 ,   (1,2,0,0) → 1 .
```

So condition (3) is **five** scalar equations per grid pair, not one: a double root of the
order-`(0,0)` family at `μ_{1,1}`, a simple root of each of the two order-one shifts, and a simple
root of the order-`(0,0)` family at the half pole `μ_{1,2} = μ_{1,1}/2`.  `cond3_521_iff` is that
decomposition; `exists_grid_relation_multi` is the counting it needs, since the five rows sit in
five different reflection classes. -/

/-- **The forcing at `(5, 2, 1)`.** -/
lemma forcing_521 {e d a b : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (h : e * (2 + a) + d * (1 + b) < 5) :
    (e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 0) ∨ (e = 1 ∧ d = 1 ∧ a = 1 ∧ b = 0) ∨
      (e = 1 ∧ d = 1 ∧ a = 0 ∧ b = 1) ∨ (e = 1 ∧ d = 2 ∧ a = 0 ∧ b = 0) := by
  have h1 : 2 + a ≤ e * (2 + a) := Nat.le_mul_of_pos_left _ he
  have h2 : 1 + b ≤ d * (1 + b) := Nat.le_mul_of_pos_left _ hd
  have h3 : e * 2 ≤ e * (2 + a) := Nat.mul_le_mul (le_refl e) (by omega)
  have h4 : d * 1 ≤ d * (1 + b) := Nat.mul_le_mul (le_refl d) (by omega)
  have he1 : e = 1 := by omega
  subst he1
  rw [one_mul] at h
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · rcases Nat.eq_zero_or_pos b with rfl | hb1
    · have hd3 : d = 1 ∨ d = 2 := by omega
      rcases hd3 with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))
    · have hb' : b = 1 := by omega
      subst hb'
      have hd1 : d = 1 := by omega
      subst hd1
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  · have ha' : a = 1 := by omega
    subst ha'
    have hb' : b = 0 := by omega
    subst hb'
    have hd1 : d = 1 := by omega
    subst hd1
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)

/-- **Condition (3) at `(w, x, y) = (5, 2, 1)`**, decomposed: a double root at the pole with
weights `(1,1)`, a simple root of each order-one Taylor shift, and a simple root at the pole with
weights `(1,2)`. -/
lemma cond3_521_iff (R : ℕ → ℕ → 𝕜[X]) (cA cB : 𝕜) (k ℓ A B : ℕ) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Cond3 R cA cB k ℓ A B 5 2 1 ↔
      ∀ i < k, ∀ j < ℓ,
        ((X - C (muP cA cB k ℓ 1 1 i j)) ^ 2 ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 0) ∧
        ((X - C (muP cA cB k ℓ 1 1 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 1 0) ∧
        ((X - C (muP cA cB k ℓ 1 1 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 1) ∧
        ((X - C (muP cA cB k ℓ 1 2 i j)) ∣ shift R (i : 𝕜) (j : 𝕜) A B 0 0) := by
  constructor
  · intro h i hi j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := h i hi j hj 1 1 le_rfl le_rfl 0 (by omega) 0 (by omega)
      simpa using this
    · have := h i hi j hj 1 1 le_rfl le_rfl 1 (by omega) 0 (by omega)
      simpa using this
    · have := h i hi j hj 1 1 le_rfl le_rfl 0 (by omega) 1 (by omega)
      simpa using this
    · have := h i hi j hj 1 2 le_rfl (by norm_num) 0 (by omega) 0 (by omega)
      simpa using this
  · intro h i hi j hj e d he hd a' ha' b' hb'
    obtain ⟨h1, h2, h3, h4⟩ := h i hi j hj
    rcases Nat.lt_or_ge (e * (2 + a') + d * (1 + b')) 5 with hlt | hge
    · rcases forcing_521 he hd hlt with ⟨he1, hd1, ha0, hb0⟩ | ⟨he1, hd1, ha0, hb0⟩ |
        ⟨he1, hd1, ha0, hb0⟩ | ⟨he1, hd1, ha0, hb0⟩ <;>
        subst he1 <;> subst hd1 <;> subst ha0 <;> subst hb0 <;> norm_num
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · rw [Nat.sub_eq_zero_of_le hge, pow_zero]
      exact one_dvd _

/-! ### Rows of several reflection classes

Each of the five rows of `(5, 2, 1)` has its own behaviour under the two reflections: the
derivative row carries the extra sign `(-1)^(k-1)` of one pole factor, the order-`(1,0)` row the
extra sign `(-1)` of one lost `X` factor, and so on.  A relation must kill all of them, so the
count that has to be beaten is the **sum** of `H_k(U c) · H_ℓ(V c)` over the row kinds `c`. -/

/-- **More columns than the whole multi-class system forces a nonzero relation.**  This is
`exists_grid_relation` for finitely many row kinds, each with its own pair of reflection
parities. -/
theorem exists_grid_relation_multi {ι : Type*} {S : Finset ι} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (k l : ℕ) (U V : κ → ℕ) (col : κ → ι → ℕ → ℕ → 𝕜)
    (hsx : ∀ c, ∀ p ∈ S, ∀ i < k, ∀ j, col c p (k - 1 - i) j = (-1) ^ (U c) * col c p i j)
    (hsy : ∀ c, ∀ p ∈ S, ∀ i, ∀ j < l, col c p i (l - 1 - j) = (-1) ^ (V c) * col c p i j)
    (hcard : ∑ c : κ, Hn k (U c) * Hn l (V c) < S.card) :
    ∃ g : ι → 𝕜, (∀ c, ∀ i < k, ∀ j < l, (∑ p ∈ S, g p * col c p i j) = 0) ∧
      ∃ p ∈ S, g p ≠ 0 := by
  classical
  have hcard' : Fintype.card ((c : κ) × { z // z ∈ reps k (U c) ×ˢ reps l (V c) }) < S.card := by
    rw [Fintype.card_sigma]
    refine lt_of_le_of_lt (le_of_eq ?_) hcard
    exact Finset.sum_congr rfl fun c _ => by
      rw [Fintype.card_coe, Finset.card_product, card_reps, card_reps]
  obtain ⟨g, hsum, p, hp, hgp⟩ :=
    exists_relation_of_card_lt' (S := S)
      (fun p => fun z : ((c : κ) × { z // z ∈ reps k (U c) ×ˢ reps l (V c) }) =>
        col z.1 p z.2.1.1 z.2.1.2) hcard'
  refine ⟨g, fun c => ?_, p, hp, hgp⟩
  refine relation_extends k l (U c) (V c) g (col c) (hsx c) (hsy c) ?_
  intro i hi j hj
  have := congrFun hsum ⟨c, ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩⟩⟩
  simpa [Finset.sum_apply] using this

/-! ### The five columns of `(5, 2, 1)`

The four divisibilities of `cond3_521_iff` are five scalar equations per grid pair.  Each is a
linear functional of the coefficient family, so each is a row of the linear system, with its own
column formula and its own pair of reflection parities.  `colQ` is the general column: Taylor
order `(a', b')`, derivative order `dd`, pole weights `(e, d)`.
-/

/-- A double root at `t` is a root of the polynomial and of its derivative. -/
lemma sq_dvd_iff_double_root {p : 𝕜[X]} {t : 𝕜} :
    (X - C t) ^ 2 ∣ p ↔ p.eval t = 0 ∧ (derivative p).eval t = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [← le_rootMultiplicity_iff hp]
    have hiff := one_lt_rootMultiplicity_iff_isRoot (t := t) hp
    simp only [Polynomial.IsRoot.def] at hiff
    constructor
    · intro h; exact hiff.1 (by omega)
    · intro h; have := hiff.2 h; omega

/-- **Any linear functional of a Taylor shift of `famOf`, read off the relation.**  Taking `L` to
be evaluation gives `eval_shift_famOf`; taking it to be evaluation after `derivative` gives the
derivative row. -/
lemma map_shift_famOf {A B : ℕ} (Sset : Finset (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → 𝕜)
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (t₁ t₂ : 𝕜) (a' b' : ℕ) (L : 𝕜[X] →ₗ[𝕜] 𝕜) :
    L (shift (famOf Sset g) t₁ t₂ A B a' b')
      = ∑ p ∈ Sset, g p * ((p.1.choose a' : 𝕜) * t₁ ^ (p.1 - a') *
          ((p.2.1.choose b' : 𝕜) * t₂ ^ (p.2.1 - b')) * L (X ^ p.2.2)) := by
  classical
  have hmem : ∀ p ∈ Sset, (p.1, p.2.1) ∈ range A ×ˢ range B := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbox p hp
    simp [Finset.mem_product, h1, h2]
  have step : L (shift (famOf Sset g) t₁ t₂ A B a' b')
      = ∑ a ∈ range A, ∑ b ∈ range B,
          ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
            L (famOf Sset g a b) := by
    unfold shift
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [C_mul', map_smul, smul_eq_mul]
  rw [step, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to hmem
      (fun p => g p * ((p.1.choose a' : 𝕜) * t₁ ^ (p.1 - a') *
        ((p.2.1.choose b' : 𝕜) * t₂ ^ (p.2.1 - b')) * L (X ^ p.2.2)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨a, b⟩ := z
  have hfam : L (famOf Sset g a b)
      = ∑ q ∈ Sset.filter (fun q => (q.1, q.2.1) = (a, b)), g q * L (X ^ q.2.2) := by
    unfold famOf
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [C_mul', map_smul, smul_eq_mul]
  rw [hfam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := (Finset.mem_filter.1 hq).2
  simp only [Prod.mk.injEq] at hq'
  rw [hq'.1, hq'.2]
  ring

/-- The column of the monomial `p` in the row of Taylor order `(a', b')`, derivative order `dd`
and pole weights `(e, d)`, in centred coordinates.  At `a' = b' = dd = 0` and `e = d = 1` this is
`colC`. -/
def colQ (cA cB : 𝕜) (k ℓ a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) (i j : ℕ) : 𝕜 :=
  (p.1.choose a' : 𝕜) * ((i : 𝕜) - ctr k) ^ (p.1 - a') *
    ((p.2.1.choose b' : 𝕜) * ((j : 𝕜) - ctr ℓ) ^ (p.2.1 - b')) *
    ((p.2.2.descFactorial dd : 𝕜) * muP cA cB k ℓ e d i j ^ (p.2.2 - dd))

/-- A `(-1)`-power is its own inverse. -/
private lemma neg_one_pow_sq (n : ℕ) : ((-1 : 𝕜)) ^ n * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **The `f`-reflection acts on the row `(a', b', dd)` of the class `u` by `(-1)^(u + a' +
(k-1)dd)`:** the lost `a'` factors of `X` and the `dd` differentiated pole factors each flip the
sign. -/
lemma colQ_reflect_x {cA cB : 𝕜} {k ℓ : ℕ} (a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) {u : ℕ}
    (hu : (p.1 + (k - 1) * p.2.2) % 2 = u % 2) {i : ℕ} (hi : i < k) (j : ℕ) :
    colQ cA cB k ℓ a' b' dd e d p (k - 1 - i) j
      = (-1) ^ (u + (a' + (k - 1) * dd)) * colQ cA cB k ℓ a' b' dd e d p i j := by
  unfold colQ
  by_cases h1 : p.1 < a'
  · rw [Nat.choose_eq_zero_of_lt h1]; push_cast; ring
  by_cases h2 : p.2.2 < dd
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h2]; push_cast; ring
  push_neg at h1 h2
  have hmul : (k - 1) * (p.2.2 - dd) + (k - 1) * dd = (k - 1) * p.2.2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hsum : p.1 - a' + (k - 1) * (p.2.2 - dd) + (a' + (k - 1) * dd)
      = p.1 + (k - 1) * p.2.2 := by omega
  have h0 : ((-1 : 𝕜)) ^ (p.1 + (k - 1) * p.2.2) = (-1) ^ u := by
    rw [neg_one_pow_mod_two, hu, ← neg_one_pow_mod_two]
  have hmix : ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) * (-1) ^ (a' + (k - 1) * dd)
      = (-1) ^ u := by rw [← pow_add, hsum, h0]
  have hsign : ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd))
      = (-1) ^ (u + (a' + (k - 1) * dd)) := by
    calc ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd))
        = ((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) *
            ((-1) ^ (a' + (k - 1) * dd) * (-1) ^ (a' + (k - 1) * dd)) := by
          rw [neg_one_pow_sq, mul_one]
      _ = (((-1 : 𝕜)) ^ (p.1 - a' + (k - 1) * (p.2.2 - dd)) * (-1) ^ (a' + (k - 1) * dd)) *
            (-1) ^ (a' + (k - 1) * dd) := by ring
      _ = (-1) ^ u * (-1) ^ (a' + (k - 1) * dd) := by rw [hmix]
      _ = (-1) ^ (u + (a' + (k - 1) * dd)) := by ring
  rw [cast_refl_index hi, muP_reflect_x cA cB k ℓ e d hi j,
    show (k : 𝕜) - 1 - (i : 𝕜) - ctr k = -((i : 𝕜) - ctr k) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign]
  ring

/-- **The `g`-reflection acts on the row `(a', b', dd)` of the class `v` by `(-1)^(v + b' +
(ℓ-1)dd)`.** -/
lemma colQ_reflect_y {cA cB : 𝕜} {k ℓ : ℕ} (a' b' dd e d : ℕ) (p : ℕ × ℕ × ℕ) {v : ℕ}
    (hv : (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2) (i : ℕ) {j : ℕ} (hj : j < ℓ) :
    colQ cA cB k ℓ a' b' dd e d p i (ℓ - 1 - j)
      = (-1) ^ (v + (b' + (ℓ - 1) * dd)) * colQ cA cB k ℓ a' b' dd e d p i j := by
  unfold colQ
  by_cases h1 : p.2.1 < b'
  · rw [Nat.choose_eq_zero_of_lt h1]; push_cast; ring
  by_cases h2 : p.2.2 < dd
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h2]; push_cast; ring
  push_neg at h1 h2
  have hmul : (ℓ - 1) * (p.2.2 - dd) + (ℓ - 1) * dd = (ℓ - 1) * p.2.2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hsum : p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd) + (b' + (ℓ - 1) * dd)
      = p.2.1 + (ℓ - 1) * p.2.2 := by omega
  have h0 : ((-1 : 𝕜)) ^ (p.2.1 + (ℓ - 1) * p.2.2) = (-1) ^ v := by
    rw [neg_one_pow_mod_two, hv, ← neg_one_pow_mod_two]
  have hmix : ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) * (-1) ^ (b' + (ℓ - 1) * dd)
      = (-1) ^ v := by rw [← pow_add, hsum, h0]
  have hsign : ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd))
      = (-1) ^ (v + (b' + (ℓ - 1) * dd)) := by
    calc ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd))
        = ((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) *
            ((-1) ^ (b' + (ℓ - 1) * dd) * (-1) ^ (b' + (ℓ - 1) * dd)) := by
          rw [neg_one_pow_sq, mul_one]
      _ = (((-1 : 𝕜)) ^ (p.2.1 - b' + (ℓ - 1) * (p.2.2 - dd)) * (-1) ^ (b' + (ℓ - 1) * dd)) *
            (-1) ^ (b' + (ℓ - 1) * dd) := by ring
      _ = (-1) ^ v * (-1) ^ (b' + (ℓ - 1) * dd) := by rw [hmix]
      _ = (-1) ^ (v + (b' + (ℓ - 1) * dd)) := by ring
  rw [cast_refl_index hj, muP_reflect_y cA cB k ℓ e d i hj,
    show (ℓ : 𝕜) - 1 - (j : 𝕜) - ctr ℓ = -((j : 𝕜) - ctr ℓ) by unfold ctr; ring,
    neg_pow, mul_pow, ← pow_mul, ← hsign]
  ring

/-- **The row of order `(a', b', dd)` at the pole `(e, d)`, read off the relation.** -/
lemma map_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' dd e d i j : ℕ)
    (L : 𝕜[X] →ₗ[𝕜] 𝕜)
    (hL : ∀ r : ℕ, L (X ^ r) = (r.descFactorial dd : 𝕜) * muP cA cB k ℓ e d i j ^ (r - dd)) :
    L (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b')
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' dd e d p i j := by
  rw [shift_centred, map_shift_famOf Sset g hbox _ _ a' b' L]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hL]
  unfold colQ
  ring

/-- The value row. -/
lemma eval_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' e d i j : ℕ) :
    (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b').eval (muP cA cB k ℓ e d i j)
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' 0 e d p i j :=
  map_shift_famOf_colQ Sset g hbox a' b' 0 e d i j (leval (muP cA cB k ℓ e d i j))
    (fun r => by simp)

/-- The derivative row. -/
lemma deriv_eval_shift_famOf_colQ {A B : ℕ} {cA cB : 𝕜} {k ℓ : ℕ} (Sset : Finset (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ → 𝕜) (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (a' b' e d i j : ℕ) :
    (derivative (shift (fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b)
        (i : 𝕜) (j : 𝕜) A B a' b')).eval (muP cA cB k ℓ e d i j)
      = ∑ p ∈ Sset, g p * colQ cA cB k ℓ a' b' 1 e d p i j :=
  map_shift_famOf_colQ Sset g hbox a' b' 1 e d i j
    ((leval (muP cA cB k ℓ e d i j)).comp derivative) (fun r => by simp [derivative_X_pow])

/-- **The wiring of §3.2 at `(w, x, y) = (5, 2, 1)`.**  Here `w = x + y + 2`, so one grid pair
carries five rows, sitting in five different reflection classes: the value and the derivative at
the pole `μ_{1,1}`, the two order-one Taylor shifts, and the value at the half pole `μ_{1,2}`.  A
class of the box carrying more monomials than the five classes have equations yields a nonzero
coefficient family of degree `< 5` satisfying condition (3) with `(w, x, y) = (5, 2, 1)`. -/
theorem cond3_of_class_overflow_521 (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ 4) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B 5 2 1 ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
  classical
  obtain ⟨g, hrel, p, hpS, hgp⟩ :=
    exists_grid_relation_multi (S := Sset) k ℓ
      ![u, u + (k - 1), u + 1, u, u] ![v, v + (ℓ - 1), v, v + 1, v]
      ![colQ cA cB k ℓ 0 0 0 1 1, colQ cA cB k ℓ 0 0 1 1 1, colQ cA cB k ℓ 1 0 0 1 1,
        colQ cA cB k ℓ 0 1 0 1 1, colQ cA cB k ℓ 0 0 0 1 2]
      (by
        intro c q hq i hi j
        fin_cases c
        · simpa using colQ_reflect_x 0 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 1 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 1 0 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 1 0 1 1 q (hu q hq) hi j
        · simpa using colQ_reflect_x 0 0 0 1 2 q (hu q hq) hi j)
      (by
        intro c q hq i j hj
        fin_cases c
        · simpa using colQ_reflect_y 0 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 1 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 1 0 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 1 0 1 1 q (hv q hq) i hj
        · simpa using colQ_reflect_y 0 0 0 1 2 q (hv q hq) i hj)
      (by simpa [Fin.sum_univ_five] using hcard)
  refine ⟨fun a b => shift (famOf Sset g) (-(ctr k)) (-(ctr ℓ)) A B a b, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine shift_natDegree_le (fun a' b' => ?_) _ _ _ _ _ _
    have := natDegree_famOf_lt (w := 5) (by norm_num) Sset g hr a' b'
    omega
  · by_contra hcon
    refine famOf_ne_zero hpS hgp
      (ne_zero_of_centred (c := ctr k) (c' := ctr ℓ) (hbox p hpS).1 (hbox p hpS).2 fun a b => ?_)
    by_cases hab : a < A ∧ b < B
    · by_contra hne
      exact hcon ⟨a, hab.1, b, hab.2, hne⟩
    · exact shift_out_of_range _ _ _ hab
  · rw [cond3_521_iff _ cA cB k ℓ A B hA hB]
    intro i hi j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sq_dvd_iff_double_root]
      refine ⟨?_, ?_⟩
      · rw [eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 0 i hi j hj
      · rw [deriv_eval_shift_famOf_colQ Sset g hbox 0 0 1 1 i j]
        simpa using hrel 1 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 1 0 1 1 i j]
      simpa using hrel 2 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 1 1 1 i j]
      simpa using hrel 3 i hi j hj
    · rw [dvd_iff_isRoot, Polynomial.IsRoot.def, eval_shift_famOf_colQ Sset g hbox 0 0 1 2 i j]
      simpa using hrel 4 i hi j hj
  · intro a b r hne
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

/-- **§3.2 at `(w, x, y) = (5, 2, 1)`.**  Here `w = x + y + 2`, so the overflow has to beat the
five classes of `cond3_of_class_overflow_521` and the tower runs at `h = 2`; the increment of the
tower is `w + h - 1 = 6`.  Otherwise the shape is that of the other three instances. -/
theorem no_relation_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v s₀ : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 < 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card)
    (hmn : f.natDegree ≠ g.natDegree)
    (hslice : ∀ E r : ℕ, ((range A₀ ×ˢ (range B₀ ×ˢ range (5 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ f.natDegree g.natDegree 5 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ Sset, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 6 * f.natDegree + j * 6 * g.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 2 1 p) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521 cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hg hcA hcB hAg hBg hlone (by omega) (by omega) hAk
    (fun a b => by have := hRdeg a b; omega) hRne hT0 hRbox hmn hslice ?_
  · intro a b r hr hne i j hj hij
    obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
    have hs := slack_anti k ℓ f.natDegree g.natDegree 5 2 1 (r := r) h1 h2
    have hp' : (p.1, p.2.1, r) = p := by rw [h3]
    rw [hp'] at hs
    exact lt_of_lt_of_le (hcut p hpS i j (h3 ▸ hj) (h3 ▸ hij)) hs

end JSP773.DSec1

end
