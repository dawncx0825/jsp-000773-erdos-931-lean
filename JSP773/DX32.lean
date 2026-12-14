import JSP773.DCut32

/-!
# Appendix D §3.2: the `X` direction alone

§3.2 of Peilin's unequal-lengths note says, for `3 ≤ ℓ ≤ 30` and `k ≥ K`, that *"we use (7) in the
`X` direction"* and that *"among the terms of any least-slack group the largest layer index is at
least its size minus one, so the first consequence of (7) applies"*.  So §3.2 runs the single
tower `R, Δ_X R, Δ_X² R, …` and `consequence_one`, not the double tower of §3.1.

This matters: the cut `exclusion_of_tower` asks for charges a term `j c n` for the `Y` direction,
and at `ℓ = 3, k ≈ 200` the slope is `ρ ≈ 66`, so already `j = 1` costs more than any slack in the
box.  The `(w, x, y)` sets of §3.2 simply do not satisfy it.  What they do satisfy is the `X`-only
cut `i c m < D` for `i` below the size of the term's own level set, which is what this file's
exclusion asks for.

Contents:

* `group_sum_eq_sub`, `consequence_one_sub` — `consequence_one`, with the exact description of a
  level set (`hfil`) weakened to a containment plus the vanishing of the coefficients outside it,
  which is what the tower actually gives (`hzero_of_tower`), and with the witness allowed to be
  absent when the whole level is already zero.
* `hmaxcol_iterFam_gen` — `hmaxcol_iterFam` for a general `(w, h)`.
* `exclusion_of_cond3_X` — the `X`-only analogue of `exclusion_of_cond3`.
-/

namespace JSP773.DSec1

open Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- `Δ_Y` applied zero times is the identity: the double tower at `j = 0` is the `X` tower. -/
lemma iterFamXY_right_zero (R : ℕ → ℕ → 𝕜[X]) (Ag Bg w h : ℕ) (A B : ℕ → ℕ) (i : ℕ) :
    iterFamXY R Ag Bg w h A B i 0 = iterFam R Ag w h A i := rfl

/-- **`group_sum_eq` with the level set only contained in the group's image.**  The terms of the
level set outside the image carry a zero coefficient, so they contribute nothing. -/
lemma group_sum_eq_sub [IsAlgClosed 𝕜] [DecidableEq 𝕜] {f g : 𝕜[X]} {F : ℕ → ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ} {B : ℕ}
    (hF : ∀ i, F (i + 1) = dxFam (F i) Ag (A i) w h) (hwh : 1 ≤ w + h)
    {α β : 𝕜[X]} {k ℓ : ℕ} {E : ℕ → ℕ} {G : Finset (ℕ × ℕ × ℕ)} (i : ℕ)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (hmaxcol : ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ → (F j a₁ p.2.1).coeff p.2.2 = 0)
    (hAcol : ∀ p ∈ G, ∀ j, p.1 + j * (w + h - 1) < A j)
    (hsub : G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i))
    (hz : ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0) :
    ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      (term (F i) w f g α β p).leadingCoeff
      = f.leadingCoeff ^ (i * (w + h - 1)) *
        ∑ p ∈ G, dV F w f g α β p *
          ∏ t ∈ range i, (alphaV Ag p + (((w : 𝕜) + h - 1) * t + shiftK Ag w h)) := by
  classical
  have hsplit : ∑ p ∈ G.image (fun p => (p.1 + i * (w + h - 1), p.2)),
        (term (F i) w f g α β p).leadingCoeff
      = ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g α β p).leadingCoeff :=
    Finset.sum_subset hsub fun p hp hnp => by
      rw [leadingCoeff_term, hz p hp hnp]; ring
  rw [← hsplit, sum_image, mul_sum]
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

/-- **Appendix D §2, consequence 1, in the shape the tower provides.**  `consequence_one` with
`hfil` weakened to `hsub` + `hz`, and `hwit` allowed to be vacuous at a level whose coefficients
all vanish. -/
theorem consequence_one_sub [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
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
    (hsub : ∀ i < s, G.image (fun p => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i))
    (hz : ∀ i < s, ∀ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
      p ∉ G.image (fun p => (p.1 + i * (w + h - 1), p.2)) →
      (F i p.1 p.2.1).coeff p.2.2 = 0)
    (hmaxE : ∀ i < s, ∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
      (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≤ E i)
    (hwit : ∀ i < s, (∀ p ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p.1 p.2.1).coeff p.2.2 ≠ 0 → expo k ℓ f.natDegree g.natDegree w p ≠ E i) ∨
      (∃ p₀ ∈ range (A i) ×ˢ (range B ×ˢ range (w + 1)),
        (F i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ f.natDegree g.natDegree w p₀ = E i ∧
          0 < slack k ℓ f.natDegree g.natDegree w x y p₀))
    (hinj : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q) :
    ∀ p ∈ G, (F 0 p.1 p.2.1).coeff p.2.2 = 0 := by
  classical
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
    have hzero : ∑ p ∈ (range (A i) ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E i),
        (term (F i) w f g αP βP p).leadingCoeff = 0 := by
      rcases hwit i hi with hnone | ⟨p₀, hp₀mem, hc₀, hE₀, hpos₀⟩
      · refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_filter] at hp
        by_cases hc : (F i p.1 p.2.1).coeff p.2.2 = 0
        · rw [leadingCoeff_term, hc]; ring
        · exact absurd hp.2 (hnone p hp.1 hc)
      · rw [hαdef, hβdef, ← phi_coeff_top (xs := fun n : ℕ => (n : 𝕜))
          (ys := fun n : ℕ => (n : 𝕜)) hf hg hcA hcB (F i) (A i) B w (hmaxE i hi)]
        exact least_slack_relation (A := A i) (B := B) hf hg hxs hys hcA hcB
          (fun a b => hR i a b) hx hy hxw hyw hlone (hT i) hp₀mem hc₀ hE₀ hpos₀ (hmaxE i hi)
    rw [group_sum_eq_sub hF hwh i hr hmaxcol hAcol (hsub i hi) (hz i hi)] at hzero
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

/-- **`hmaxcol_iterFam` for a general `(w, h)`.** -/
theorem hmaxcol_iterFam_gen {R : ℕ → ℕ → 𝕜[X]} {Ag w h : ℕ} {A : ℕ → ℕ}
    {G : Finset (ℕ × ℕ × ℕ)} (hwh : 1 ≤ w + h)
    (hr : ∀ p ∈ G, p.2.2 ≤ w)
    (h0 : ∀ p ∈ G, ∀ a₁, p.1 < a₁ → (R a₁ p.2.1).coeff p.2.2 = 0) :
    ∀ p ∈ G, ∀ j, ∀ a₁, p.1 + j * (w + h - 1) < a₁ →
      (iterFam R Ag w h A j a₁ p.2.1).coeff p.2.2 = 0 := by
  intro p hp j a₁ ha₁
  exact iterFam_coeff_zero_of_gt (m := w + h - 1) (hr p hp) (by omega) (h0 p hp) j a₁ ha₁

/-- The `j = 0` image, with `0 * c` cleared. -/
lemma image_shift_right_zero (G : Finset (ℕ × ℕ × ℕ)) (i c : ℕ) :
    G.image (fun q : ℕ × ℕ × ℕ => (q.1 + i * c, (q.2.1 + 0 * c, q.2.2)))
      = G.image (fun q : ℕ × ℕ × ℕ => (q.1 + i * c, q.2)) := by
  refine Finset.image_congr ?_
  intro q _
  simp

/-! ### The `X`-only exclusion

The shape is `exclusion_of_cond3`'s, with the `Y` tower dropped: the group is the whole maximal
level set of the relation's support, the relation it carries is `consequence_one`'s, and the cut
is the `X`-only one — the group's slack must exceed `i c m` for every `i` below the group's size.
-/

/-! ### Injectivity of `α` when the columns span less than `2k`

§3.2's last parameter set `(w, x, y) = (5, 2, 1)` has slack below `2k` at `a = b = 0`, so its
columns only satisfy `a < 2k` and `alpha_cancel` no longer pins the row.  The only collision it
allows is `r' = r + 1`, `a' = a + k`; on a level set of `expo` that forces `m ≥ n`, so for
`m < n` — which (1) gives whenever `k` is large — injectivity survives. -/

/-- With columns below `2k`, equal `α` means equal row, or a jump of exactly one degree. -/
private lemma alpha_cancel_two {k : ℕ} (a₁ a₂ r₁ r₂ : ℕ) (h1 : a₁ < 2 * k) (h2 : a₂ < 2 * k)
    (heq : a₁ + k * r₂ = a₂ + k * r₁) :
    (r₁ = r₂ ∧ a₁ = a₂) ∨ (r₁ = r₂ + 1 ∧ a₁ = a₂ + k) ∨ (r₂ = r₁ + 1 ∧ a₂ = a₁ + k) := by
  rcases lt_trichotomy r₁ r₂ with hlt | heqr | hgt
  · rcases Nat.lt_or_ge (r₁ + 1) r₂ with h2step | h2step
    · exfalso
      have hb : k * (r₁ + 2) ≤ k * r₂ := Nat.mul_le_mul_left k (by omega)
      have he : k * (r₁ + 2) = k * r₁ + 2 * k := by ring
      omega
    · have hr : r₂ = r₁ + 1 := by omega
      have he : k * r₂ = k * r₁ + k := by rw [hr]; ring
      exact Or.inr (Or.inr ⟨hr, by omega⟩)
  · refine Or.inl ⟨heqr, ?_⟩
    rw [heqr] at heq
    omega
  · rcases Nat.lt_or_ge (r₂ + 1) r₁ with h2step | h2step
    · exfalso
      have hb : k * (r₂ + 2) ≤ k * r₁ := Nat.mul_le_mul_left k (by omega)
      have he : k * (r₂ + 2) = k * r₂ + 2 * k := by ring
      omega
    · have hr : r₁ = r₂ + 1 := by omega
      have he : k * r₁ = k * r₂ + k := by rw [hr]; ring
      exact Or.inr (Or.inl ⟨hr, by omega⟩)

/-- A one-degree jump with `a' = a + k` cannot stay on a level set of `expo` when `m < n`. -/
private lemma no_jump_of_expo {k ℓ m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m < n)
    {p q : ℕ × ℕ × ℕ} (hrp : p.2.2 ≤ w) (hrq : q.2.2 ≤ w)
    (hr : p.2.2 = q.2.2 + 1) (ha : p.1 = q.1 + k)
    (h : expo k ℓ m n w p = expo k ℓ m n w q) : False := by
  have he : (expo k ℓ m n w p : ℤ) = expo k ℓ m n w q := by exact_mod_cast h
  rw [expo_cast k ℓ m n w p hm hn hrp, expo_cast k ℓ m n w q hm hn hrq] at he
  have hr' : (p.2.2 : ℤ) = (q.2.2 : ℤ) + 1 := by exact_mod_cast hr
  have ha' : (p.1 : ℤ) = (q.1 : ℤ) + k := by exact_mod_cast ha
  rw [hr', ha'] at he
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hmn' : (m : ℤ) < n := by exact_mod_cast hmn
  -- `he` now says `m + n * (b_p - b_q + ℓ - 1) = 0`
  have hkey : (m : ℤ) + (n : ℤ) * ((p.2.1 : ℤ) - q.2.1 + (ℓ : ℤ) - 1) = 0 := by linarith [he]
  set d : ℤ := (q.2.1 : ℤ) - p.2.1 - (ℓ : ℤ) + 1 with hd
  have hnd : (n : ℤ) * d = m := by rw [hd]; linarith [hkey]
  by_cases hc : d ≤ 0
  · have h0 : (0 : ℤ) ≤ (n : ℤ) * (-d) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hc1 : (1 : ℤ) ≤ d := by omega
    have : (n : ℤ) * 1 ≤ (n : ℤ) * d := by
      exact mul_le_mul_of_nonneg_left hc1 (by linarith)
    linarith

/-- **`consequence_one`'s hypothesis `hinj`, on a level set of `expo` with columns below `2k`.** -/
theorem hinj_of_expo_two {Ag k ℓ m n w : ℕ} (hAg : Ag + 1 = k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m < n) {G : Finset (ℕ × ℕ × ℕ)} {E : ℕ} (hcol : ∀ p ∈ G, p.1 < 2 * k)
    (hG : ∀ p ∈ G, expo k ℓ m n w p = E) (hrw : ∀ p ∈ G, p.2.2 ≤ w) :
    ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
  intro p hp q hq hα
  have hk : ((Ag : 𝕜) + 1) = (k : 𝕜) := by rw [← hAg]; push_cast; ring
  rw [alphaV, alphaV, hk] at hα
  have hcast : ((p.1 + k * q.2.2 : ℕ) : 𝕜) = ((q.1 + k * p.2.2 : ℕ) : 𝕜) := by
    push_cast
    linear_combination hα
  have hnat : p.1 + k * q.2.2 = q.1 + k * p.2.2 := Nat.cast_injective hcast
  have hexpo : expo k ℓ m n w p = expo k ℓ m n w q := (hG p hp).trans (hG q hq).symm
  rcases alpha_cancel_two p.1 q.1 p.2.2 q.2.2 (hcol p hp) (hcol q hq) hnat with
    ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩
  · have hb := hrow_of_expo hm hn hG hrw p hp q hq ha hr
    obtain ⟨a₁, b₁, r₁⟩ := p
    obtain ⟨a₂, b₂, r₂⟩ := q
    simp only at ha hb hr
    simp [ha, hb, hr]
  · exact (no_jump_of_expo hm hn hmn (hrw p hp) (hrw q hq) hr ha hexpo).elim
  · exact (no_jump_of_expo hm hn hmn (hrw q hq) (hrw p hp) hr ha hexpo.symm).elim

/-- **No nonzero family with condition (3) survives the `X` tower.**  `exclusion_of_cond3` with
`consequence_two` replaced by `consequence_one`: no `Y` steps, so the cut costs `i c m` only, but
it has to hold up to the size of the maximal level set rather than up to `s₀`. -/
theorem exclusion_of_cond3_X [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    (hcutR : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 → ∀ i : ℕ,
      i < ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
            expo k ℓ f.natDegree g.natDegree w q
              = expo k ℓ f.natDegree g.natDegree w (a, b, r))).card →
      ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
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
  -- the cut, transported to `q₀`
  have hGcard : G.card = ((range A₀ ×ˢ (range B₀ ×ˢ range (w + 1))).filter
      (fun q => (R q.1 q.2.1).coeff q.2.2 ≠ 0 ∧
        expo k ℓ f.natDegree g.natDegree w q
          = expo k ℓ f.natDegree g.natDegree w q₀)).card := by
    rw [hGdef]
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    rw [hq₀E]
  have hcutq : ∀ i < G.card,
      ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y q₀ := by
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
    (fun p hp => hcol_of_maxE hf hg (hGmem p hp).1 hmax (hGmem p hp).2.2)
  -- `hz`, `hmaxE` from the double tower at `j = 0`
  have hzT := hzero_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (G := G) (w := w) (h := h) (k := k) (ℓ := ℓ)
    (m := f.natDegree) (n := g.natDegree) (by omega) hf hg hmax hG
  have hmaxET := hmaxE_of_tower (𝕜 := 𝕜) (R := R) (Ag := Ag) (Bg := 0) (A := widths A₀ w h)
    (B := fun _ => B₀) (c := w + h - 1) (E₀ := E₀) (h := h) (w := w) (by omega)
    (m := f.natDegree) (n := g.natDegree) (k := k) (ℓ := ℓ) hmax
  have hsub : ∀ i < G.card, G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) ⊆
      (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p
          = E₀ + i * (w + h - 1) * f.natDegree) := by
    intro i _ z hz
    obtain ⟨p, hpG, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
          Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
    · have hsh := expo_shift' k ℓ f.natDegree g.natDegree w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
      have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
          = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
      rw [hp2, hsh, (hGmem p hpG).2.2]
      simp
  have hz : ∀ i < G.card, ∀ p ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ f.natDegree g.natDegree w p = E₀ + i * (w + h - 1) * f.natDegree),
      p ∉ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2)) →
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 = 0 := by
    intro i _ p hp hnot
    rw [← image_shift_right_zero G i (w + h - 1)] at hnot
    refine hzT i 0 p ?_ hnot
    simpa using hp
  have hmaxE : ∀ i < G.card, ∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
      (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expo k ℓ f.natDegree g.natDegree w p ≤ E₀ + i * (w + h - 1) * f.natDegree := by
    intro i _ p hp hne
    have := hmaxET i 0 p (by simpa using hp) hne
    simpa using this
  have hwit : ∀ i < G.card,
      (∀ p ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p.1 p.2.1).coeff p.2.2 ≠ 0 →
          expo k ℓ f.natDegree g.natDegree w p ≠ E₀ + i * (w + h - 1) * f.natDegree) ∨
      (∃ p₀ ∈ range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1)),
        (iterFam R Ag w h (widths A₀ w h) i p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0 ∧
          expo k ℓ f.natDegree g.natDegree w p₀ = E₀ + i * (w + h - 1) * f.natDegree ∧
          0 < slack k ℓ f.natDegree g.natDegree w x y p₀) := by
    intro i hi
    by_cases hexi : ∃ p ∈ G, (iterFam R Ag w h (widths A₀ w h) i (p.1 + i * (w + h - 1))
        p.2.1).coeff p.2.2 ≠ 0
    · obtain ⟨p, hpG, hpne⟩ := hexi
      refine Or.inr ⟨(p.1 + i * (w + h - 1), p.2), ?_, hpne, ?_, ?_⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hAcol p hpG i),
          Finset.mem_product.2 ⟨Finset.mem_range.2 (hGB p hpG),
            Finset.mem_range.2 (show p.2.2 < w + 1 by have := (hGmem p hpG).1; omega)⟩⟩
      · have hsh := expo_shift' k ℓ f.natDegree g.natDegree w p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh, (hGmem p hpG).2.2]
        simp
      · have hsh := slack_shift' k ℓ f.natDegree g.natDegree w x y p.1 p.2.1 p.2.2 i 0 (w + h - 1)
        have hlev : slack k ℓ f.natDegree g.natDegree w x y p
            = slack k ℓ f.natDegree g.natDegree w x y q₀ :=
          slack_eq_of_level hf hg hxw hyw (hGmem p hpG).1 (hGmem q₀ hq₀G).1
            (by rw [(hGmem p hpG).2.2, (hGmem q₀ hq₀G).2.2])
        have hc := hcutq i hi
        have hp2 : ((p.1 + i * (w + h - 1), p.2) : ℕ × ℕ × ℕ)
            = (p.1 + i * (w + h - 1), (p.2.1 + 0 * (w + h - 1), p.2.2)) := by simp
        rw [hp2, hsh]
        have hpq : slack k ℓ f.natDegree g.natDegree w x y (p.1, p.2.1, p.2.2)
            = slack k ℓ f.natDegree g.natDegree w x y q₀ := hlev
        rw [hpq]
        push_cast at hc ⊢
        omega
    · refine Or.inl ?_
      intro q hqbox hqne hqE
      push_neg at hexi
      have hmemf : q ∈ (range (widths A₀ w h i) ×ˢ (range B₀ ×ˢ range (w + 1))).filter
          (fun p => expo k ℓ f.natDegree g.natDegree w p
            = E₀ + i * (w + h - 1) * f.natDegree) :=
        Finset.mem_filter.2 ⟨hqbox, hqE⟩
      by_cases hin : q ∈ G.image (fun p : ℕ × ℕ × ℕ => (p.1 + i * (w + h - 1), p.2))
      · obtain ⟨p, hpG, hpq⟩ := Finset.mem_image.mp hin
        rw [← hpq] at hqne
        exact hqne (hexi p hpG)
      · exact hqne (hz i hi q hmemf hin)
  have hinjG : ∀ p ∈ G, ∀ q ∈ G, (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := by
    rcases hAk with hAk | ⟨hAk, hmn⟩
    · exact hinj_of_expo (𝕜 := 𝕜) hAg hf hg (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
    · exact hinj_of_expo_two (𝕜 := 𝕜) hAg hf hg hmn
        (fun p hp => lt_of_lt_of_le (hGA p hp) hAk)
        (fun p hp => (hGmem p hp).2.2) (fun p hp => (hGmem p hp).1)
  refine absurd ?_ (hGmem q₀ hq₀G).2.1
  exact consequence_one_sub
    (E := fun i => E₀ + i * (w + h - 1) * f.natDegree) (s := G.card)
    hf hg hcA hcB (fun i => iterFam_succ R Ag w h (widths A₀ w h) i) (by omega)
    (iterFam_natDegree_le hR Ag h (widths A₀ w h)) hx hy hxw hyw hlone hT le_rfl
    (fun p hp => (hGmem p hp).1) hmaxcol hAcol hsub hz hmaxE hwit
    hinjG q₀ hq₀G

/-! ### §3.2: the layer index

§3.2 charges the `n`-th layer `c n` with `c = w + h - 1`, where the layers are listed by
decreasing `Z`.  What the group argument actually needs is only that the layers carry **some**
injective index and that a monomial on the layer indexed `n` has slack above `c n m`: a
least-slack group meets each layer at most once, so an injective index on it takes some value
`≥ card - 1`.  `exclusion_of_cond3_X_idx` is that packaging. -/

/-- An injective `ℕ`-valued function on a nonempty finset takes some value `≥ card - 1`, hence
some value `≥ i` for every `i < card`. -/
lemma exists_big_index {L : Finset (ℕ × ℕ × ℕ)} {idx : ℕ → ℕ → ℕ}
    (hnem : L.Nonempty)
    (hinj : ∀ p ∈ L, ∀ q ∈ L, idx p.2.2 p.2.1 = idx q.2.2 q.2.1 → p = q)
    {i : ℕ} (hi : i < L.card) : ∃ q ∈ L, i ≤ idx q.2.2 q.2.1 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub : L.image (fun q => idx q.2.2 q.2.1) ⊆ Finset.range i := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.2 (hcon q hq)
  have hcard : (L.image (fun q => idx q.2.2 q.2.1)).card = L.card :=
    Finset.card_image_of_injOn fun p hp q hq hpq =>
      hinj p (Finset.mem_coe.1 hp) q (Finset.mem_coe.1 hq) hpq
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at hle
  omega

/-- **`exclusion_of_cond3_X` with the cut charged through a layer index.**  `idx r b` is the
index of the layer `(r, b)`; it must be injective on the box, and every monomial of `R` on the
layer `(r, b)` must have slack above `idx r b * (w + h - 1) * deg f`.  This is §3.2's
"for a given slack each layer supplies at most one term, and among the terms of any least-slack
group the largest layer index is at least its size minus one". -/
theorem exclusion_of_cond3_X_idx [IsAlgClosed 𝕜] [DecidableEq 𝕜] (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (a, b, r)) :
    False := by
  classical
  refine exclusion_of_cond3_X w x y h hx hy hh hwh hxw hyw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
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
        have hwt := weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := w) hf hg
          (p := p) (q := q) (by omega) (by omega) hrr (hp5.trans hq5.symm)
        rw [hbb] at hwt
        have hm : (f.natDegree : ℤ) ≠ 0 := by
          have : (0 : ℤ) < f.natDegree := by exact_mod_cast hf
          omega
        have hfst : p.1 = q.1 := by
          have hmul : (p.1 : ℤ) * f.natDegree = (q.1 : ℤ) * f.natDegree := by linarith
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
  have hsl : slack k ℓ f.natDegree g.natDegree w x y q
      = slack k ℓ f.natDegree g.natDegree w x y (a, b, r) :=
    (expo_eq_iff_slack_eq hf hg hxw hyw (by omega) (by simpa using hr)).1 hq5
  calc ((i * (w + h - 1) * f.natDegree : ℕ) : ℤ)
      ≤ ((idx q.2.2 q.2.1 * (w + h - 1) * f.natDegree : ℕ) : ℤ) := by
        have := Nat.mul_le_mul_right (f.natDegree)
          (Nat.mul_le_mul_right (w + h - 1) hqi)
        exact_mod_cast this
    _ < slack k ℓ f.natDegree g.natDegree w x y q := hcq
    _ = _ := hsl

/-! ### Entry points that admit the top row `r = w`

`cond3_of_class_overflow_gen` and `cond3_of_class_overflow_521` ask `p.2.2 < w` and deliver a
family of degree `< w`.  §3.2 needs the layer `r = w`, whose `Z` is the largest of all, so the
column set has to reach the top coefficient.  These two are the same statements with `p.2.2 ≤ w`
and degree `≤ w`; nothing downstream of `Cond3` cares, since `cond3_gen_iff` and `cond3_521_iff`
carry no degree hypothesis. -/

/-- `cond3_of_class_overflow_gen` with the top row `r = w` allowed. -/
theorem cond3_of_class_overflow_gen_top (cA cB : 𝕜) {k ℓ A B u v w x y : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ w) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
      Cond3 R cA cB k ℓ A B w x y ∧
      (∀ a b r, (R a b).coeff r ≠ 0 → ∃ p ∈ Sset, a ≤ p.1 ∧ b ≤ p.2.1 ∧ r = p.2.2) := by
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
    obtain ⟨a', b', _, _, hle1, hle2, hne'⟩ := shift_support hne
    refine ⟨(a', b', r), ?_, hle1, hle2, rfl⟩
    by_contra hmem
    exact hne' (coeff_famOf_eq_zero Sset g hmem)

/-- `cond3_of_class_overflow_521` with the top row `r = 5` allowed. -/
theorem cond3_of_class_overflow_521_top (cA cB : 𝕜) {k ℓ A B u v : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A ∧ p.2.1 < B) (hr : ∀ p ∈ Sset, p.2.2 ≤ 5)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v + Hn k (u + (k - 1)) * Hn ℓ (v + (ℓ - 1))
        + Hn k (u + 1) * Hn ℓ v + Hn k u * Hn ℓ (v + 1) + Hn k u * Hn ℓ v < Sset.card) :
    ∃ R : ℕ → ℕ → 𝕜[X], (∀ a b, (R a b).natDegree ≤ 5) ∧ (∃ a < A, ∃ b < B, R a b ≠ 0) ∧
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
    have := natDegree_famOf_lt (w := 6) (by norm_num) Sset g
      (fun q hq => by have := hr q hq; omega) a' b'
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

/-! ### §3.2's exclusion statements

The two wrappers below are §3.2's working form: a parity class with more columns than the class
has equations, where the columns are laid out in layers `(r, b)` carrying an injective index and
every column of the layer `(r, b)` has slack above `idx r b * c * deg f`.  Unlike `no_relation_gen`
these do **not** cut in the `Y` direction, because at §3.2's parameters `(k ≫ ℓ)` one step of the
`Y` tower already costs more than the whole slack.  Hypothesis `hcut` is stated on the down-set of
`Sset`, which is where the overflow family's support lives. -/

/-- **§3.2 at `w = x + y + 1` (so `h = 1`, `c = w`), `X` direction only.** -/
theorem no_relation_X_gen [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hrw : ∀ p ∈ Sset, p.2.2 ≤ w)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcut : ∀ p ∈ Sset, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_gen_top cA cB hA₀ hB₀ hx hy hw Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx w x y 1 hx hy le_rfl (by omega) (by omega) (by omega)
    hf hg hcA hcB hAg hlone hA₀ hB₀ hAk hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  simp only [Nat.add_sub_cancel]
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ f.natDegree g.natDegree w x y (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

/-- **§3.2 at `(w, x, y) = (5, 2, 1)` (so `h = 2`, `c = 6`), `X` direction only.** -/
theorem no_relation_X_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ u v : ℕ} (hA₀ : 2 ≤ A₀) (hB₀ : 2 ≤ B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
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
      ((idx p.2.2 b * 6 * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree 5 2 1 (p.1, b, p.2.2)) :
    False := by
  classical
  obtain ⟨R, hRdeg, hRne, hT0, hsupp⟩ :=
    cond3_of_class_overflow_521_top cA cB hA₀ hB₀ Sset hbox hrw hu hv hcard
  have hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  refine exclusion_of_cond3_X_idx 5 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf hg hcA hcB hAg hlone (by omega) (by omega) hAk
    hRdeg hRne hT0 hRbox hidxinj ?_
  intro a b r hr hne
  norm_num
  obtain ⟨p, hpS, h1, h2, h3⟩ := hsupp a b r hne
  have hs := slack_anti k ℓ f.natDegree g.natDegree 5 2 1 (r := r) h1 (le_refl b)
  have hc := hcut p hpS b h2
  rw [← h3] at hc
  exact lt_of_lt_of_le hc hs

/-! ### Counting the columns of a layer

A layer `(r, b)` carries the Taylor orders `a` with `a * m < Q`, where
`Q = slack (0, b, r) - c * idx r b * m`.  There are `⌈Q / m⌉` of them; of a fixed parity `e`
there are `⌈(⌈Q/m⌉ - e)/2⌉`, and the two parities together give all of them. -/

/-- `⌈Q / m⌉`, as a natural number, with `0` for `Q ≤ 0`. -/
def layerCnt (m : ℕ) (Q : ℤ) : ℕ := (Q.toNat + m - 1) / m

/-- The orders of one parity `e ∈ {0, 1}` among the first `layerCnt m Q` naturals. -/
def layerCntPar (m : ℕ) (Q : ℤ) (e : ℕ) : ℕ := (layerCnt m Q + 1 - e) / 2

lemma layerCnt_mul_ge {m : ℕ} (hm : 0 < m) (Q : ℤ) : Q ≤ (layerCnt m Q : ℤ) * m := by
  by_cases hQ : Q ≤ 0
  · exact hQ.trans (by positivity)
  · have hd := Nat.div_add_mod (Q.toNat + m - 1) m
    have hr := Nat.mod_lt (Q.toNat + m - 1) hm
    have hmul : Q.toNat ≤ m * layerCnt m Q := by
      simp only [layerCnt]; omega
    have : Q.toNat ≤ layerCnt m Q * m := by rw [Nat.mul_comm] at hmul; exact hmul
    have hc : (Q.toNat : ℤ) ≤ ((layerCnt m Q * m : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at hc
    omega

lemma lt_layerCnt_mul {m a : ℕ} (hm : 0 < m) {Q : ℤ} (ha : a < layerCnt m Q) :
    (a : ℤ) * m < Q := by
  have hle : (a + 1) * m ≤ layerCnt m Q * m := Nat.mul_le_mul_right m ha
  have hdm : layerCnt m Q * m ≤ Q.toNat + m - 1 := by
    simpa [layerCnt] using Nat.div_mul_le_self (Q.toNat + m - 1) m
  rw [add_mul, one_mul] at hle
  have hQpos : 0 < Q.toNat := by
    rcases Nat.eq_zero_or_pos Q.toNat with h | h
    · simp only [layerCnt, h] at ha; omega
    · exact h
  have hnat : a * m < Q.toNat := by omega
  have : ((a * m : ℕ) : ℤ) < (Q.toNat : ℤ) := by exact_mod_cast hnat
  push_cast at this
  omega

lemma layerCntPar_add (m : ℕ) (Q : ℤ) :
    layerCntPar m Q 0 + layerCntPar m Q 1 = layerCnt m Q := by
  simp only [layerCntPar]; omega

lemma lt_of_lt_layerCntPar {m t e : ℕ} (he : e ≤ 1) {Q : ℤ} (ht : t < layerCntPar m Q e) :
    2 * t + e < layerCnt m Q := by
  simp only [layerCntPar] at ht; omega

/-! ### §3.2's column set

`colsOf` is the set of columns the construction keeps: on each chosen layer `(r, b)` every Taylor
order `a` of the parity that the class `u` forces, with slack above the layer's charge. -/

/-- `m` times the slack of `(0, b, r)` less the layer's charge `c * idx r b * m`. -/
def layerQ (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (q : ℕ × ℕ) : ℤ :=
  slack k ℓ m n w x y (0, q.2, q.1) - (c * idx q.1 q.2 * m : ℕ)

/-- The parity of `a` that the first class `u` forces on the row `r`. -/
def parA (k u r : ℕ) : ℕ := (u + (k - 1) * r) % 2

lemma parA_le_one (k u r : ℕ) : parA k u r ≤ 1 := by
  simp only [parA]; omega

/-- §3.2's columns in the class with first parity `u`. -/
def colsOf (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) (u : ℕ) :
    Finset (ℕ × ℕ × ℕ) :=
  S.biUnion fun q =>
    (Finset.range (layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1))).image
      fun t => (2 * t + parA k u q.1, q.2, q.1)

lemma mem_colsOf {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} :
    p ∈ colsOf k ℓ m n w x y c idx S u ↔
      ∃ q ∈ S, ∃ t < layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1),
        p = (2 * t + parA k u q.1, q.2, q.1) := by
  classical
  simp only [colsOf, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨q, hq, t, ht, rfl⟩; exact ⟨q, hq, t, ht, rfl⟩
  · rintro ⟨q, hq, t, ht, rfl⟩; exact ⟨q, hq, t, ht, rfl⟩

lemma colsOf_card (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) (u : ℕ) :
    (colsOf k ℓ m n w x y c idx S u).card
      = ∑ q ∈ S, layerCntPar m (layerQ k ℓ m n w x y c idx q) (parA k u q.1) := by
  classical
  rw [colsOf, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hinj : Function.Injective (fun t : ℕ => (2 * t + parA k u q.1, q.2, q.1)) := by
      intro t t' h
      simp only [Prod.mk.injEq] at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro q hq q' hq' hne
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_range]
    rintro p ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
    refine absurd ?_ hne
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2.symm heq.2.1.symm

/-- The two first parities together keep every order of every chosen layer. -/
lemma colsOf_card_add (k ℓ m n w x y c : ℕ) (idx : ℕ → ℕ → ℕ) (S : Finset (ℕ × ℕ)) :
    (colsOf k ℓ m n w x y c idx S 0).card + (colsOf k ℓ m n w x y c idx S 1).card
      = ∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y c idx q) := by
  rw [colsOf_card, colsOf_card, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h0 : parA k 0 q.1 = 0 ∧ parA k 1 q.1 = 1 ∨ parA k 0 q.1 = 1 ∧ parA k 1 q.1 = 0 := by
    simp only [parA]; omega
  rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
  · exact layerCntPar_add m _
  · rw [Nat.add_comm]; exact layerCntPar_add m _

/-- Every column of a layer has slack above that layer's charge: this is the selection rule. -/
lemma colsOf_cut {k ℓ m n w x y c : ℕ} (hm : 0 < m) {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {u : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) :
    ((c * idx p.2.2 p.2.1 * m : ℕ) : ℤ) < slack k ℓ m n w x y p := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  have h1 : 2 * t + parA k u q.1 < layerCnt m (layerQ k ℓ m n w x y c idx q) :=
    lt_of_lt_layerCntPar (parA_le_one k u q.1) ht
  have h2 := lt_layerCnt_mul (m := m) (a := 2 * t + parA k u q.1) hm h1
  simp only [layerQ] at h2
  simp only [slack] at h2 ⊢
  push_cast at h2 ⊢
  linarith

/-- The columns live on the chosen layers. -/
lemma colsOf_layer {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) : (p.2.2, p.2.1) ∈ S := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  simpa using hq

/-- The first parity of a column is the one the class prescribes. -/
lemma colsOf_par {k ℓ m n w x y c : ℕ} {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)} {u : ℕ}
    {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u) :
    (p.1 + (k - 1) * p.2.2) % 2 = u % 2 := by
  obtain ⟨q, hq, t, ht, rfl⟩ := mem_colsOf.1 hp
  simp only [parA]
  omega

/-- **§3.2's exclusion from the two parity classes together.**  The columns of the two first
parities together number `∑ layerCnt`, and the two classes' equation bounds together number
`k * H_ℓ(v)`; so if the first beats the second, one of the two classes overflows. -/
theorem no_relation_X_cols [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    (w x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hw : x + y + 1 = w)
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag : ℕ}
    (hAg : Ag + 1 = k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    {A₀ B₀ v : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ f.natDegree < g.natDegree))
    (S : Finset (ℕ × ℕ)) (idx : ℕ → ℕ → ℕ)
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hSr : ∀ q ∈ S, q.1 ≤ w) (hSb : ∀ q ∈ S, q.2 < B₀)
    (hSv : ∀ q ∈ S, (q.2 + (ℓ - 1) * q.1) % 2 = v % 2)
    (hA : ∀ u, ∀ p ∈ colsOf k ℓ f.natDegree g.natDegree w x y w idx S u, p.1 < A₀)
    (hcut : ∀ u, ∀ p ∈ colsOf k ℓ f.natDegree g.natDegree w x y w idx S u, ∀ b ≤ p.2.1,
      ((idx p.2.2 b * w * f.natDegree : ℕ) : ℤ)
        < slack k ℓ f.natDegree g.natDegree w x y (p.1, b, p.2.2))
    (hcount : k * Hn ℓ v
      < ∑ q ∈ S, layerCnt f.natDegree (layerQ k ℓ f.natDegree g.natDegree w x y w idx q)) :
    False := by
  classical
  have hsum := colsOf_card_add k ℓ f.natDegree g.natDegree w x y w idx S
  have hH := Hn_add k
  have hpig : Hn k 0 * Hn ℓ v < (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0).card ∨
      Hn k 1 * Hn ℓ v < (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hle : (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0).card
        + (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1).card
        ≤ Hn k 0 * Hn ℓ v + Hn k 1 * Hn ℓ v := by omega
    rw [← add_mul, hH] at hle
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_gen w x y hx hy hw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
      (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 0)
  · exact no_relation_X_gen w x y hx hy hw hf hg hcA hcB hAg hlone hA₀ hB₀ hAk
      (colsOf k ℓ f.natDegree g.natDegree w x y w idx S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => hSv _ (colsOf_layer hp))
      hcard hidxinj (hcut 1)

/-- The columns of the chosen layers, counted with multiplicity `m`, are at least the layers'
slacks. -/
lemma sum_layerQ_le {m : ℕ} (hm : 0 < m) (k ℓ n w x y c : ℕ) (idx : ℕ → ℕ → ℕ)
    (S : Finset (ℕ × ℕ)) :
    ∑ q ∈ S, layerQ k ℓ m n w x y c idx q
      ≤ ((∑ q ∈ S, layerCnt m (layerQ k ℓ m n w x y c idx q) : ℕ) : ℤ) * m := by
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ => layerCnt_mul_ge hm _

/-- A layer whose slack is at most `K * m` keeps at most `K` orders. -/
lemma layerCnt_le {m : ℕ} (hm : 0 < m) {Q : ℤ} {K : ℕ} (hQ : Q ≤ ((K * m : ℕ) : ℤ)) :
    layerCnt m Q ≤ K := by
  have h1 : Q.toNat ≤ K * m := by omega
  have hKm : (K + 1) * m = K * m + m := by ring
  have h2 : Q.toNat + m - 1 < (K + 1) * m := by omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm).2 h2)

/-- The down-set form of the cut: a column's slack also beats the charge of every lower `b` in the
same row, once the index jump is paid for by the extra `n`. -/
lemma colsOf_cut_down {k ℓ m n w x y c : ℕ} (hm : 0 < m) {idx : ℕ → ℕ → ℕ} {S : Finset (ℕ × ℕ)}
    {u : ℕ} {p : ℕ × ℕ × ℕ} (hp : p ∈ colsOf k ℓ m n w x y c idx S u)
    (hfill : ∀ b ≤ p.2.1, ((c * idx p.2.2 b * m : ℕ) : ℤ)
      ≤ ((c * idx p.2.2 p.2.1 * m : ℕ) : ℤ) + (n : ℤ) * ((p.2.1 : ℤ) - b)) :
    ∀ b ≤ p.2.1, ((c * idx p.2.2 b * m : ℕ) : ℤ) < slack k ℓ m n w x y (p.1, b, p.2.2) := by
  intro b hb
  have hc := colsOf_cut hm hp
  have hs : slack k ℓ m n w x y (p.1, b, p.2.2)
      = slack k ℓ m n w x y p + (n : ℤ) * ((p.2.1 : ℤ) - b) := by
    simp only [slack]
    push_cast
    ring
  have hf' := hfill b hb
  rw [hs]
  linarith

/-! ### The two layer sets for `ℓ = 4` -/

/-- The six layers that exclude `ℓ = 4` when `g` is much longer than `f`. -/
def S4D : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (4, 2)}

/-- The five layers that exclude `ℓ = 4` when `g` is not much longer than `f`. -/
def S4E : Finset (ℕ × ℕ) := {(0, 0), (2, 0), (3, 1), (4, 0), (4, 2)}

/-- The layer order for `S4D`: the chosen layers first, then the fill-ins of their down-sets. -/
def idx4D : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 2, 0 => 1 | 4, 0 => 2 | 1, 1 => 3 | 3, 1 => 4 | 4, 2 => 5
  | 1, 0 => 6 | 3, 0 => 7 | 4, 1 => 8
  | r, b => 9 + 3 * r + b

/-- The layer order for `S4E`. -/
def idx4E : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 2, 0 => 1 | 4, 0 => 2 | 3, 1 => 3 | 4, 2 => 4
  | 3, 0 => 5 | 4, 1 => 6
  | r, b => 7 + 3 * r + b

lemma sum_S4D (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S4D, F q = F (0, 0) + F (1, 1) + F (2, 0) + F (3, 1) + F (4, 0) + F (4, 2) := by
  simp only [S4D]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sum_S4E (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S4E, F q = F (0, 0) + F (2, 0) + F (3, 1) + F (4, 0) + F (4, 2) := by
  simp only [S4E]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma idx4D_inj' : ∀ r ∈ Finset.range 5, ∀ b ∈ Finset.range 3, ∀ r' ∈ Finset.range 5,
    ∀ b' ∈ Finset.range 3, idx4D r b = idx4D r' b' → r = r' ∧ b = b' := by decide

lemma idx4E_inj' : ∀ r ∈ Finset.range 5, ∀ b ∈ Finset.range 3, ∀ r' ∈ Finset.range 5,
    ∀ b' ∈ Finset.range 3, idx4E r b = idx4E r' b' → r = r' ∧ b = b' := by decide

lemma idx4D_inj : ∀ r ≤ 4, ∀ b < 3, ∀ r' ≤ 4, ∀ b' < 3,
    idx4D r b = idx4D r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx4D_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

lemma idx4E_inj : ∀ r ≤ 4, ∀ b < 3, ∀ r' ≤ 4, ∀ b' < 3,
    idx4E r b = idx4E r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx4E_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

@[simp] lemma idx4D_00 : idx4D 0 0 = 0 := rfl
@[simp] lemma idx4D_20 : idx4D 2 0 = 1 := rfl
@[simp] lemma idx4D_40 : idx4D 4 0 = 2 := rfl
@[simp] lemma idx4D_11 : idx4D 1 1 = 3 := rfl
@[simp] lemma idx4D_31 : idx4D 3 1 = 4 := rfl
@[simp] lemma idx4D_42 : idx4D 4 2 = 5 := rfl
@[simp] lemma idx4D_10 : idx4D 1 0 = 6 := rfl
@[simp] lemma idx4D_30 : idx4D 3 0 = 7 := rfl
@[simp] lemma idx4D_41 : idx4D 4 1 = 8 := rfl

@[simp] lemma idx4E_00 : idx4E 0 0 = 0 := rfl
@[simp] lemma idx4E_20 : idx4E 2 0 = 1 := rfl
@[simp] lemma idx4E_40 : idx4E 4 0 = 2 := rfl
@[simp] lemma idx4E_31 : idx4E 3 1 = 3 := rfl
@[simp] lemma idx4E_42 : idx4E 4 2 = 4 := rfl
@[simp] lemma idx4E_30 : idx4E 3 0 = 5 := rfl
@[simp] lemma idx4E_41 : idx4E 4 1 = 6 := rfl

/-- The fill-ins of `S4D`'s down-set are paid for by the extra `n` as soon as `n ≥ 12 m`. -/
lemma fill_S4D {m n : ℕ} (hmn : 12 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S4D) :
    ∀ b ≤ b₀, ((4 * idx4D r b * m : ℕ) : ℤ)
      ≤ ((4 * idx4D r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S4D, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42, idx4D_10, idx4D_30,
      idx4D_41] <;> push_cast <;> linarith

/-- The same for `S4E`, which needs only `n ≥ 8 m`. -/
lemma fill_S4E {m n : ℕ} (hmn : 8 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S4E) :
    ∀ b ≤ b₀, ((4 * idx4E r b * m : ℕ) : ℤ)
      ≤ ((4 * idx4E r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S4E, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42, idx4E_30, idx4E_41] <;>
    push_cast <;> linarith

/-- Under condition (1) every chosen layer of `S4D` holds fewer than `k` orders. -/
lemma layerQ_S4D_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    ∀ q ∈ S4D, layerQ k 4 m n 4 2 1 4 idx4D q ≤ ((k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S4D, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

/-- The same for `S4E`. -/
lemma layerQ_S4E_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    ∀ q ∈ S4E, layerQ k 4 m n 4 2 1 4 idx4E q ≤ ((k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S4E, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

/-- **§3.2 for `ℓ = 4`, the branch where `g` is much longer than `f`** (`n > 37 m`): the six
layers of `S4D` carry more columns than the two classes' equations can kill. -/
theorem excluded_32_four_D [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree)
    (h37 : 37 * (f.natDegree : ℤ) < g.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hkm : (0 : ℤ) ≤ (k : ℤ) * f.natDegree := by positivity
  have hQ := layerQ_S4D_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg
    hlone (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4D idx4D idx4D_inj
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
    have h12 : 12 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4D h12 hlay) b hb
    have heq : idx4D p.2.2 b * 4 * f.natDegree = 4 * idx4D p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · -- the columns outnumber the equations
    have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := f.natDegree) hm k 4 g.natDegree 4 2 1 4 idx4D S4D
    have hgt : ((k * 2 * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S4D, layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q := by
      rw [sum_S4D]
      simp only [layerQ, slack, idx4D_00, idx4D_20, idx4D_40, idx4D_11, idx4D_31, idx4D_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S4D, layerCnt f.natDegree
            (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4D, layerCnt f.natDegree
        (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4D q) := by exact_mod_cast hlt
    omega

/-- **§3.2 for `ℓ = 4`, the branch where `g` is not much longer than `f`** (`n ≤ 37 m`, so
`k ≥ 128` bites): the five layers of `S4E`. -/
theorem excluded_32_four_E [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree)
    (h37 : (g.natDegree : ℤ) ≤ 37 * f.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hk128 : (128 : ℤ) * f.natDegree ≤ (k : ℤ) * f.natDegree :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hQ := layerQ_S4E_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols 4 2 1 (by norm_num) (by norm_num) (by norm_num) hf hg hcA hcB hAg
    hlone (A₀ := k) (B₀ := 3) (v := 0) (by omega) (by norm_num) (Or.inl le_rfl) S4E idx4E idx4E_inj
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
    have h8 : 8 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
    have hcd := colsOf_cut_down hm hp (fill_S4E h8 hlay) b hb
    have heq : idx4E p.2.2 b * 4 * f.natDegree = 4 * idx4E p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hHn : Hn 4 0 = 2 := rfl
    rw [hHn]
    have hle := sum_layerQ_le (m := f.natDegree) hm k 4 g.natDegree 4 2 1 4 idx4E S4E
    have hgt : ((k * 2 * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S4E, layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q := by
      rw [sum_S4E]
      simp only [layerQ, slack, idx4E_00, idx4E_20, idx4E_40, idx4E_31, idx4E_42]
      push_cast
      linarith
    have hmul : ((k * 2 : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S4E, layerCnt f.natDegree
            (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    have hcast : k * 2 < ∑ q ∈ S4E, layerCnt f.natDegree
        (layerQ k 4 f.natDegree g.natDegree 4 2 1 4 idx4E q) := by exact_mod_cast hlt
    omega

/-- **§3.2's large-`k` table for `ℓ = 4`:** no relation for any `k ≥ 128` in the cone (1). -/
theorem excluded_32_four [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 4) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 4 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 4 * g.natDegree)
    (hρH : 3 * (g.natDegree : ℤ) < k * f.natDegree) :
    False := by
  by_cases h : 37 * (f.natDegree : ℤ) < g.natDegree
  · exact excluded_32_four_D hf hg hcA hcB hAg (by omega) hlone hρL hρH h
  · exact excluded_32_four_E hf hg hcA hcB hAg hk hlone hρL hρH (by linarith)

/-! ### The two layer sets for `ℓ = 3`

`ℓ = 3` is the one range of §3.2's table that the three `h = 1` parameter sets cannot reach: its
layers only fill up at `(w, x, y) = (5, 2, 1)`, where the slack at `a = b = 0` runs to `2k`.  That
is what `hinj_of_expo_two` is for. -/

/-- The ten layers that exclude `ℓ = 3` when `g` is much longer than `f`. -/
def S5A : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2), (5, 0), (5, 2)}

/-- The eleven layers that exclude `ℓ = 3` otherwise: `S5A` with the last layer of the top row. -/
def S5B : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2), (5, 0), (5, 2), (5, 4)}

/-- The layer order for `ℓ = 3`: the `b = 0` column first, then `b = 2`, then `(5, 4)`, then the
fill-ins of the down-sets.  The `b = 2` layers sit just below the fill-ins so that each jump is
short. -/
def idx5 : ℕ → ℕ → ℕ := fun r b =>
  match r, b with
  | 0, 0 => 0 | 1, 0 => 1 | 2, 0 => 2 | 3, 0 => 3 | 4, 0 => 4 | 5, 0 => 5
  | 2, 2 => 6 | 3, 2 => 7 | 4, 2 => 8 | 5, 2 => 9 | 5, 4 => 10
  | 2, 1 => 11 | 3, 1 => 12 | 4, 1 => 13 | 5, 1 => 14 | 5, 3 => 15
  | r, b => 16 + 5 * r + b

@[simp] lemma idx5_00 : idx5 0 0 = 0 := rfl
@[simp] lemma idx5_10 : idx5 1 0 = 1 := rfl
@[simp] lemma idx5_20 : idx5 2 0 = 2 := rfl
@[simp] lemma idx5_30 : idx5 3 0 = 3 := rfl
@[simp] lemma idx5_40 : idx5 4 0 = 4 := rfl
@[simp] lemma idx5_50 : idx5 5 0 = 5 := rfl
@[simp] lemma idx5_22 : idx5 2 2 = 6 := rfl
@[simp] lemma idx5_32 : idx5 3 2 = 7 := rfl
@[simp] lemma idx5_42 : idx5 4 2 = 8 := rfl
@[simp] lemma idx5_52 : idx5 5 2 = 9 := rfl
@[simp] lemma idx5_54 : idx5 5 4 = 10 := rfl
@[simp] lemma idx5_21 : idx5 2 1 = 11 := rfl
@[simp] lemma idx5_31 : idx5 3 1 = 12 := rfl
@[simp] lemma idx5_41 : idx5 4 1 = 13 := rfl
@[simp] lemma idx5_51 : idx5 5 1 = 14 := rfl
@[simp] lemma idx5_53 : idx5 5 3 = 15 := rfl

lemma idx5_inj' : ∀ r ∈ Finset.range 6, ∀ b ∈ Finset.range 5, ∀ r' ∈ Finset.range 6,
    ∀ b' ∈ Finset.range 5, idx5 r b = idx5 r' b' → r = r' ∧ b = b' := by decide

lemma idx5_inj : ∀ r ≤ 5, ∀ b < 5, ∀ r' ≤ 5, ∀ b' < 5,
    idx5 r b = idx5 r' b' → r = r' ∧ b = b' := fun r hr b hb r' hr' b' hb' h =>
  idx5_inj' r (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 hb) r'
    (Finset.mem_range.2 (by omega)) b' (Finset.mem_range.2 hb') h

lemma sum_S5A (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S5A, F q = F (0, 0) + F (1, 0) + F (2, 0) + F (2, 2) + F (3, 0) + F (3, 2)
      + F (4, 0) + F (4, 2) + F (5, 0) + F (5, 2) := by
  simp only [S5A]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

lemma sum_S5B (F : ℕ × ℕ → ℤ) :
    ∑ q ∈ S5B, F q = F (0, 0) + F (1, 0) + F (2, 0) + F (2, 2) + F (3, 0) + F (3, 2)
      + F (4, 0) + F (4, 2) + F (5, 0) + F (5, 2) + F (5, 4) := by
  simp only [S5B]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The fill-ins of the `ℓ = 3` down-sets are paid for as soon as `n ≥ 30 m`. -/
lemma fill_S5B {m n : ℕ} (hmn : 30 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S5B) :
    ∀ b ≤ b₀, ((6 * idx5 r b * m : ℕ) : ℤ)
      ≤ ((6 * idx5 r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro b hb <;> interval_cases b <;>
    simp only [idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22, idx5_32, idx5_42,
      idx5_52, idx5_54, idx5_21, idx5_31, idx5_41, idx5_51, idx5_53] <;>
    push_cast <;> linarith

lemma fill_S5A {m n : ℕ} (hmn : 30 * (m : ℤ) ≤ n) {r b₀ : ℕ} (hq : (r, b₀) ∈ S5A) :
    ∀ b ≤ b₀, ((6 * idx5 r b * m : ℕ) : ℤ)
      ≤ ((6 * idx5 r b₀ * m : ℕ) : ℤ) + (n : ℤ) * ((b₀ : ℤ) - b) := by
  refine fill_S5B hmn ?_
  simp only [S5A, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Under condition (1) with `k ≥ 197` every `ℓ = 3` layer holds fewer than `2k` orders. -/
lemma layerQ_S5B_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    ∀ q ∈ S5B, layerQ k 3 m n 5 2 1 6 idx5 q ≤ ((2 * k * m : ℕ) : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hkm : (0 : ℤ) ≤ (k : ℤ) * m := by positivity
  intro q hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
      idx5_32, idx5_42, idx5_52, idx5_54] <;>
    push_cast <;> nlinarith [hρL, hρH, hm', hkm]

lemma layerQ_S5A_le {k m n : ℕ} (hm : 1 ≤ m) (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    ∀ q ∈ S5A, layerQ k 3 m n 5 2 1 6 idx5 q ≤ ((2 * k * m : ℕ) : ℤ) := by
  intro q hq
  refine layerQ_S5B_le hm hρL hρH q ?_
  simp only [S5A, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [S5B, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The five equation counts of the `(5, 2, 1)` class with first parity `u`, at `ℓ = 3`, `v = 0`. -/
def bnd521 (k u : ℕ) : ℕ :=
  Hn k u * Hn 3 0 + Hn k (u + (k - 1)) * Hn 3 (0 + (3 - 1)) + Hn k (u + 1) * Hn 3 0
    + Hn k u * Hn 3 (0 + 1) + Hn k u * Hn 3 0

/-- Over the two first parities the `(5, 2, 1)` bound comes to `9k`. -/
lemma bnd521_add {k : ℕ} (hk : 1 ≤ k) : bnd521 k 0 + bnd521 k 1 = 9 * k := by
  have e0 : Hn 3 0 = 2 := rfl
  have e1 : Hn 3 1 = 1 := rfl
  have e2 : Hn 3 2 = 2 := rfl
  simp only [bnd521]
  norm_num only [e0, e1, e2]
  simp only [Hn]
  omega

/-- **§3.2's exclusion for `ℓ = 3` from the two parity classes together.** -/
theorem no_relation_X_cols_521 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hmn : f.natDegree < g.natDegree)
    (S : Finset (ℕ × ℕ))
    (hSr : ∀ q ∈ S, q.1 ≤ 5) (hSb : ∀ q ∈ S, q.2 < 5) (hSv : ∀ q ∈ S, q.2 % 2 = 0)
    (hA : ∀ u, ∀ p ∈ colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S u, p.1 < 2 * k)
    (hcut : ∀ u, ∀ p ∈ colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S u, ∀ b ≤ p.2.1,
      ((idx5 p.2.2 b * 6 * f.natDegree : ℕ) : ℤ)
        < slack k 3 f.natDegree g.natDegree 5 2 1 (p.1, b, p.2.2))
    (hcount : 9 * k
      < ∑ q ∈ S, layerCnt f.natDegree (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q)) :
    False := by
  classical
  have hsum := colsOf_card_add k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S
  have hbs := bnd521_add (k := k) hk
  have hpig : bnd521 k 0 < (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 0).card ∨
      bnd521 k 1 < (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 1).card := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h0, h1⟩ := hcon
    omega
  rcases hpig with hcard | hcard
  · exact no_relation_X_521 hf hg hcA hcB hAg hlone (A₀ := 2 * k) (B₀ := 5) (u := 0) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 0)
      (fun p hp => ⟨hA 0 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 0)
  · exact no_relation_X_521 hf hg hcA hcB hAg hlone (A₀ := 2 * k) (B₀ := 5) (u := 1) (v := 0)
      (by omega) (by norm_num) (Or.inr ⟨le_rfl, hmn⟩)
      (colsOf k 3 f.natDegree g.natDegree 5 2 1 6 idx5 S 1)
      (fun p hp => ⟨hA 1 p hp, hSb _ (colsOf_layer hp)⟩)
      (fun p hp => hSr _ (colsOf_layer hp))
      (fun p hp => colsOf_par hp)
      (fun p hp => by have h := hSv _ (colsOf_layer hp); simp only at h ⊢; omega)
      (by simpa only [bnd521] using hcard) idx5_inj (hcut 1)

/-- **§3.2 for `ℓ = 3`, the branch where `g` is much longer than `f`** (`4 n > 299 m`). -/
theorem excluded_32_three_A [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 1 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree)
    (h299 : 299 * (f.natDegree : ℤ) < 4 * g.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have h30 : 30 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
  have hmn : f.natDegree < g.natDegree := by
    have : (f.natDegree : ℤ) < g.natDegree := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5A_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols_521 hf hg hcA hcB hAg hk hlone hmn S5A (by decide) (by decide)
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
    have heq : idx5 p.2.2 b * 6 * f.natDegree = 6 * idx5 p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := f.natDegree) hm k 3 g.natDegree 5 2 1 6 idx5 S5A
    have hgt : ((9 * k * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S5A, layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q := by
      rw [sum_S5A]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S5A, layerCnt f.natDegree
            (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

/-- **§3.2 for `ℓ = 3`, the branch where `g` is not much longer than `f`** (`4 n ≤ 299 m`, so
`k ≥ 197` bites): the eleven layers of `S5B`. -/
theorem excluded_32_three_B [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree)
    (h299 : 4 * (g.natDegree : ℤ) ≤ 299 * f.natDegree) :
    False := by
  classical
  have hm : 0 < f.natDegree := hf
  have hm' : (1 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
  have hn' : (1 : ℤ) ≤ (g.natDegree : ℤ) := by exact_mod_cast hg
  have hk197 : (197 : ℤ) * f.natDegree ≤ (k : ℤ) * f.natDegree :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have h30 : 30 * (f.natDegree : ℤ) ≤ g.natDegree := by linarith
  have hmn : f.natDegree < g.natDegree := by
    have : (f.natDegree : ℤ) < g.natDegree := by linarith
    exact_mod_cast this
  have hQ := layerQ_S5B_le (k := k) (n := g.natDegree) hf hρL hρH
  refine no_relation_X_cols_521 hf hg hcA hcB hAg (by omega) hlone hmn S5B (by decide) (by decide)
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
    have heq : idx5 p.2.2 b * 6 * f.natDegree = 6 * idx5 p.2.2 b * f.natDegree := by ring
    rw [heq]
    exact hcd
  · have hle := sum_layerQ_le (m := f.natDegree) hm k 3 g.natDegree 5 2 1 6 idx5 S5B
    have hgt : ((9 * k * f.natDegree : ℕ) : ℤ)
        < ∑ q ∈ S5B, layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q := by
      rw [sum_S5B]
      simp only [layerQ, slack, idx5_00, idx5_10, idx5_20, idx5_30, idx5_40, idx5_50, idx5_22,
        idx5_32, idx5_42, idx5_52, idx5_54]
      push_cast
      linarith
    have hmul : ((9 * k : ℕ) : ℤ) * f.natDegree
        < ((∑ q ∈ S5B, layerCnt f.natDegree
            (layerQ k 3 f.natDegree g.natDegree 5 2 1 6 idx5 q) : ℕ) : ℤ) * f.natDegree := by
      push_cast at hgt hle ⊢
      linarith
    have hmz : (0 : ℤ) ≤ (f.natDegree : ℤ) := by positivity
    have hlt := lt_of_mul_lt_mul_right hmul hmz
    exact_mod_cast hlt

/-- **§3.2's large-`k` table for `ℓ = 3`:** no relation for any `k ≥ 197` in the cone (1). -/
theorem excluded_32_three [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) f k ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) g 3) ∨
      (τ ∈ marksP (fun n : ℕ => (n : 𝕜)) g 3 ∧
        τ ∉ marksP (fun n : ℕ => (n : 𝕜)) f k) → τ = tstar)
    (hρL : ((k : ℤ) - 1) * f.natDegree ≤ 3 * g.natDegree)
    (hρH : 2 * (g.natDegree : ℤ) < k * f.natDegree) :
    False := by
  by_cases h : 299 * (f.natDegree : ℤ) < 4 * g.natDegree
  · exact excluded_32_three_A hf hg hcA hcB hAg (by omega) hlone hρL hρH h
  · exact excluded_32_three_B hf hg hcA hcB hAg hk hlone hρL hρH (by linarith)

end JSP773.DSec1
