import JSP773.TraceIdentity

/-!
# Power separation §2 (Peilin): equal degrees force an affine relation

Grids are `{0, …, n-1}`. A level `i` of `f` is *matched* if every point over it maps by `g` into
the other grid.
-/

noncomputable section

namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

/-- `z` lies in the grid `{0, …, n-1}`. -/
def inG (n : ℕ) (z : k) : Prop := ∃ i < n, z = (i : k)

/-- Sum of grid values over a multiset. -/
lemma grid_sum (n : ℕ) (s : Multiset k) (φ : k → k) (hs : ∀ t ∈ s, inG n (φ t)) :
    ∃ N : ℕ, (s.map φ).sum = N ∧ N ≤ Multiset.card s * (n - 1) ∧
      (N = 0 → ∀ t ∈ s, φ t = 0) ∧
      (N = Multiset.card s * (n - 1) → ∀ t ∈ s, φ t = ((n - 1 : ℕ) : k)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons t s ih =>
    obtain ⟨N, hN, hle, h0, hmax⟩ := ih fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    obtain ⟨i, hi, hti⟩ := hs t (Multiset.mem_cons_self _ _)
    refine ⟨i + N, by simp [hN, hti], ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, Nat.succ_mul]; omega
    · intro h u hu
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · rw [hti]; simp; omega
      · exact h0 (by omega) u hu
    · intro h u hu
      rw [Multiset.card_cons, Nat.succ_mul] at h
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · rw [hti]; congr 1; omega
      · exact hmax (by omega) u hu

/-- `f`-level `i` is matched into the grid of length `n` by `g`. -/
def Matched (f g : k[X]) (n : ℕ) (i : k) : Prop := ∀ t, f.eval t = i → inG n (g.eval t)

lemma matched_sum {f g : k[X]} (hf : 1 ≤ f.natDegree) {n : ℕ} {i : k} (hm : Matched f g n i) :
    ∃ N : ℕ, fsum f g i = N ∧ N ≤ f.natDegree * (n - 1) ∧
      (N = 0 → ∀ t, f.eval t = i → g.eval t = 0) ∧
      (N = f.natDegree * (n - 1) → ∀ t, f.eval t = i → g.eval t = ((n - 1 : ℕ) : k)) := by
  have hf0 : f - C i ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hmem : ∀ t, f.eval t = i → t ∈ (f - C i).roots := fun t ht => by
    rw [mem_roots hf0]; simp [IsRoot, ht]
  obtain ⟨N, hN, hle, h0, hmax⟩ := grid_sum n (f - C i).roots g.eval
    (fun t ht => hm t (eval_of_mem_roots hf ht))
  rw [(fiber_factor hf i).2] at hle hmax
  exact ⟨N, hN, hle, fun h t ht => h0 h t (hmem t ht), fun h t ht => hmax h t (hmem t ht)⟩

/-- Fibre sums of `g` over `f`-levels are affine in the level. -/
lemma fsum_affine {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∃ c₀ : k, ∀ x, fsum f g x = c₀ + f.natDegree * (g.leadingCoeff / f.leadingCoeff) * x := by
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf g
  rw [hdeg, Nat.div_self (by omega)] at hTd hTc
  refine ⟨T.coeff 0, fun x => ?_⟩
  rw [hTe, eval_eq_sum_range' (n := 2) (by omega), sum_range_succ, sum_range_one,
    hTc dvd_rfl]
  ring

/-- Two levels where `g` is constant force an affine relation. -/
lemma affine_of_const_levels {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    {v w c₁ c₂ : k} (hvw : v ≠ w) (h₁ : ∀ t, f.eval t = v → g.eval t = c₁)
    (h₂ : ∀ t, f.eval t = w → g.eval t = c₂) : ∃ α β : k, g = C α * f + C β := by
  have hne : w - v ≠ 0 := sub_ne_zero.mpr hvw.symm
  refine ⟨(c₂ - c₁) / (w - v), c₁ - (c₂ - c₁) / (w - v) * v,
    affine_of_two_levels hf hdeg.le _ _ v w hvw fun t ht => ?_⟩
  rcases ht with ht | ht
  · rw [h₁ t ht, ht]; ring
  · rw [h₂ t ht, ht]; field_simp; ring

/-- The width bound: two matched levels `i₁ < i₂` of `f` give `q (i₂ - i₁) < n - 1` for the
(rational) leading-coefficient ratio `q`, unless `g` is affine in `f`. -/
lemma width {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) {n : ℕ}
    {i₁ i₂ : ℕ} (hi : i₁ < i₂) (hm₁ : Matched f g n (i₁ : k)) (hm₂ : Matched f g n (i₂ : k))
    (hna : ¬ ∃ α β : k, g = C α * f + C β) :
    ∃ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff ∧ q * (i₂ - i₁ : ℚ) < n - 1 := by
  set d := f.natDegree
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp [d] at hf)
  obtain ⟨c₀, hc⟩ := fsum_affine hf hdeg
  obtain ⟨N₁, hN₁, hle₁, h0₁, -⟩ := matched_sum hf hm₁
  obtain ⟨N₂, hN₂, hle₂, -, hmax₂⟩ := matched_sum hf hm₂
  have hd0 : (d : k) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdi : ((i₂ : k) - i₁) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hi.ne'
  set q : ℚ := ((N₂ : ℚ) - N₁) / (d * ((i₂ : ℚ) - i₁))
  have hdiff : (N₂ : k) - N₁ = d * (g.leadingCoeff / f.leadingCoeff) * ((i₂ : k) - i₁) := by
    rw [← hN₁, ← hN₂, hc, hc]; ring
  have hq : (q : k) * f.leadingCoeff = g.leadingCoeff := by
    simp only [q]
    push_cast
    rw [hdiff]
    field_simp
  refine ⟨q, hq, ?_⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hiq : ((i₂ : ℚ) - i₁) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hi.ne'
  have hkey : q * ((i₂ : ℚ) - i₁) = ((N₂ : ℚ) - N₁) / d := by
    simp only [q]; field_simp
  rw [hkey]
  have hn1 : 1 ≤ n := by
    by_contra h
    obtain ⟨j, hj, -⟩ := hm₁ (Classical.choose (IsAlgClosed.exists_root (f - C (i₁ : k)) (by
      rw [degree_sub_C (by rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast hf)]
      rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast (show d ≠ 0 by omega))))
      (by
        have := Classical.choose_spec (IsAlgClosed.exists_root (f - C (i₁ : k)) (by
          rw [degree_sub_C (by rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast hf)]
          rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast (show d ≠ 0 by omega)))
        simpa [IsRoot, sub_eq_zero] using this)
    omega
  rw [div_lt_iff₀ (by positivity)]
  have hle₂' : (N₂ : ℚ) ≤ d * (n - 1) := by
    have : (N₂ : ℚ) ≤ ((d * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hle₂
    push_cast [Nat.cast_sub hn1] at this; linarith
  rcases (Nat.eq_zero_or_pos N₁) with h1 | h1
  · rcases lt_or_eq_of_le hle₂ with h2 | h2
    · have : (N₂ : ℚ) < d * (n - 1) := by
        have : (N₂ : ℚ) < ((d * (n - 1) : ℕ) : ℚ) := by exact_mod_cast h2
        push_cast [Nat.cast_sub hn1] at this; linarith
      rw [h1]; push_cast; linarith
    · exact absurd (affine_of_const_levels hf hdeg (by exact_mod_cast hi.ne)
        (h0₁ h1) (hmax₂ h2)) hna
  · have : (1 : ℚ) ≤ N₁ := by exact_mod_cast h1
    linarith

lemma sum_map_indicator (s : Multiset k) (p : k → Prop) [DecidablePred p] :
    (s.map fun t => if p t then (1 : k) else 0).sum = ((s.filter p).card : k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    by_cases h : p t
    · simp [h, ih, Multiset.filter_cons_of_pos _ h]; ring
    · simp [h, ih, Multiset.filter_cons_of_neg _ h]

/-- Diagonal count: with all `g`-levels `0..L` matched, the diagonal multiplicity `D` equals
`d ∑ (lc f / lc g)^r` and is at most `2d - 1`. -/
theorem diag_bound {f g : k[X]} (hg : 1 ≤ g.natDegree) (hfg : f.natDegree = g.natDegree)
    (hne : f ≠ g) (L : ℕ) (hm : ∀ j ≤ L, Matched g f (L + 1) (j : k)) :
    ∃ D : ℕ, (D : k) = g.natDegree * ∑ r ∈ range (L + 1), (f.leadingCoeff / g.leadingCoeff) ^ r ∧
      D + 1 ≤ 2 * g.natDegree := by
  set d := g.natDegree
  let Dj : ℕ → ℕ := fun j => ((g - C (j : k)).roots.filter fun t => f.eval t = j).card
  have hDj : ∀ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j = (Dj j : k) := by
    intro j hj
    have hjL : j ≤ L := by simp at hj; omega
    unfold fsum
    rw [← sum_map_indicator]
    congr 1
    refine Multiset.map_congr rfl fun t ht => ?_
    have hgt := eval_of_mem_roots hg ht
    obtain ⟨i, hi, hfi⟩ := hm j hjL t hgt
    rw [eval_comp, hfi, gridB_eval L j i hjL (by omega)]
    simp only [Nat.cast_inj]
  refine ⟨∑ j ∈ range (L + 1), Dj j, ?_, ?_⟩
  · rw [← trace_identity hg hfg L, Nat.cast_sum]
    exact (sum_congr rfl hDj).symm
  -- counting
  set S : Finset k := (range (L + 1)).image (fun n : ℕ => (n : k))
  have hS : S.card = L + 1 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hdb := distinct_bound hg S
  rw [hS] at hdb
  -- per level
  have hlev : ∀ j ∈ range (L + 1), Dj j + ((pts g (j : k)).filter fun t => f.eval t ≠ j).card ≤ d := by
    intro j _
    have hsplit := Multiset.filter_add_not (fun t => f.eval t = (j : k)) (g - C (j : k)).roots
    have hcard := (fiber_factor hg (j : k)).2
    have h1 : ((pts g (j : k)).filter fun t => f.eval t ≠ j) ⊆
        ((g - C (j : k)).roots.filter fun t => ¬ f.eval t = j).toFinset := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨Multiset.mem_toFinset.mp ht.1, ht.2⟩
    have h2 := (Finset.card_le_card h1).trans (Multiset.toFinset_card_le _)
    have h3 := congrArg Multiset.card hsplit
    rw [Multiset.card_add] at h3
    simp only [Dj]
    omega
  -- diagonal distinct points lie on the roots of f - g
  have hfg0 : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdiag : ∑ j ∈ range (L + 1), ((pts g (j : k)).filter fun t => f.eval t = j).card ≤ d := by
    have hdisj : ((range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => (pts g (j : k)).filter fun t => f.eval t = j) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun t h1 h2 => hab ?_
      rw [Finset.mem_filter] at h1 h2
      exact_mod_cast h1.2.symm.trans h2.2
    rw [← card_biUnion hdisj]
    have hsub : (range (L + 1)).biUnion (fun j => (pts g (j : k)).filter fun t => f.eval t = j) ⊆
        (f - g).roots.toFinset := by
      intro t ht
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      rw [Finset.mem_filter, mem_pts hg] at hj
      rw [Multiset.mem_toFinset, mem_roots hfg0]
      simp [IsRoot, hj.1, hj.2]
    refine (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_sub_le _ _).trans ?_)))
    rw [hfg, max_self]
  -- the union of all points
  have hunion : (S.biUnion (pts g)).card =
      ∑ j ∈ range (L + 1), (pts g (j : k)).card := by
    rw [card_biUnion (pts_disjoint g hg S), sum_image (fun a _ b _ h => Nat.cast_injective h)]
  have hsplit2 : ∀ j ∈ range (L + 1), (pts g (j : k)).card =
      ((pts g (j : k)).filter fun t => f.eval t = j).card +
        ((pts g (j : k)).filter fun t => f.eval t ≠ j).card := fun j _ =>
    (card_filter_add_card_filter_not _).symm
  rw [sum_congr rfl hsplit2, sum_add_distrib] at hunion
  have hsumlev := sum_le_sum hlev
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hsumlev
  change (L + 1) * d ≤ _ + (d - 1) at hdb
  generalize (L + 1) * d = P at *
  omega

/-- A point in the symmetric difference of the two marked preimages. -/
def Bad (kk ll : ℕ) (f g : k[X]) (t : k) : Prop :=
  (inG kk (f.eval t) ∧ ¬ inG ll (g.eval t)) ∨ (¬ inG kk (f.eval t) ∧ inG ll (g.eval t))

lemma nat_inG {n i : ℕ} (hi : i < n) : inG n ((i : ℕ) : k) := ⟨i, hi, rfl⟩

lemma inv_ratio {f g : k[X]} (hf : 1 ≤ f.natDegree) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : q ≠ 0) :
    f.leadingCoeff / g.leadingCoeff = ((1 / q : ℚ) : k) := by
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have : (q : k) ≠ 0 := by exact_mod_cast hq0
  rw [← hq]; push_cast; field_simp

/-- The geometric-sum bound from the diagonal count. -/
lemma geom_lt_two {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) (L : ℕ) (hm : ∀ j ≤ L, Matched g f (L + 1) (j : k)) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : q ≠ 0) :
    ∑ r ∈ range (L + 1), (1 / q) ^ r < 2 := by
  obtain ⟨D, hD, hD2⟩ := diag_bound (hdeg ▸ hf) hdeg.symm hne L hm
  rw [inv_ratio hf hq hq0] at hD
  have hD' : (D : ℚ) = g.natDegree * ∑ r ∈ range (L + 1), (1 / q) ^ r := by
    apply Rat.cast_injective (α := k)
    push_cast
    rw [hD]
    push_cast
    ring
  have hd : (1 : ℚ) ≤ g.natDegree := by exact_mod_cast (hdeg ▸ hf)
  have hD2' : (D : ℚ) + 1 ≤ 2 * g.natDegree := by exact_mod_cast hD2
  by_contra h
  push Not at h
  nlinarith

end JSP773.Fibre
