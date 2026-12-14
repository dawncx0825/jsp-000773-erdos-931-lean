import JSP773.DGenData

/-!
# Appendix D §4.2, the shifted branch: columns, layers and the tie bins

For a rational slope `ρ = n/m = p/q` in lowest terms with `q < 2B` the columns of one parity class
can carry ties: two monomials of the same slack.  Inside one parity class both index differences
are even, so equal slack forces `J ≡ J' (mod 2q)` for *every* `q`, and the layers `(r, b)` split
into *bins* by `J` modulo `shMod q = 2 * q`, with a tie group inside one bin.  Inside a bin the layers are ordered by
decreasing slack at `a = 0`; the layer of zero-based index `j` keeps only the `a` whose slack
exceeds `c j`.  A tie group of size `s` meets `s` distinct layers of one bin, so one of its members
sits at index `≥ s - 1` and the whole group has slack `> c (s - 1)`: that is the margin Peilin's
first consequence of (7) asks for.

This file is the data layer: the column set, its cardinality in closed form, and the three
structural facts (the index is injective on a bin, equal slack stays inside a bin, equal slack
inside a layer forces equal `a`) that produce the margin.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

/-- `J = (w - r - y) B - y - b` of a layer, over `ℤ`. -/
def shJ (L w y r b : ℕ) : ℤ := ((w : ℤ) - r - y) * L - y - b

/-- `m * D` of the column `(r, 0, b)`: the largest slack in the layer. -/
def shV (K L m n w x y r b : ℕ) : ℤ := m * (((r : ℤ) - x) * K - x) + n * shJ L w y r b

/-- `c = w + h - 1` for `h = w - x - y`. -/
def shC (w x y : ℕ) : ℕ := 2 * w - x - y - 1

/-- The modulus of the tie bins, `2 q` as in the manuscript. -/
def shMod (q : ℕ) : ℕ := 2 * q

/-- The layers `(r, b)` of the parity class `v`. -/
def shLay (L v w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (w + 1)) ×ˢ range L).filter fun z => (z.2 + L * (w - z.1)) % 2 = v % 2

/-- The strict order on layers: decreasing `shV`, ties broken by `(r, b)`. -/
def shW (K L m n w x y : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 * ((w + 1) * L + 1) - (z.1 * L + z.2)

/-- The tie bin of a layer: `J` modulo `2 q`. -/
def shBin (L w y q : ℕ) (z : ℕ × ℕ) : ℤ := shJ L w y z.1 z.2 % (shMod q : ℤ)

/-- The zero-based index of a layer inside its tie bin. -/
def shIdx (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shLay L v w).filter fun z' =>
    shBin L w y q z' = shBin L w y q z ∧
      shW K L m n w x y z < shW K L m n w x y z').card

/-- The threshold on `m * a` in the layer `z`. -/
def shTz (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 - (shC w x y : ℤ) * (shIdx K L m n w x y v q z) * m

/-- The largest `a` with `m * a < T`. -/
def shAmax (m : ℕ) (T : ℤ) : ℕ := ((T - 1) / m).toNat

/-- The columns of one layer. -/
def shRow (K L m n w x y u v q : ℕ) (z : ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 0 < shTz K L m n w x y v q z then
    ((range (shAmax m (shTz K L m n w x y v q z) + 1)).filter
      fun a => a % 2 = (u + K * z.1) % 2).image fun a => (z.1, a, z.2)
  else ∅

/-- **The columns of the shifted branch** in the parity class `(u, v)`. -/
def shCols (K L m n w x y u v q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (shLay L v w).biUnion fun z => shRow K L m n w x y u v q z

/-- Their number, in closed form. -/
def scount (K L m n w x y u v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w, if 0 < shTz K L m n w x y v q z then
    parCount (shAmax m (shTz K L m n w x y v q z)) ((u + K * z.1) % 2) else 0

lemma mem_shRow {K L m n w x y u v q : ℕ} {z : ℕ × ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ shRow K L m n w x y u v q z ↔ 0 < shTz K L m n w x y v q z ∧ c.1 = z.1 ∧ c.2.2 = z.2 ∧
      c.2.1 ≤ shAmax m (shTz K L m n w x y v q z) ∧ c.2.1 % 2 = (u + K * z.1) % 2 := by
  classical
  obtain ⟨r, a, b⟩ := c
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [shRow, if_pos h, mem_image]
    constructor
    · rintro ⟨a', hmem, heq⟩
      rw [mem_filter, mem_range] at hmem
      cases heq
      exact ⟨h, rfl, rfl, Nat.lt_succ_iff.mp hmem.1, hmem.2⟩
    · rintro ⟨-, h1, h3, ha, hp⟩
      simp only at h1 h3 ha hp
      subst h1; subst h3
      exact ⟨a, by rw [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le ha, hp⟩, rfl⟩
  · rw [shRow, if_neg h]
    simp only [notMem_empty, false_iff, not_and]
    intro hc; exact absurd hc h

lemma card_shRow (K L m n w x y u v q : ℕ) (z : ℕ × ℕ) :
    (shRow K L m n w x y u v q z).card = if 0 < shTz K L m n w x y v q z then
      parCount (shAmax m (shTz K L m n w x y v q z)) ((u + K * z.1) % 2) else 0 := by
  classical
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [shRow, if_pos h, if_pos h, card_image_of_injective _ (by intro a₁ a₂ ha; simpa using ha),
      card_filter_parity _ _ (Nat.mod_lt _ (by norm_num))]
  · rw [shRow, if_neg h, if_neg h, card_empty]

lemma card_shCols (K L m n w x y u v q : ℕ) :
    (shCols K L m n w x y u v q).card = scount K L m n w x y u v q := by
  classical
  rw [shCols, scount, card_biUnion]
  · exact sum_congr rfl fun z _ => card_shRow K L m n w x y u v q z
  · intro z₁ h₁ z₂ h₂ hne
    refine disjoint_left.2 fun c hc₁ hc₂ => ?_
    rw [mem_shRow] at hc₁ hc₂
    exact hne (Prod.ext (hc₁.2.1 ▸ hc₂.2.1) (hc₁.2.2.1 ▸ hc₂.2.2.1))

/-! ### The columns, read off -/

lemma shAmax_spec {m : ℕ} (hm : 0 < m) {T : ℤ} (hT : 0 < T) : (m : ℤ) * (shAmax m T) < T := by
  have h1 : (0:ℤ) < m := by exact_mod_cast hm
  have h2 : (0:ℤ) ≤ T - 1 := by omega
  have h3 : ((shAmax m T : ℕ) : ℤ) = (T - 1) / m := by
    rw [shAmax]; exact Int.toNat_of_nonneg (Int.ediv_nonneg h2 h1.le)
  rw [h3]
  have h4 := Int.emod_def (T - 1) (m : ℤ)
  have h5 := Int.emod_nonneg (T - 1) (ne_of_gt h1)
  omega

lemma mem_shCols {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    (c.1, c.2.2) ∈ shLay L v w ∧ 0 < shTz K L m n w x y v q (c.1, c.2.2) ∧
      c.2.1 ≤ shAmax m (shTz K L m n w x y v q (c.1, c.2.2)) ∧
      c.2.1 % 2 = (u + K * c.1) % 2 := by
  classical
  rw [shCols, mem_biUnion] at hc
  obtain ⟨z, hz, hcz⟩ := hc
  rw [mem_shRow] at hcz
  obtain ⟨hT, h1, h2, ha, hp⟩ := hcz
  have hzz : z = (c.1, c.2.2) := Prod.ext h1.symm h2.symm
  subst hzz
  exact ⟨hz, hT, ha, hp⟩

lemma shCols_r_le {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : c.1 ≤ w := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter, mem_product, mem_range] at h
  exact Nat.lt_succ_iff.mp h.1.1

lemma shCols_b_lt {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : c.2.2 < L := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter, mem_product, mem_range] at h
  exact mem_range.mp h.1.2

lemma shCols_parX {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : (c.2.1 + K * c.1) % 2 = u % 2 := by
  have h := (mem_shCols hc).2.2.2
  omega

lemma shCols_parY {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : (c.2.2 + L * (w - c.1)) % 2 = v % 2 := by
  have h := (mem_shCols hc).1
  rw [shLay, mem_filter] at h
  exact h.2

/-- `slackT` of a column, in terms of its layer. -/
lemma slackT_eq_shV (K L m n w x y : ℕ) (c : ℕ × ℕ × ℕ) :
    slackT K L m n w x y c = shV K L m n w x y c.1 c.2.2 - m * c.2.1 := by
  simp only [slackT, shV, shJ]; ring

/-- **The margin of one column.**  A selected column at layer index `j` has slack `> c j m`. -/
lemma shCols_margin {K L m n w x y u v q : ℕ} (hm : 0 < m) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    ((shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m)
      < slackT K L m n w x y c := by
  obtain ⟨-, hT, ha, -⟩ := mem_shCols hc
  have h1 : (m : ℤ) * c.2.1 ≤ (m : ℤ) * (shAmax m (shTz K L m n w x y v q (c.1, c.2.2))) := by
    have : (c.2.1 : ℤ) ≤ (shAmax m (shTz K L m n w x y v q (c.1, c.2.2)) : ℕ) := by
      exact_mod_cast ha
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 := shAmax_spec (m := m) hm hT
  rw [slackT_eq_shV]
  have h3 : shTz K L m n w x y v q (c.1, c.2.2)
      = shV K L m n w x y c.1 c.2.2 - (shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m :=
    rfl
  omega

/-- Positive slack. -/
lemma shCols_pos {K L m n w x y u v q : ℕ} (hm : 0 < m) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) : 0 < slackT K L m n w x y c := by
  have h := shCols_margin (u := u) (q := q) hm hc
  have : (0:ℤ) ≤ (shC w x y : ℤ) * (shIdx K L m n w x y v q (c.1, c.2.2)) * m := by positivity
  omega

/-! ### The layer order -/

lemma shLay_r_le {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) : z.1 ≤ w := by
  rw [shLay, mem_filter, mem_product, mem_range] at hz
  exact Nat.lt_succ_iff.mp hz.1.1

lemma shLay_b_lt {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) : z.2 < L := by
  rw [shLay, mem_filter, mem_product] at hz
  exact mem_range.mp hz.1.2

/-- The tiebreak key is below the modulus `(w + 1) L + 1`. -/
lemma shLay_key_lt {L v w : ℕ} {z : ℕ × ℕ} (hz : z ∈ shLay L v w) :
    z.1 * L + z.2 < (w + 1) * L + 1 := by
  have h1 : z.1 * L ≤ w * L := Nat.mul_le_mul_right L (shLay_r_le hz)
  have h2 := shLay_b_lt hz
  have h3 : (w + 1) * L = w * L + L := by ring
  omega

/-- **The layer order is strict.**  `shW` separates the layers of a parity class. -/
lemma shW_inj {K L m n w x y v : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (h : shW K L m n w x y z = shW K L m n w x y z') : z = z' := by
  have hM : (0:ℤ) < ((w + 1) * L + 1 : ℕ) := by positivity
  have hk : ((z.1 * L + z.2 : ℕ) : ℤ) < ((w + 1) * L + 1 : ℕ) := by exact_mod_cast shLay_key_lt hz
  have hk' : ((z'.1 * L + z'.2 : ℕ) : ℤ) < ((w + 1) * L + 1 : ℕ) := by
    exact_mod_cast shLay_key_lt hz'
  have hk0 : (0:ℤ) ≤ ((z.1 * L + z.2 : ℕ) : ℤ) := by positivity
  have hk0' : (0:ℤ) ≤ ((z'.1 * L + z'.2 : ℕ) : ℤ) := by positivity
  simp only [shW] at h
  push_cast at h hk hk' hk0 hk0'
  have hV : shV K L m n w x y z.1 z.2 = shV K L m n w x y z'.1 z'.2 := by
    rcases lt_trichotomy (shV K L m n w x y z.1 z.2) (shV K L m n w x y z'.1 z'.2) with h1 | h1 | h1
    · exfalso
      have h2 : shV K L m n w x y z.1 z.2 + 1 ≤ shV K L m n w x y z'.1 z'.2 := h1
      nlinarith [mul_le_mul_of_nonneg_right h2 hM.le]
    · exact h1
    · exfalso
      have h2 : shV K L m n w x y z'.1 z'.2 + 1 ≤ shV K L m n w x y z.1 z.2 := h1
      nlinarith [mul_le_mul_of_nonneg_right h2 hM.le]
  rw [hV] at h
  have hkey : (z.1 : ℤ) * L + z.2 = (z'.1 : ℤ) * L + z'.2 := by linarith
  have hb := shLay_b_lt hz
  have hb' := shLay_b_lt hz'
  have hkeyN : z.1 * L + z.2 = z'.1 * L + z'.2 := by exact_mod_cast hkey
  have hr : z.1 = z'.1 := by
    rcases Nat.lt_trichotomy z.1 z'.1 with h1 | h1 | h1
    · exfalso
      have : (z.1 + 1) * L ≤ z'.1 * L := Nat.mul_le_mul_right L h1
      have h3 : (z.1 + 1) * L = z.1 * L + L := by ring
      omega
    · exact h1
    · exfalso
      have : (z'.1 + 1) * L ≤ z.1 * L := Nat.mul_le_mul_right L h1
      have h3 : (z'.1 + 1) * L = z'.1 * L + L := by ring
      omega
  refine Prod.ext hr ?_
  rw [hr] at hkeyN
  omega

/-- **The index drops along the order.** -/
lemma shIdx_lt {K L m n w x y v q : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (hbin : shBin L w y q z' = shBin L w y q z)
    (hW : shW K L m n w x y z < shW K L m n w x y z') :
    shIdx K L m n w x y v q z' < shIdx K L m n w x y v q z := by
  classical
  refine card_lt_card ⟨fun z'' hz'' => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hz'' ⊢
    exact ⟨hz''.1, by rw [hz''.2.1, hbin], lt_trans hW hz''.2.2⟩
  · have hmem : z' ∈ (shLay L v w).filter fun z'' =>
        shBin L w y q z'' = shBin L w y q z ∧ shW K L m n w x y z < shW K L m n w x y z'' := by
      rw [mem_filter]; exact ⟨hz', hbin, hW⟩
    have := hsub hmem
    rw [mem_filter] at this
    exact absurd this.2.2 (lt_irrefl _)

/-- **The index is injective on a bin.** -/
lemma shIdx_inj {K L m n w x y v q : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w) (hbin : shBin L w y q z' = shBin L w y q z)
    (h : shIdx K L m n w x y v q z = shIdx K L m n w x y v q z') : z = z' := by
  rcases lt_trichotomy (shW K L m n w x y z) (shW K L m n w x y z') with h1 | h1 | h1
  · exact absurd (shIdx_lt (y := y) (q := q) hz hz' hbin h1) (by omega)
  · exact shW_inj hz hz' h1
  · exact absurd (shIdx_lt (y := y) (q := q) hz' hz hbin.symm h1) (by omega)

/-- Two columns of the same layer with the same slack are equal. -/
lemma col_eq_of_slackT_eq {K L m n w x y : ℕ} (hm : 0 < m) {c c' : ℕ × ℕ × ℕ}
    (hr : c.1 = c'.1) (hb : c.2.2 = c'.2.2)
    (h : slackT K L m n w x y c = slackT K L m n w x y c') : c = c' := by
  rw [slackT_eq_shV, slackT_eq_shV, hr, hb] at h
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have ha : (c.2.1 : ℤ) = c'.2.1 := by
    have : (m : ℤ) * c.2.1 = (m : ℤ) * c'.2.1 := by linarith
    exact mul_left_cancel₀ (ne_of_gt hm') this
  have haN : c.2.1 = c'.2.1 := by exact_mod_cast ha
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr hb haN
  rw [hr, hb, haN]

/-! ### Equal slack keeps to one bin -/

/-- `shJ` in the monomial basis `wL, rL, yL`. -/
lemma shJ_expand (L w y r b : ℕ) :
    shJ L w y r b = (w : ℤ) * L - (r : ℤ) * L - (y : ℤ) * L - y - b := by
  simp only [shJ]; ring

/-- The `Y`-parity of a column, over `ℤ` and in that basis. -/
lemma parY_int {K L m n w x y u v q : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) :
    ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L)) % 2 = (v : ℤ) % 2 := by
  have h0 := shCols_parY hc
  have hr := shCols_r_le hc
  have h : (((c.2.2 + L * (w - c.1) : ℕ)) : ℤ) % 2 = ((v : ℕ) : ℤ) % 2 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h0
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr] at h
  have he : ((c.2.2 : ℤ) + ((w : ℤ) * L - (c.1 : ℤ) * L))
      = ((c.2.2 : ℤ) + (L : ℤ) * ((w : ℤ) - c.1)) := by ring
  rw [he]; exact h

/-- **Two columns of equal slack lie in the same tie bin.**  Equal slack gives
`n (J - J') = m ((r' - r) K + a - a')`; with `n q = m p` and `p, q` coprime this forces `q ∣ J - J'`,
and the common `Y`-parity of the class forces `2 ∣ J - J'`. -/
theorem shBin_eq_of_slackT_eq {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {c c' : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) (hc' : c' ∈ shCols K L m n w x y u v q)
    (h : slackT K L m n w x y c = slackT K L m n w x y c') :
    shBin L w y q (c.1, c.2.2) = shBin L w y q (c'.1, c'.2.2) := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  set d : ℤ := shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2 with hd
  set e : ℤ := ((c'.1 : ℤ) - c.1) * K + c.2.1 - c'.2.1 with he
  have key : (n : ℤ) * d = (m : ℤ) * e := by
    rw [slackT_eq_shV, slackT_eq_shV] at h
    simp only [shV] at h
    rw [hd, he]
    linear_combination h
  have hmnZ : (n : ℤ) * q = (m : ℤ) * p := by exact_mod_cast hmn
  have h2 : (m : ℤ) * ((p : ℤ) * d) = (m : ℤ) * (e * q) := by
    calc (m : ℤ) * ((p : ℤ) * d) = ((m : ℤ) * p) * d := by ring
      _ = ((n : ℤ) * q) * d := by rw [hmnZ]
      _ = ((n : ℤ) * d) * q := by ring
      _ = ((m : ℤ) * e) * q := by rw [key]
      _ = (m : ℤ) * (e * q) := by ring
  have h3 : (p : ℤ) * d = e * q := mul_left_cancel₀ (ne_of_gt hm') h2
  have hcop : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq.symm
  have h4 : (q : ℤ) ∣ d := hcop.dvd_of_dvd_mul_right ⟨e, by linear_combination h3⟩
  have hd2 : (2 : ℤ) ∣ d := by
    have hp1 := parY_int hc
    have hp2 := parY_int hc'
    rw [hd, shJ_expand, shJ_expand]
    omega
  -- the first parity of the class fixes the parity of `I` as well, hence `2 ∣ e`
  have he2 : (2 : ℤ) ∣ e := by
    have h1 : (c.2.1 + K * c.1) % 2 = (c'.2.1 + K * c'.1) % 2 := by
      rw [shCols_parX hc, shCols_parX hc']
    have h2 : Int.ModEq 2 ((c.2.1 : ℤ) + (K : ℤ) * c.1) ((c'.2.1 : ℤ) + (K : ℤ) * c'.1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) h1
      simpa only [Int.ModEq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_mod]
        using this
    obtain ⟨t, ht⟩ := Int.ModEq.dvd h2
    exact ⟨t - ((c'.2.1 : ℤ) - c.2.1), by rw [he]; linarith⟩
  obtain ⟨d', hd'⟩ := hd2
  obtain ⟨e', he'⟩ := he2
  have h5 : (p : ℤ) * d' = e' * q := by
    have : (2 : ℤ) * ((p : ℤ) * d') = 2 * (e' * q) := by
      rw [hd', he'] at h3; linarith
    linarith
  have h6 : (q : ℤ) ∣ d' := hcop.dvd_of_dvd_mul_right ⟨e', by linear_combination h5⟩
  obtain ⟨t, ht⟩ := h6
  have hdvd : ((shMod q : ℕ) : ℤ) ∣ d := by
    refine ⟨t, ?_⟩
    rw [shMod, hd', ht]
    push_cast
    ring
  have hneg : shJ L w y c'.1 c'.2.2 - shJ L w y c.1 c.2.2 = -d := by rw [hd]; ring
  have hmod : Int.ModEq ((shMod q : ℕ) : ℤ) (shJ L w y c.1 c.2.2) (shJ L w y c'.1 c'.2.2) :=
    Int.modEq_iff_dvd.mpr (by rw [hneg]; exact dvd_neg.mpr hdvd)
  simp only [Int.ModEq] at hmod
  simpa only [shBin] using hmod

/-! ### The margin of a tie group -/

/-- **Appendix D §4.2, the shifted branch.**  A set of selected columns with pairwise equal slack
has slack greater than `c (s - 1)`, where `s` is its size: the layers of one tie bin receive
distinct indices, so one member of the group sits at index at least `s - 1` and carries the margin
for all of them.  This is exactly the hypothesis `D > c (s - 1)` of Peilin's first consequence
of (7). -/
theorem shifted_margin {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {G : Finset (ℕ × ℕ × ℕ)}
    (hG : G ⊆ shCols K L m n w x y u v q)
    (htie : ∀ c ∈ G, ∀ c' ∈ G, slackT K L m n w x y c = slackT K L m n w x y c')
    {c₀ : ℕ × ℕ × ℕ} (hc₀ : c₀ ∈ G) :
    (shC w x y : ℤ) * ((G.card : ℤ) - 1) * m < slackT K L m n w x y c₀ := by
  classical
  have hGne : 0 < G.card := card_pos.mpr ⟨c₀, hc₀⟩
  set f : ℕ × ℕ × ℕ → ℕ := fun c => shIdx K L m n w x y v q (c.1, c.2.2) with hf
  have hinj : Set.InjOn f G := by
    intro c hc c' hc' hfe
    have hcS := hG hc
    have hc'S := hG hc'
    have hsl := htie c hc c' hc'
    have hbin := shBin_eq_of_slackT_eq (p := p) hm hq hpq hmn hcS hc'S hsl
    have hz : ((c.1, c.2.2) : ℕ × ℕ) = (c'.1, c'.2.2) :=
      shIdx_inj (mem_shCols hcS).1 (mem_shCols hc'S).1 hbin.symm hfe
    have hz1 : c.1 = c'.1 := by simpa using congrArg Prod.fst hz
    have hz2 : c.2.2 = c'.2.2 := by simpa using congrArg Prod.snd hz
    exact col_eq_of_slackT_eq hm hz1 hz2 hsl
  have hcard : (G.image f).card = G.card := card_image_of_injOn hinj
  have hex : ∃ c ∈ G, G.card - 1 ≤ f c := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.image f ⊆ range (G.card - 1) := by
      intro t ht
      rw [mem_image] at ht
      obtain ⟨c, hc, rfl⟩ := ht
      exact mem_range.mpr (hcon c hc)
    have hle := card_le_card hsub
    rw [hcard, card_range] at hle
    omega
  obtain ⟨c₁, hc₁, hge⟩ := hex
  have hmar := shCols_margin (u := u) hm (hG hc₁)
  have hsl := htie c₁ hc₁ c₀ hc₀
  have hge' : ((G.card : ℤ) - 1) ≤ (f c₁ : ℤ) := by
    have h1 : (G.card - 1 : ℕ) ≤ f c₁ := hge
    omega
  have h0 : (0:ℤ) ≤ (shC w x y : ℤ) := by positivity
  have h1 : (0:ℤ) ≤ (m : ℤ) := by positivity
  have hmono : (shC w x y : ℤ) * ((G.card : ℤ) - 1) * m
      ≤ (shC w x y : ℤ) * (f c₁ : ℤ) * m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge' h0) h1
  rw [← hsl]
  exact lt_of_le_of_lt hmono hmar

/-! ### Distinct `alpha`'s on a tie group -/

/-- Equal slack, as a relation between `J - J'` and `(r' - r) K + a - a'`. -/
lemma slackT_key {K L m n w x y : ℕ} {c c' : ℕ × ℕ × ℕ}
    (h : slackT K L m n w x y c = slackT K L m n w x y c') :
    (n : ℤ) * (shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2)
      = (m : ℤ) * (((c'.1 : ℤ) - c.1) * K + c.2.1 - c'.2.1) := by
  rw [slackT_eq_shV, slackT_eq_shV] at h
  simp only [shV] at h
  linear_combination h

/-- **The `alpha`'s of a tie group are distinct.**  Two columns of equal slack whose
`alpha = a - k r` agree are equal, as soon as every `a` stays below `k p`: equality of both forces
`p ∣ r - r'`, while the bound on `a` forces `|r - r'| < p`.  This is Peilin's remark after the two
consequences of (7). -/
theorem shifted_alpha_inj {K L m n w x y u v q p : ℕ} (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (hp : 0 < p) (hpq : Nat.Coprime p q) (hmn : n * q = m * p) {c c' : ℕ × ℕ × ℕ}
    (hc : c ∈ shCols K L m n w x y u v q) (hc' : c' ∈ shCols K L m n w x y u v q)
    (hak : c.2.1 < (K + 1) * p) (hak' : c'.2.1 < (K + 1) * p)
    (hsl : slackT K L m n w x y c = slackT K L m n w x y c')
    (halpha : (c.2.1 : ℤ) - ((K : ℤ) + 1) * c.1 = (c'.2.1 : ℤ) - ((K : ℤ) + 1) * c'.1) :
    c = c' := by
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hK1 : (0:ℤ) < (K : ℤ) + 1 := by positivity
  have hmnZ : (n : ℤ) * q = (m : ℤ) * p := by exact_mod_cast hmn
  have hakZ : (c.2.1 : ℤ) < ((K : ℤ) + 1) * p := by exact_mod_cast hak
  have hakZ' : (c'.2.1 : ℤ) < ((K : ℤ) + 1) * p := by exact_mod_cast hak'
  have key := slackT_key hsl
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = shJ L w y c.1 c.2.2 - shJ L w y c'.1 c'.2.2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (c.1 : ℤ) - c'.1 := ⟨_, rfl⟩
  rw [← hd] at key
  -- the two equalities collapse `e` to `δ`
  have hkey2 : (n : ℤ) * d = (m : ℤ) * δ := by
    rw [key, hδ]; linear_combination (m : ℤ) * halpha
  have h2 : (m : ℤ) * ((p : ℤ) * d) = (m : ℤ) * (δ * q) := by
    calc (m : ℤ) * ((p : ℤ) * d) = ((m : ℤ) * p) * d := by ring
      _ = ((n : ℤ) * q) * d := by rw [hmnZ]
      _ = ((n : ℤ) * d) * q := by ring
      _ = ((m : ℤ) * δ) * q := by rw [hkey2]
      _ = (m : ℤ) * (δ * q) := by ring
  have h3 : (p : ℤ) * d = δ * q := mul_left_cancel₀ (ne_of_gt hm') h2
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq
  have hdvd : (p : ℤ) ∣ δ := hcop.dvd_of_dvd_mul_right ⟨d, by linear_combination -h3⟩
  have hbound : ((K : ℤ) + 1) * δ = (c.2.1 : ℤ) - c'.2.1 := by
    rw [hδ]; linear_combination -halpha
  have ha0 : (0:ℤ) ≤ (c.2.1 : ℤ) := Int.natCast_nonneg _
  have ha0' : (0:ℤ) ≤ (c'.2.1 : ℤ) := Int.natCast_nonneg _
  have h5 : ((K : ℤ) + 1) * δ < ((K : ℤ) + 1) * p := by linarith
  have h6 : ((K : ℤ) + 1) * (-δ) < ((K : ℤ) + 1) * p := by linarith
  have hδlt : δ < (p : ℤ) := lt_of_mul_lt_mul_left h5 hK1.le
  have hδgt : -(p : ℤ) < δ := by
    have := lt_of_mul_lt_mul_left h6 hK1.le
    linarith
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · exfalso
      have h7 : t ≤ -1 := by omega
      have h8 : (p : ℤ) * t ≤ (p : ℤ) * (-1) := mul_le_mul_of_nonneg_left h7 hp'.le
      rw [← ht] at h8
      linarith
    · exact h1
    · exfalso
      have h7 : (1:ℤ) ≤ t := by omega
      have h8 : (p : ℤ) * 1 ≤ (p : ℤ) * t := mul_le_mul_of_nonneg_left h7 hp'.le
      rw [← ht] at h8
      linarith
  have hδ0 : δ = 0 := by rw [ht, ht0, mul_zero]
  have hr : c.1 = c'.1 := by
    have : (c.1 : ℤ) = c'.1 := by rw [hδ] at hδ0; linarith
    exact_mod_cast this
  have ha : c.2.1 = c'.2.1 := by
    have : (c.2.1 : ℤ) = c'.2.1 := by rw [hδ0, mul_zero] at hbound; linarith
    exact_mod_cast this
  -- equal slack with equal `r, a` forces equal `b`
  have hb : c.2.2 = c'.2.2 := by
    have hJ : (n : ℤ) * d = 0 := by rw [hkey2, hδ, hr]; ring
    have hd0 : d = 0 := by
      rcases mul_eq_zero.mp hJ with h1 | h1
      · exact absurd h1 (ne_of_gt hn')
      · exact h1
    rw [hd, shJ_expand, shJ_expand, hr] at hd0
    have : (c.2.2 : ℤ) = c'.2.2 := by linarith
    exact_mod_cast this
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at hr ha hb
  rw [hr, ha, hb]

end JSP773.DSec1
