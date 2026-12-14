import JSP773.DTies

/-!
# Appendix D §4.2: the columns of the cubic construction

For `w = 3`, `x = y = 1` the columns of one parity class are the triples `(r, a, b)` with `r ≤ 3`,
`b < B` and `a` in an interval cut out by the positivity of the slack at the two limits of (1).
Writing `b' = B - 1 - b`, the two limit values are

  `I (B+1) + J A = A (b' + r - 1) - (B+1) - a (B+1)`,   `I B + J (A+1) = (A+1) b' - B r - a B`,

so for each `(r, b')` the admissible `a` form an initial segment of one parity class.  This file
counts them.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

/-- `#{a ≤ M : a ≡ p (mod 2)}`. -/
def parCount (M p : ℕ) : ℕ := if M < p then 0 else (M - p) / 2 + 1

lemma card_filter_parity (M p : ℕ) (hp : p < 2) :
    ((range (M + 1)).filter fun a => a % 2 = p).card = parCount M p := by
  classical
  induction M with
  | zero => interval_cases p <;> decide
  | succ M ih =>
      rw [range_add_one, filter_insert]
      by_cases h : (M + 1) % 2 = p
      · rw [if_pos h, card_insert_of_notMem (by simp), ih]
        unfold parCount
        split_ifs <;> omega
      · rw [if_neg h, ih]
        unfold parCount
        split_ifs <;> omega

/-! ### The column set for `w = 3`, `x = y = 1` -/

/-- Slack at the left limit of (1) for the column `(r, 0, B - 1 - b')`, as a natural number;
the real value is positive exactly when `okCol` holds. -/
def A1n (K L r b' : ℕ) : ℕ := K * (b' + r) - K - (L + 1)

/-- Slack at the right limit of (1) for the column `(r, 0, B - 1 - b')`. -/
def A2n (K L r b' : ℕ) : ℕ := (K + 1) * b' - L * r

/-- The largest `a` whose column still has positive slack throughout the interval. -/
def abnd (K L r b' : ℕ) : ℕ := min ((A1n K L r b' - 1) / (L + 1)) (A2n K L r b' / L)

/-- `(r, b')` contributes columns: both limits are nonnegative and `b` has the right parity. -/
def okCol (K L v r b' : ℕ) : Bool :=
  decide (K + L + 1 < K * (b' + r) ∧ L * r ≤ (K + 1) * b' ∧
    (L - 1 - b' + L * (3 - r)) % 2 = v % 2)

/-- The columns with a fixed `r` and `b = L - 1 - b'`. -/
def colRow (K L u v r b' : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if okCol K L v r b' then
    ((range (abnd K L r b' + 1)).filter fun a => a % 2 = (u + K * r) % 2).image
      fun a => (r, a, L - 1 - b')
  else ∅

/-- The columns of the cubic construction in the parity class `(u, v)`. -/
def genCols (K L u v : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range 4).biUnion fun r => (range L).biUnion fun b' => colRow K L u v r b'

/-- The number of those columns, as a sum of `4 * L` closed-form terms. -/
def ccount (K L u v : ℕ) : ℕ :=
  ∑ r ∈ range 4, ∑ b' ∈ range L,
    if okCol K L v r b' then parCount (abnd K L r b') ((u + K * r) % 2) else 0

lemma mem_colRow {K L u v r b' : ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ colRow K L u v r b' ↔ okCol K L v r b' = true ∧ c.1 = r ∧ c.2.2 = L - 1 - b' ∧
      c.2.1 ≤ abnd K L r b' ∧ c.2.1 % 2 = (u + K * r) % 2 := by
  classical
  obtain ⟨r₁, a, b⟩ := c
  by_cases h : okCol K L v r b' = true
  · rw [colRow, if_pos h, mem_image]
    constructor
    · rintro ⟨a', hmem, heq⟩
      rw [mem_filter, mem_range] at hmem
      cases heq
      exact ⟨h, rfl, rfl, Nat.lt_succ_iff.mp hmem.1, hmem.2⟩
    · rintro ⟨-, h1, h3, ha, hp⟩
      simp only at h1 h3 ha hp
      subst h1; subst h3
      exact ⟨a, by rw [mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le ha, hp⟩, rfl⟩
  · rw [colRow, if_neg h]
    simp only [notMem_empty, false_iff, not_and]
    intro hc; exact absurd hc h

lemma card_colRow (K L u v r b' : ℕ) :
    (colRow K L u v r b').card =
      if okCol K L v r b' then parCount (abnd K L r b') ((u + K * r) % 2) else 0 := by
  classical
  by_cases h : okCol K L v r b' = true
  · rw [colRow, if_pos h, if_pos h, card_image_of_injective _ (by intro a₁ a₂ ha; simpa using ha),
      card_filter_parity _ _ (Nat.mod_lt _ (by norm_num))]
  · rw [colRow, if_neg h, if_neg h, card_empty]

lemma card_genCols (K L u v : ℕ) : (genCols K L u v).card = ccount K L u v := by
  classical
  rw [genCols, ccount, card_biUnion]
  · refine sum_congr rfl fun r _ => ?_
    rw [card_biUnion]
    · exact sum_congr rfl fun b' _ => card_colRow K L u v r b'
    · intro b₁ h₁ b₂ h₂ hne
      simp only [mem_coe, mem_range] at h₁ h₂
      refine disjoint_left.2 fun c hc₁ hc₂ => ?_
      rw [mem_colRow] at hc₁ hc₂
      exact hne (by omega)
  · intro r₁ h₁ r₂ h₂ hne
    refine disjoint_left.2 fun c hc₁ hc₂ => ?_
    simp only [mem_biUnion] at hc₁ hc₂
    obtain ⟨b₁, hb₁, hc₁⟩ := hc₁
    obtain ⟨b₂, hb₂, hc₂⟩ := hc₂
    rw [mem_colRow] at hc₁ hc₂
    exact hne (by omega)

lemma mem_genCols {K L u v : ℕ} {c : ℕ × ℕ × ℕ} :
    c ∈ genCols K L u v ↔ ∃ b' < L, c.1 < 4 ∧ okCol K L v c.1 b' = true ∧
      c.2.1 ≤ abnd K L c.1 b' ∧ c.2.1 % 2 = (u + K * c.1) % 2 ∧ c.2.2 = L - 1 - b' := by
  classical
  constructor
  · intro h
    rw [genCols, mem_biUnion] at h
    obtain ⟨r, hr, h⟩ := h
    rw [mem_biUnion] at h
    obtain ⟨b', hb', h⟩ := h
    rw [mem_colRow] at h
    obtain ⟨hk, h1, h3, ha, hp⟩ := h
    subst h1
    exact ⟨b', mem_range.1 hb', mem_range.1 hr, hk, ha, hp, h3⟩
  · rintro ⟨b', hb', hr, hk, ha, hp, h3⟩
    rw [genCols, mem_biUnion]
    refine ⟨c.1, mem_range.2 hr, ?_⟩
    rw [mem_biUnion]
    exact ⟨b', mem_range.2 hb', mem_colRow.2 ⟨hk, rfl, h3, ha, hp⟩⟩

/-! ### What the columns satisfy -/

lemma okCol_iff {K L v r b' : ℕ} : okCol K L v r b' = true ↔
    K + L + 1 < K * (b' + r) ∧ L * r ≤ (K + 1) * b' ∧
      (L - 1 - b' + L * (3 - r)) % 2 = v % 2 := by
  rw [okCol, decide_eq_true_iff]

lemma A1n_cast {K L r b' : ℕ} (h : K + L + 1 < K * (b' + r)) :
    (A1n K L r b' : ℤ) = (K : ℤ) * ((b' : ℤ) + r) - K - ((L : ℤ) + 1) := by
  have : ((K * (b' + r) : ℕ) : ℤ) = (K : ℤ) * ((b' : ℤ) + r) := by push_cast; ring
  rw [A1n]
  omega

lemma A2n_cast {K L r b' : ℕ} (h : L * r ≤ (K + 1) * b') :
    (A2n K L r b' : ℤ) = ((K : ℤ) + 1) * b' - (L : ℤ) * r := by
  have h1 : (((K + 1) * b' : ℕ) : ℤ) = ((K : ℤ) + 1) * b' := by push_cast; ring
  have h2 : ((L * r : ℕ) : ℤ) = (L : ℤ) * r := by push_cast; ring
  rw [A2n]
  omega

/-- Identity (E1): the slack at the left limit of (1). -/
lemma lf_eq (K L r a b' : ℕ) (hb' : b' < L) (hk : okCol K L 0 r b' = true ∨ True) :
    Iof K 1 (r, a, L - 1 - b') * ((L : ℤ) + 1) + Jof L 3 1 (r, a, L - 1 - b') * K
      = (K : ℤ) * ((b' : ℤ) + r - 1) - ((L : ℤ) + 1) - a * ((L : ℤ) + 1) := by
  have hb : ((L - 1 - b' : ℕ) : ℤ) = (L : ℤ) - 1 - b' := by omega
  simp only [Iof, Jof, hb]
  push_cast
  ring

/-- Identity (E2): the slack at the right limit of (1). -/
lemma rt_eq (K L r a b' : ℕ) (hb' : b' < L) :
    Iof K 1 (r, a, L - 1 - b') * (L : ℤ) + Jof L 3 1 (r, a, L - 1 - b') * ((K : ℤ) + 1)
      = ((K : ℤ) + 1) * b' - (L : ℤ) * r - a * (L : ℤ) := by
  have hb : ((L - 1 - b' : ℕ) : ℤ) = (L : ℤ) - 1 - b' := by omega
  simp only [Iof, Jof, hb]
  push_cast
  ring

lemma genCols_lf {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    0 < Iof K 1 c * ((L : ℤ) + 1) + Jof L 3 1 c * K := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * (L + 1) ≤ A1n K L c.1 b' - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).1 (le_trans ha (min_le_left _ _))
  have hA1 := A1n_cast (K := K) (L := L) (r := c.1) (b' := b') g1
  have hcast : ((c.2.1 * (L + 1) : ℕ) : ℤ) = (c.2.1 : ℤ) * ((L : ℤ) + 1) := by push_cast; ring
  have hA1pos : 1 ≤ A1n K L c.1 b' := by rw [A1n]; omega
  have hkey : (c.2.1 : ℤ) * ((L : ℤ) + 1) < (A1n K L c.1 b' : ℤ) := by omega
  obtain ⟨r, a, b⟩ := c
  simp only at h3 hA1 hkey ⊢
  subst h3
  rw [lf_eq K L r a b' hb' (Or.inr trivial)]
  have : ((K : ℤ) * ((b' : ℤ) + r - 1) - ((L : ℤ) + 1)) = (A1n K L r b' : ℤ) := by
    rw [hA1]; ring
  omega

lemma genCols_rt {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    0 ≤ Iof K 1 c * (L : ℤ) + Jof L 3 1 c * ((K : ℤ) + 1) := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * L ≤ A2n K L c.1 b' :=
    (Nat.le_div_iff_mul_le hL).1 (le_trans ha (min_le_right _ _))
  have hA2 := A2n_cast (K := K) (L := L) (r := c.1) (b' := b') g2
  have hcast : ((c.2.1 * L : ℕ) : ℤ) = (c.2.1 : ℤ) * (L : ℤ) := by push_cast; ring
  have hkey : (c.2.1 : ℤ) * (L : ℤ) ≤ (A2n K L c.1 b' : ℤ) := by omega
  obtain ⟨r, a, b⟩ := c
  simp only at h3 hA2 hkey ⊢
  subst h3
  rw [rt_eq K L r a b' hb']
  omega

lemma genCols_a_lt {K L u v : ℕ} (hL : 0 < L) {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    c.2.1 < K := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨g1, g2, g3⟩ := okCol_iff.1 hk
  have hmul : c.2.1 * (L + 1) ≤ A1n K L c.1 b' - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).1 (le_trans ha (min_le_left _ _))
  have hle : K * (b' + c.1) ≤ K * (L + 2) := Nat.mul_le_mul_left K (by omega)
  have hring : K * (L + 2) = K * (L + 1) + K := by ring
  have : c.2.1 * (L + 1) < K * (L + 1) := by rw [A1n] at hmul; omega
  exact Nat.lt_of_mul_lt_mul_right this

lemma genCols_b_lt {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) : c.2.2 < L := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_r_le {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) : c.1 ≤ 3 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_parX {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    (c.2.1 + K * c.1) % 2 = u % 2 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  omega

lemma genCols_parY {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    (c.2.2 + L * (3 - c.1)) % 2 = v % 2 := by
  obtain ⟨b', hb', hr, hk, ha, hp, h3⟩ := mem_genCols.1 hc
  obtain ⟨-, -, g3⟩ := okCol_iff.1 hk
  rw [h3]; exact g3

lemma genCols_Jof {K L u v : ℕ} {c : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v) :
    -2 * (L : ℤ) ≤ Jof L 3 1 c ∧ Jof L 3 1 c ≤ 2 * (L : ℤ) - 1 := by
  have hr := genCols_r_le hc
  have hb := genCols_b_lt hc
  simp only [Jof]
  obtain ⟨r, a, b⟩ := c
  simp only at hr hb ⊢
  interval_cases r <;> push_cast <;> omega

lemma genCols_Jdet {K L u v : ℕ} {c c' : ℕ × ℕ × ℕ} (hc : c ∈ genCols K L u v)
    (hc' : c' ∈ genCols K L u v) (h : Jof L 3 1 c = Jof L 3 1 c') :
    c.1 = c'.1 ∧ c.2.2 = c'.2.2 := by
  have hr := genCols_r_le hc
  have hr' := genCols_r_le hc'
  have hb := genCols_b_lt hc
  have hb' := genCols_b_lt hc'
  simp only [Jof] at h
  obtain ⟨r, a, b⟩ := c
  obtain ⟨r', a', b'⟩ := c'
  simp only at h hr hr' hb hb' ⊢
  interval_cases r <;> interval_cases r' <;> push_cast at h <;> omega

/-! ### The §4.2 test for one pair of lengths -/

section test

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- Appendix D §4.2 for `w = 3`, `x = y = 1`: if the parity class `(u, v)` has more columns than
the row bound (5), and the slope `deg g / deg f = pp / q` has denominator `q ≥ 2 B`, then no
relation of this shape exists.  The hypothesis `Erows … < ccount …` is a closed-form inequality
in `K, L, u, v` alone, so one `decide` settles a whole pair of lengths. -/
theorem cubic_test {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {K L u v q pp : ℕ} {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hL0 : 0 < L)
    (hρL : (K : ℤ) * f.natDegree ≤ g.natDegree * ((L : ℤ) + 1))
    (hρH : (g.natDegree : ℤ) * L < ((K : ℤ) + 1) * f.natDegree)
    (hq : 0 < q) (hpq : Nat.Coprime pp q) (hmn : g.natDegree * q = f.natDegree * pp)
    (hq2 : 2 * L ≤ q)
    (hcard : Erows K L u v 3 1 1 < ccount K L u v) : False := by
  classical
  refine generic_test (𝕜 := 𝕜) (Cols := genCols K L u v) (A := K) (B := L) (q := q) (pp := pp)
    hf hg (le_refl 1) (le_refl 1) (by norm_num) (by norm_num) hlone
    (fun c hc => genCols_r_le hc) (fun c hc => genCols_a_lt hL0 hc)
    (fun c hc => genCols_b_lt hc) (fun c hc => genCols_parX hc) (fun c hc => genCols_parY hc)
    hL0 hρL hρH (fun c hc => genCols_lf hL0 hc) (fun c hc => genCols_rt hL0 hc)
    hq hpq hmn ?_ (fun c hc c' hc' h => genCols_Jdet hc hc' h) ?_
  · intro c hc c' hc'
    obtain ⟨p1, p2⟩ := genCols_Jof (K := K) (u := u) hc
    obtain ⟨p3, p4⟩ := genCols_Jof (K := K) (u := u) hc'
    have hq2' : 2 * (L : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    rw [abs_lt]
    omega
  · rw [card_genCols]
    exact hcard

end test

end JSP773.DSec1
