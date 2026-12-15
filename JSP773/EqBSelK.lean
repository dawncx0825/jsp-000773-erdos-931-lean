import JSP773.EqBSplit

/-!
# Appendix B §3, case `k ≥ 17` and `q = k`

**Leaf of this file.** `colFam_big_k_eq` : for `k ≥ 17`, `q = k`, `p = k + 1`, the columns of
B §3 give a `ColFam k q p`.

Plan: plan_B §1.3 ("k ≥ 17 且 q = k").  Paper: B §3, "If `k ≥ 17` and `q = k` …".

The columns.

  `T₀ = {(0, a, b) : a + b ≤ k-3}`,  `T₁ = {(1, a, b) : a + b ≤ k-3}`,
  `E₀ = {(0, a, b) : a + b = k-2, b ≤ k-4}`,
  `T₂'' = {(2, a, b) : a + b ≤ k-4, b ≤ 1}`,
  `T₃'' = {(3, a, b) : a + b ≤ k-5, b ≤ 1, a ≤ k-6}`.

Count: `(k-1)(k-2) + (k-3) + (2k-7) + (2k-10) = k² + 2k - 18 > k²` for `k ≥ 10`.

Positivity.  For `T₀, T₁, T₂'', T₃''` as in `EqBSelP` (`h = 1`, `q = k > A = k-1`).  For the extra
layer `E₀`, `dslack_alt` with `a + b = k - 2` gives `d = -q + (2A - 1 - b) h = k - 3 - b`
(using `q = k`, `h = 1`, `A = k-1`), which is `> 0` exactly because `b ≤ k - 4`.

No collisions (B §3).  Same scheme as `EqBSelQ`; the extra `r = 0` layer only enlarges the range of
`a + b` to `k - 2`, so the first entry of (1) is bounded by `(k-2) + jA` for a difference `j` in
`r`:
* `j ≤ 1`: `|first entry| ≤ (k-2) + A = 2k - 3 < 2p = 2k + 2`, so `z = 0` and the triples agree.
* `j = 2`: `z = -1` forces `b - b' + 2A = 2q = 2k`, i.e. `b ≥ 2(q - A) = 2` for the `r = 2` column,
  excluded by `b ≤ 1`.
* `j = 3`: the first entry is negative with absolute value `< 4p`, so `z = -1`, which forces
  `a ≥ 3A - 2p = k - 5` for the `r = 3` column, excluded by `a ≤ k - 6`.

Hints.
* Note the asymmetry: the layer `E₀` is added only for `r = 0`, so the parity classes it meets are
  those of `a + b = k - 2`.  Check the collision argument for pairs *inside* `T₀ ∪ E₀` as well
  (`j = 0`, where it is immediate: `z = 0` gives `a = a'`, `b = b'`).
* `gcd(p, q) = gcd(k+1, k) = 1` is automatic here.
* Estimated 500 lines.

## How it is done here

The five pieces are realised as seven `Finset`s: two triangles `tri 0 (k-3)`, `tri 1 (k-3)`, the
layer `lay k = {(0, k-2-b, b) : b < k-3}`, and four single rows `row r b₀ M = {(r, a, b₀) : a < M}`
(`b₀ = 0, 1` for `r = 2, 3`), whose cardinalities are literal.  The collision argument is run
uniformly: `collideZ` produces the integer `z` of (1), the range `-4k+5 ≤ X ≤ k-2` of the first
entry pins `z ∈ {0, -1}`, and then `interval_cases` on `r`, `r'` makes every remaining constraint
linear, so `omega` finishes all ten pairs in both branches.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-! ### The slack at `q = k`, `p = k + 1` -/

/-- The slack for `q = k`, `p = k + 1`: `d = A(k + 2 - r) - 2k - 1 - a k - b (k+1)`. -/
private lemma dslackK (k : ℕ) (x : Col) :
    dslack k k (k + 1) x =
      ((k : ℤ) - 1) * ((k : ℤ) + 2 - (x.1 : ℤ)) - 2 * (k : ℤ) - 1
        - (x.2.1 : ℤ) * (k : ℤ) - (x.2.2 : ℤ) * ((k : ℤ) + 1) := by
  simp only [dslack]
  push_cast
  ring

/-! ### Building blocks: triangles, rows, and the extra layer -/

/-- The triangle `{(r, a, b) : a + b ≤ N}`. -/
private def tri (r N : ℕ) : Finset Col :=
  (Finset.range (N + 1)).biUnion fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)

private lemma mem_tri {r N : ℕ} {x : Col} : x ∈ tri r N ↔ x.1 = r ∧ x.2.1 + x.2.2 ≤ N := by
  obtain ⟨r', a, b⟩ := x
  simp only [tri, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, by omega, b, by omega, h1.symm, rfl, rfl⟩

private lemma sum_tri (N : ℕ) :
    2 * ∑ a ∈ Finset.range (N + 1), (N + 1 - a) = (N + 1) * (N + 2) := by
  induction N with
  | zero => simp
  | succ M ih =>
    have h : ∑ a ∈ Finset.range (M + 1), (M + 1 + 1 - a)
        = (∑ a ∈ Finset.range (M + 1), (M + 1 - a)) + (M + 1) := by
      have hc : ∀ a ∈ Finset.range (M + 1), M + 1 + 1 - a = (M + 1 - a) + 1 := by
        intro a ha
        simp only [Finset.mem_range] at ha
        omega
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, h, show M + 1 + 1 - (M + 1) = 1 from by omega,
      show (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + (2 * (M + 1) + 2) from by ring]
    linarith [ih]

private lemma card_tri (r N : ℕ) : 2 * (tri r N).card = (N + 1) * (N + 2) := by
  have hdisj : ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun a => (Finset.range (N + 1 - a)).image fun b => (r, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : u = v ∧ c = d := by simpa using hc.trans hd.symm
    exact absurd h2.1 huv
  have hc : ∀ a ∈ Finset.range (N + 1),
      ((Finset.range (N + 1 - a)).image fun b => (r, a, b)).card = N + 1 - a := by
    intro a _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [tri, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  exact sum_tri N

/-- A single row `{(r, a, b₀) : a < M}`. -/
private def row (r b₀ M : ℕ) : Finset Col := (Finset.range M).image fun a => (r, a, b₀)

private lemma mem_row {r b₀ M : ℕ} {x : Col} :
    x ∈ row r b₀ M ↔ x.1 = r ∧ x.2.2 = b₀ ∧ x.2.1 < M := by
  obtain ⟨r', a, b⟩ := x
  simp only [row, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', h1, h2, h3⟩
    subst h2
    exact ⟨h1.symm, h3.symm, ha'⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, h3, h1.symm, rfl, h2.symm⟩

private lemma card_row (r b₀ M : ℕ) : (row r b₀ M).card = M := by
  have hinj : Function.Injective (fun a : ℕ => ((r, a, b₀) : Col)) := by
    intro c d hcd
    have h := congrArg (fun z : Col => z.2.1) hcd
    simpa using h
  rw [row, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The extra layer of B §3 for `q = k`: `{(0, a, b) : a + b = k - 2, b ≤ k - 4}`. -/
private def lay (k : ℕ) : Finset Col := (Finset.range (k - 3)).image fun b => (0, k - 2 - b, b)

private lemma mem_lay {k : ℕ} {x : Col} :
    x ∈ lay k ↔ x.1 = 0 ∧ x.2.2 < k - 3 ∧ x.2.1 = k - 2 - x.2.2 := by
  obtain ⟨r, a, b⟩ := x
  simp only [lay, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', h1, h2, h3⟩
    subst h3
    exact ⟨h1.symm, hb', h2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, h2, h1.symm, h3.symm, rfl⟩

private lemma card_lay (k : ℕ) : (lay k).card = k - 3 := by
  have hinj : Function.Injective (fun b : ℕ => ((0, k - 2 - b, b) : Col)) := by
    intro c d hcd
    have h := congrArg (fun z : Col => z.2.2) hcd
    simpa using h
  rw [lay, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma disj_of_mem {A B : Finset Col} (h : ∀ x : Col, x ∈ A → x ∈ B → False) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h x hx hx'

/-! ### The column set of B §3 for `q = k` -/

/-- The columns of B §3, case `q = k`: the two triangles `a + b ≤ k-3` for `r = 0, 1`, the layer
`a + b = k - 2`, `b ≤ k - 4` for `r = 0`, the rows `b = 0, 1` of `a + b ≤ k-4` for `r = 2`, and the
rows `b = 0, 1` of `a + b ≤ k-5`, `a ≤ k-6` for `r = 3`. -/
private def selK (k : ℕ) : Finset Col :=
  tri 0 (k - 3) ∪ lay k ∪ tri 1 (k - 3) ∪ row 2 0 (k - 3) ∪ row 2 1 (k - 4) ∪
    row 3 0 (k - 5) ∪ row 3 1 (k - 5)

private lemma mem_selK {k : ℕ} {x : Col} : x ∈ selK k ↔
    ((((((x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 0 ∧ x.2.2 < k - 3 ∧ x.2.1 = k - 2 - x.2.2)) ∨
      (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3)) ∨
      (x.1 = 2 ∧ x.2.2 = 0 ∧ x.2.1 < k - 3)) ∨
      (x.1 = 2 ∧ x.2.2 = 1 ∧ x.2.1 < k - 4)) ∨
      (x.1 = 3 ∧ x.2.2 = 0 ∧ x.2.1 < k - 5)) ∨
      (x.1 = 3 ∧ x.2.2 = 1 ∧ x.2.1 < k - 5) := by
  simp only [selK, Finset.mem_union, mem_tri, mem_lay, mem_row]

/-- The uniform range facts used by the collision argument. -/
private lemma selK_range {k : ℕ} (hk : 17 ≤ k) {x : Col} (hx : x ∈ selK k) :
    x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 2 ≤ k ∧ (x.1 ≤ 1 ∨ x.2.2 ≤ 1) ∧ (x.1 ≤ 2 ∨ x.2.1 + 6 ≤ k) := by
  rcases mem_selK.1 hx with ((((((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) |
    ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> omega

/-! ### Positivity of the slacks -/

private lemma selK_pos {k : ℕ} (hk : 17 ≤ k) : ∀ x ∈ selK k, 0 < dslack k k (k + 1) x := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hkZ : (17 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  intro x hx
  rw [dslackK]
  rcases mem_selK.1 hx with ((((((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) |
    ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> rw [h1] <;> push_cast
  · -- `r = 0`, `a + b ≤ k - 3`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 3) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 3 := by omega
    nlinarith [hm, hb]
  · -- the layer `a + b = k - 2`, `b ≤ k - 4`
    have hs : (x.2.1 : ℤ) + (x.2.2 : ℤ) = (k : ℤ) - 2 := by omega
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) = ((k : ℤ) - 2) * (k : ℤ) := by rw [hs]
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 4 := by omega
    nlinarith [hm, hb]
  · -- `r = 1`, `a + b ≤ k - 3`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 3) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ (k : ℤ) - 3 := by omega
    nlinarith [hm, hb]
  · -- `r = 2`, `b = 0`, `a ≤ k - 4`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 4) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  · -- `r = 2`, `b = 1`, `a ≤ k - 5`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 4) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  · -- `r = 3`, `b = 0`, `a ≤ k - 6`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 5) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]
  · -- `r = 3`, `b = 1`, `a ≤ k - 6`
    have hm : ((x.2.1 : ℤ) + (x.2.2 : ℤ)) * (k : ℤ) ≤ ((k : ℤ) - 5) * (k : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) hk0
    have hb : (x.2.2 : ℤ) ≤ 1 := by omega
    nlinarith [hm, hb]

/-! ### Counting -/

private lemma card_selK (j : ℕ) :
    2 * (selK (j + 17)).card = 2 * ((j + 17) * (j + 17)) + 4 * j + 32 := by
  have h1 : (selK (j + 17)).card =
      (tri 0 (j + 14)).card + (lay (j + 17)).card + (tri 1 (j + 14)).card +
        (row 2 0 (j + 14)).card + (row 2 1 (j + 13)).card + (row 3 0 (j + 12)).card +
        (row 3 1 (j + 12)).card := by
    simp only [selK, show j + 17 - 3 = j + 14 from by omega, show j + 17 - 4 = j + 13 from by omega,
      show j + 17 - 5 = j + 12 from by omega]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    all_goals
      refine disj_of_mem fun x hA hB => ?_
    all_goals
      simp only [Finset.mem_union, mem_tri, mem_lay, mem_row] at hA hB
    all_goals omega
  have h2 := card_tri 0 (j + 14)
  have h3 := card_tri 1 (j + 14)
  have h4 := card_lay (j + 17)
  rw [show j + 17 - 3 = j + 14 from by omega] at h4
  have h5 := card_row 2 0 (j + 14)
  have h6 := card_row 2 1 (j + 13)
  have h7 := card_row 3 0 (j + 12)
  have h8 := card_row 3 1 (j + 12)
  rw [h1, h4, h5, h6, h7, h8]
  nlinarith [h2, h3]

/-! ### No two chosen columns of the same parity have the same slack -/

/-- Orthogonality to `(q, p)` plus `gcd(p, q) = 1` makes the vector a multiple of `(p, -q)`;
both coordinates being even makes the multiple even.  This is step (1) of B §3, in the form that
exposes the integer `z` (the `r`-difference `3` needs `z` itself, not just its sign). -/
private lemma collideZ {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {X Y : ℤ}
    (heq : X * (q : ℤ) + Y * (p : ℤ) = 0) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    ∃ z : ℤ, X = 2 * z * (p : ℤ) ∧ Y = -(2 * z * (q : ℤ)) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hcop
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ X :=
    hcopZ.dvd_of_dvd_mul_right ⟨-Y, by linear_combination heq⟩
  have hY' : Y = -((q : ℤ) * t) := by
    have h2 : (p : ℤ) * ((q : ℤ) * t + Y) = 0 := by rw [ht] at heq; linear_combination heq
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpZ.ne'
    · linarith
  have htev : t % 2 = 0 := by
    by_contra hodd
    have hpe : (p : ℤ) % 2 = 0 := by
      have hev : Even ((p : ℤ) * t) := by rw [← ht]; exact Int.even_iff.2 hX
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have hqe : (q : ℤ) % 2 = 0 := by
      obtain ⟨c, hc⟩ := Int.even_iff.2 hY
      have hev : Even ((q : ℤ) * t) :=
        ⟨-c, by rw [show (q : ℤ) * t = -Y from by rw [hY']; ring, hc]; ring⟩
      rcases Int.even_mul.1 hev with hh | hh
      · exact Int.even_iff.1 hh
      · exact absurd (Int.even_iff.1 hh) (by omega)
    have h2 : (2 : ℕ) ∣ Nat.gcd p q := Nat.dvd_gcd (by omega) (by omega)
    rw [Nat.Coprime] at hcop
    omega
  obtain ⟨z, hz⟩ : ∃ z, t = 2 * z := ⟨t / 2, by omega⟩
  exact ⟨z, by rw [ht, hz]; ring, by rw [hY', hz]; ring⟩

/-- **B §3, case `k ≥ 17`, `q = k`.** Two chosen columns of the same parity with the same slack
coincide; stated for `r' ≤ r`, which is all the asymmetric constraints (`b ≤ 1` for `r ≥ 2`,
`a ≤ k - 6` for `r = 3`) are needed for. -/
private lemma key_eq_aux {k : ℕ} (hk : 17 ≤ k) {r a b r' a' b' : ℕ}
    (hrr : r' ≤ r) (hxr : r ≤ 3) (hyr : r' ≤ 3)
    (hxa : a + b + 2 ≤ k) (hya : a' + b' + 2 ≤ k)
    (hb2 : r ≤ 1 ∨ b ≤ 1) (ha3 : r ≤ 2 ∨ a + 6 ≤ k)
    (hp1 : (a + (k - 1) * r) % 2 = (a' + (k - 1) * r') % 2)
    (hp2 : (b + (k - 1) * (3 - r)) % 2 = (b' + (k - 1) * (3 - r')) % 2)
    (hd : dslack k k (k + 1) (r, a, b) = dslack k k (k + 1) (r', a', b')) :
    r = r' ∧ a = a' ∧ b = b' := by
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hkZ : (17 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  -- name the `ℕ`-products, as in `EqBSelP.key_eq`
  obtain ⟨m, hm⟩ : ∃ m, (k - 1) * r = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * r' = m' := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (k - 1) * (3 - r) = n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', (k - 1) * (3 - r') = n' := ⟨_, rfl⟩
  rw [hm, hm'] at hp1
  rw [hn, hn'] at hp2
  have hmZ : (m : ℤ) = ((k : ℤ) - 1) * (r : ℤ) := by
    rw [← hm]; push_cast [Nat.cast_sub hk1]; ring
  have hm'Z : (m' : ℤ) = ((k : ℤ) - 1) * (r' : ℤ) := by
    rw [← hm']; push_cast [Nat.cast_sub hk1]; ring
  have hmn : (m : ℤ) - (m' : ℤ) = (n' : ℤ) - (n : ℤ) := by
    rw [← hm, ← hm', ← hn, ← hn']
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hxr, Nat.cast_sub hyr]
    ring
  have hmle : m ≤ (k - 1) * 3 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hmm' : m' ≤ m := by rw [← hm, ← hm']; exact Nat.mul_le_mul_left _ hrr
  -- the vector (1) of B §3
  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (k : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * ((k : ℤ) + 1) = 0 := by
    rw [dslackK, dslackK] at hd
    push_cast at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hcop : Nat.Coprime (k + 1) k := by
    have h1 : Nat.Coprime 1 k := Nat.coprime_one_left k
    have h2 : Nat.Coprime (1 + k) k := Nat.coprime_add_self_left.mpr h1
    rwa [Nat.add_comm 1 k] at h2
  have heq' : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * ((k : ℕ) : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * ((k + 1 : ℕ) : ℤ) = 0 := by
    push_cast
    linear_combination heq
  obtain ⟨z, hXz, hYz⟩ := collideZ (p := k + 1) (q := k) hcop (by omega) heq' hXe hYe
  push_cast at hXz hYz
  -- the range of the first entry pins `z` to `0` or `-1`
  have hXub : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) ≤ (k : ℤ) - 2 := by omega
  have hXlb : -(4 * (k : ℤ)) + 5 ≤ (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) := by omega
  have hz : z = 0 ∨ z = -1 := by
    rcases le_or_gt z (-2) with hz2 | hz2
    · exfalso
      have h1 : 2 * z * ((k : ℤ) + 1) ≤ -4 * ((k : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by linarith)
      linarith [hXz, hXlb, h1]
    · rcases le_or_gt 1 z with hz1 | hz1
      · exfalso
        have h1 : 2 * 1 * ((k : ℤ) + 1) ≤ 2 * z * ((k : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by linarith)
        linarith [hXz, hXub, h1]
      · omega
  rcases hz with rfl | rfl
  · -- `z = 0`: the vector of (1) vanishes, so `r = r'` and the triples agree
    have hX0 : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) = 0 := by rw [hXz]; ring
    have hY0 : (b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ)) = 0 := by rw [hYz]; ring
    clear hXz hYz heq heq' hXe hYe hmZ hm'Z hmn hp1 hp2 hd hXub hXlb
    rcases hb2 with hb2 | hb2 <;> rcases ha3 with ha3 | ha3 <;>
      interval_cases r <;> interval_cases r' <;> omega
  · -- `z = -1`: `r - r' = 2` forces `b ≥ 2`, `r - r' = 3` forces `a ≥ k - 5`
    have hX0 : (a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ)) = -2 * (k : ℤ) - 2 := by rw [hXz]; ring
    have hY0 : (b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ)) = 2 * (k : ℤ) := by rw [hYz]; ring
    clear hXz hYz heq heq' hXe hYe hmZ hm'Z hmn hp1 hp2 hd hXub hXlb
    rcases hb2 with hb2 | hb2 <;> rcases ha3 with ha3 | ha3 <;>
      interval_cases r <;> interval_cases r' <;> omega

private lemma key_eq {k : ℕ} (hk : 17 ≤ k) {x y : Col}
    (hx : x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 2 ≤ k ∧ (x.1 ≤ 1 ∨ x.2.2 ≤ 1) ∧ (x.1 ≤ 2 ∨ x.2.1 + 6 ≤ k))
    (hy : y.1 ≤ 3 ∧ y.2.1 + y.2.2 + 2 ≤ k ∧ (y.1 ≤ 1 ∨ y.2.2 ≤ 1) ∧ (y.1 ≤ 2 ∨ y.2.1 + 6 ≤ k))
    (hpar : cpar k x = cpar k y) (hd : dslack k k (k + 1) x = dslack k k (k + 1) y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  obtain ⟨hxr, hxa, hxb, hx3⟩ := hx
  obtain ⟨hyr, hya, hyb, hy3⟩ := hy
  simp only [cpar, Prod.mk.injEq] at hpar
  obtain ⟨hp1, hp2⟩ := hpar
  rcases le_total r' r with hrr | hrr
  · obtain ⟨e1, e2, e3⟩ := key_eq_aux (r := r) (a := a) (b := b) (r' := r') (a' := a') (b' := b')
      hk hrr hxr hyr hxa hya hxb hx3 hp1 hp2 hd
    rw [e1, e2, e3]
  · obtain ⟨e1, e2, e3⟩ := key_eq_aux (r := r') (a := a') (b := b') (r' := r) (a' := a) (b' := b)
      hk hrr hyr hxr hya hxa hyb hy3 hp1.symm hp2.symm hd.symm
    rw [e1, e2, e3]

/-- **Leaf (hard).** B §3, case `k ≥ 17`, `q = k`, `p = k + 1`. -/
theorem colFam_big_k_eq {k q p : ℕ} (hk : 17 ≤ k) (hq : q = k) (hp : p = k + 1) :
    Nonempty (ColFam k q p) := by
  rw [hq, hp]
  refine colFam_of_card (selK k) (fun x hx => (selK_range hk hx).1)
    (fun x hx => by have h := (selK_range hk hx).2.1; omega)
    (fun x hx => by have h := (selK_range hk hx).2.1; omega)
    (selK_pos hk)
    (fun x hx y hy hpar hd => key_eq hk (selK_range hk hx) (selK_range hk hy) hpar hd) ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 17 := ⟨k - 17, by omega⟩
  have hc := card_selK j
  linarith [hc]

end JSP773.EqB
