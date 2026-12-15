import JSP773.EqBSplit

/-!
# Appendix B §3, case `k ≥ 17` and `q ≥ k + 1`

**Leaf of this file.** `colFam_big_k_q` : for `k ≥ 17`, `h = 1` (so `p = q + 1`),
`k + 1 ≤ q ≤ 2k - 4` and `gcd(p, q) = 1`, the columns of B §3 give a `ColFam k q p`.

Plan: plan_B §1.3 ("k ≥ 17 且 q ≥ k+1"), including the wording note of plan_B §1.3 (last
paragraph): *the first two triangles* means `r = 0` and `r = 1`, and *the third* is the `r = 2`
triangle.  Paper: B §3, "If `k ≥ 17` and `q ≥ k+1` …".

The columns.

  `T₀ = {(0, a, b) : a + b ≤ k-3}`,  `T₁ = {(1, a, b) : a + b ≤ k-3}`,
  `T₂' = {(2, a, b) : a + b ≤ k-4, b ≤ 3}`.

Count: `(k-1)(k-2) + (4k - 18) = k² + k - 16 > k²` for `k ≥ 17`
(`|T₂'| = (k-3) + (k-4) + (k-5) + (k-6)`, which needs `k ≥ 7`).

Positivity: as in `EqBSelP` (via `dslack_alt` and `q > A h = A`).

No collisions (B §3).  For two columns of the same parity and equal slack, (1) gives
`(a - a' - (r-r')A, b - b' + (r-r')A) = 2z(p, -q)`.
* `|r - r'| ≤ 1`: the first entry has absolute value `≤ (k-3) + A = 2k - 4 < 2p`, so `z = 0`, and
  then `a - a' = (r-r')A` with `|a - a'| ≤ k - 3 < A` forces `r = r'`, `a = a'`, `b = b'`.
* `|r - r'| = 2`: the first entry is `a - a' - 2A ∈ [-2A - (k-3), (k-3) - 2A]`, all negative, with
  absolute value `< 4p`, so `z ∈ {-1}` (`z = 0` would need `a - a' = 2A`, impossible).  Then the
  second entry gives `b - b' + 2A = -2q·z = 2q`, i.e. `b = b' + 2q - 2A ≥ 2(q - A)` for the
  column with the larger `r`, and `q ≥ k + 1 = A + 2` makes `2(q - A) ≥ 4`, which `b ≤ 3`
  excludes.

Hints.
* This is where `q ≥ k + 1` is used, and nowhere else; with `q = k` the bound is `2(q-A) = 2` and
  the argument fails — that is why `EqBSelK` exists.
* Reuse the private collision lemma of `EqBSelP` (orthogonality to `(q, p)` plus coprimality).
* Estimated 450 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- The second form of the slack (`EqBSelP.dslack_alt`, repeated here because this file does not
import `EqBSelP`): `d = (k-3-a-b) q + ((2-r)A - 1 - b) h` with `p = q + h`. -/
private lemma dslack_alt' {k q p h : ℕ} (hpq : p = q + h) (x : Col) :
    dslack k q p x =
      (((k : ℤ) - 3) - x.2.1 - x.2.2) * (q : ℤ) +
        ((2 - (x.1 : ℤ)) * ((k : ℤ) - 1) - 1 - x.2.2) * (h : ℤ) := by
  subst hpq
  simp only [dslack]
  push_cast
  ring

/-! ### The triangles of B §3

`tri r N` is the triangle `{(r, a, b) : a + b ≤ N}` and `triB k` the part `b ≤ 3` of the
`r = 2` triangle `a + b ≤ k - 4`.  (These helpers duplicate the ones of `EqBSelP`; `private`
declarations are not visible across modules.)
-/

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

private lemma tri_disj {r r' N N' : ℕ} (h : r ≠ r') : Disjoint (tri r N) (tri r' N') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h (((mem_tri.1 hx).1).symm.trans (mem_tri.1 hx').1)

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

/-- The part `b ≤ 3` of the `r = 2` triangle: `{(2, a, b) : b ≤ 3, a + b ≤ k - 4}`. -/
private def triB (k : ℕ) : Finset Col :=
  (Finset.range 4).biUnion fun b => (Finset.range (k - 3 - b)).image fun a => (2, a, b)

private lemma mem_triB {k : ℕ} {x : Col} :
    x ∈ triB k ↔ x.1 = 2 ∧ x.2.2 ≤ 3 ∧ x.2.1 + x.2.2 + 4 ≤ k := by
  obtain ⟨r, a, b⟩ := x
  simp only [triB, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, d, hd, h1, h2, h3⟩
    subst h2; subst h3
    exact ⟨h1.symm, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, by omega, a, by omega, h1.symm, rfl, rfl⟩

private lemma triB_disj {k r N : ℕ} (h : r ≠ 2) : Disjoint (tri r N) (triB k) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h (((mem_tri.1 hx).1).symm.trans (mem_triB.1 hx').1)

private lemma card_triB {k : ℕ} (hk : 7 ≤ k) :
    (triB k).card = (k - 3) + (k - 4) + (k - 5) + (k - 6) := by
  have hdisj : ((Finset.range 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun b => (Finset.range (k - 3 - b)).image fun a => (2, a, b)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨c, -, hc⟩ ⟨d, -, hd⟩
    have h2 : c = d ∧ u = v := by simpa using hc.trans hd.symm
    exact absurd h2.2 huv
  have hc : ∀ b ∈ Finset.range 4,
      ((Finset.range (k - 3 - b)).image fun a => (2, a, b)).card = k - 3 - b := by
    intro b _
    rw [Finset.card_image_of_injective _ (by intro c d hcd; simpa using hcd), Finset.card_range]
  rw [triB, Finset.card_biUnion hdisj, Finset.sum_congr rfl hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

/-! ### The column set of B §3 for `k ≥ 17`, `q ≥ k + 1` -/

/-- The two full triangles `r = 0, 1` together with the part `b ≤ 3` of the third. -/
private def selQ (k : ℕ) : Finset Col := tri 0 (k - 3) ∪ tri 1 (k - 3) ∪ triB k

private lemma mem_selQ {k : ℕ} {x : Col} : x ∈ selQ k ↔
    (x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨ (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 2 ∧ x.2.2 ≤ 3 ∧ x.2.1 + x.2.2 + 4 ≤ k) := by
  simp only [selQ, Finset.mem_union, mem_tri, mem_triB]
  tauto

private lemma selQ_range {k : ℕ} (hk : 7 ≤ k) {x : Col} (hx : x ∈ selQ k) :
    x.1 ≤ 2 ∧ x.2.1 + x.2.2 + 3 ≤ k ∧ (x.1 = 2 → x.2.2 ≤ 3) := by
  rcases mem_selQ.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hb, hab⟩ <;> omega

private lemma card_selQ {k : ℕ} (hk : 7 ≤ k) :
    2 * (selQ k).card = (k - 2) * (k - 1) + (k - 2) * (k - 1)
      + 2 * ((k - 3) + (k - 4) + (k - 5) + (k - 6)) := by
  have hcard : (selQ k).card =
      (tri 0 (k - 3)).card + (tri 1 (k - 3)).card + (triB k).card := by
    rw [selQ, Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨triB_disj (by norm_num), triB_disj (by norm_num)⟩),
        Finset.card_union_of_disjoint (tri_disj (by norm_num))]
  have h0 := card_tri 0 (k - 3)
  have h1 := card_tri 1 (k - 3)
  have h2 := card_triB hk
  rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega] at h0 h1
  rw [hcard]
  linarith

/-! ### Positivity of the slacks -/

private lemma selQ_pos {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) : ∀ x ∈ selQ k, 0 < dslack k q p x := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hqZ : ((k : ℤ) - 1) * (h : ℤ) < (q : ℤ) := by
    have h1 : (((k - 1) * h : ℕ) : ℤ) < ((q : ℕ) : ℤ) := Int.ofNat_lt.2 hq
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
  have hq0Z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
  have hh0Z : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  intro x hx
  rw [dslack_alt' hpq]
  rcases mem_selQ.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hb, hab⟩ <;> rw [hr]
  · -- r = 0
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 2 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  · -- r = 1
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 3 - x.2.1 - x.2.2 := by omega
    have c2 : (0 : ℤ) < 1 * ((k : ℤ) - 1) - 1 - x.2.2 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_pos c2 hh0Z]
  · -- r = 2: one unit of `q` pays for `(1 + b) h ≤ A h < q`
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 4 - x.2.1 - x.2.2 := by omega
    have c2 : (1 : ℤ) + x.2.2 ≤ (k : ℤ) - 1 := by omega
    nlinarith [mul_nonneg c1 hq0Z.le, mul_le_mul_of_nonneg_right c2 hh0Z.le, hqZ]

/-! ### No two chosen columns of the same parity have the same slack -/

/-- Orthogonality to `(q, p)` plus `gcd(p, q) = 1` makes the vector a multiple of `(p, -q)`;
both coordinates being even makes the multiple even.  This is step (1) of B §3. -/
private lemma collide {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 0 < p) {X Y : ℤ}
    (heq : X * (q : ℤ) + Y * (p : ℤ) = 0) (hX : X % 2 = 0) (hY : Y % 2 = 0) :
    (X = 0 ∧ Y = 0) ∨ (2 * (p : ℤ) ≤ X ∧ Y ≤ -(2 * (q : ℤ))) ∨
      (X ≤ -(2 * (p : ℤ)) ∧ 2 * (q : ℤ) ≤ Y) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hqZ : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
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
  rcases lt_trichotomy z 0 with hzn | hz0 | hzp
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -1 - z) hqZ]
  · exact Or.inl ⟨by rw [ht, hz, hz0]; ring, by rw [hY', hz, hz0]; ring⟩
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [ht, hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hpZ.le]
    · rw [hY', hz]; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - 1) hqZ]

/-- **B §3, case `k ≥ 17`, `q ≥ k + 1`.** Two of the chosen columns in the same parity class with
the same slack coincide.  For `|r - r'| ≤ 1` the first coordinate of (1) is too small; for
`|r - r'| = 2` the second coordinate forces `b ≥ 2(q - A) ≥ 4` on the `r = 2` column, which
`b ≤ 3` excludes. -/
private lemma key_eq_q {k q p : ℕ} (hk : 17 ≤ k) (hpq : p = q + 1) (hq1 : k + 1 ≤ q)
    (hcop : Nat.Coprime p q) {x y : Col} (hxr : x.1 ≤ 2) (hyr : y.1 ≤ 2)
    (hxa : x.2.1 + x.2.2 + 3 ≤ k) (hya : y.2.1 + y.2.2 + 3 ≤ k)
    (hxb : x.1 = 2 → x.2.2 ≤ 3) (hyb : y.1 = 2 → y.2.2 ≤ 3)
    (hpar : cpar k x = cpar k y) (hd : dslack k q p x = dslack k q p y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  simp only at hxr hyr hxa hya hxb hyb
  have hp0 : 0 < p := by omega
  have hk1 : (1 : ℕ) ≤ k := by omega
  have hpar' := hpar
  simp only [cpar, Prod.mk.injEq] at hpar'
  obtain ⟨hpar1, hpar2⟩ := hpar'
  obtain ⟨m, hm⟩ : ∃ m, (k - 1) * r = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (k - 1) * r' = m' := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (k - 1) * (3 - r) = n := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', (k - 1) * (3 - r') = n' := ⟨_, rfl⟩
  rw [hm, hm'] at hpar1
  rw [hn, hn'] at hpar2
  have hmZ : (m : ℤ) = ((k : ℤ) - 1) * (r : ℤ) := by
    rw [← hm]; push_cast [Nat.cast_sub hk1]; ring
  have hm'Z : (m' : ℤ) = ((k : ℤ) - 1) * (r' : ℤ) := by
    rw [← hm']; push_cast [Nat.cast_sub hk1]; ring
  have hmn : (m : ℤ) - (m' : ℤ) = (n' : ℤ) - (n : ℤ) := by
    rw [← hm, ← hm', ← hn, ← hn']
    push_cast [Nat.cast_sub hk1, Nat.cast_sub (show r ≤ 3 by omega),
      Nat.cast_sub (show r' ≤ 3 by omega)]
    ring
  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (q : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * (p : ℤ) = 0 := by
    simp only [dslack] at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hmle : m ≤ (k - 1) * 2 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hm'le : m' ≤ (k - 1) * 2 := by rw [← hm']; exact Nat.mul_le_mul_left _ hyr
  -- either the column is not in the third triangle (so `m ≤ A`), or its `b` is at most 3
  have hmb : m ≤ k - 1 ∨ b ≤ 3 := by
    rcases Nat.lt_or_ge r 2 with hr | hr
    · refine Or.inl ?_
      calc m = (k - 1) * r := hm.symm
        _ ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = k - 1 := by ring
    · exact Or.inr (hxb (by omega))
  have hm'b : m' ≤ k - 1 ∨ b' ≤ 3 := by
    rcases Nat.lt_or_ge r' 2 with hr | hr
    · refine Or.inl ?_
      calc m' = (k - 1) * r' := hm'.symm
        _ ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = k - 1 := by ring
    · exact Or.inr (hyb (by omega))
  rcases collide hcop hp0 heq hXe hYe with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `z = 0`: the vector of (1) vanishes, and `A ∣ a - a'` with `|a - a'| ≤ k - 3 < A`
    have hdvd : ((k : ℤ) - 1) ∣ ((a : ℤ) - (a' : ℤ)) :=
      ⟨(r : ℤ) - (r' : ℤ), by rw [hmZ, hm'Z] at h1; linear_combination h1⟩
    have haa : (a : ℤ) - (a' : ℤ) = 0 :=
      Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    have hmm : m = m' := by omega
    have hrr : r = r' :=
      Nat.eq_of_mul_eq_mul_left (show 0 < k - 1 by omega) (by rw [hm, hm']; exact hmm)
    subst hrr
    have e2 : a = a' := by omega
    subst e2
    have e3 : b = b' := by omega
    subst e3
    rfl
  · -- `z = 1`: either the first coordinate is too small, or `b' ≥ 2(q - A) ≥ 4 > 3`
    rcases hm'b with hcase | hcase <;> omega
  · -- `z = -1`: the mirror image
    rcases hmb with hcase | hcase <;> omega

/-- **Leaf (medium–hard).** B §3, case `k ≥ 17`, `q ≥ k + 1`, `p = q + 1`. -/
theorem colFam_big_k_q {k q p : ℕ} (hk : 17 ≤ k) (hpq : p = q + 1) (hq1 : k + 1 ≤ q)
    (hq2 : q ≤ 2 * k - 4) (hcop : Nat.Coprime p q) : Nonempty (ColFam k q p) := by
  have hk7 : 7 ≤ k := by omega
  have hq : (k - 1) * 1 < q := by omega
  refine colFam_of_card (selQ k) (fun x hx => by have := (selQ_range hk7 hx).1; omega)
    (fun x hx => by have := (selQ_range hk7 hx).2.1; omega)
    (fun x hx => by have := (selQ_range hk7 hx).2.1; omega)
    (selQ_pos hk7 le_rfl hpq hq)
    (fun x hx y hy hpar hd =>
      key_eq_q hk hpq hq1 hcop (selQ_range hk7 hx).1 (selQ_range hk7 hy).1
        (selQ_range hk7 hx).2.1 (selQ_range hk7 hy).2.1 (selQ_range hk7 hx).2.2
        (selQ_range hk7 hy).2.2 hpar hd) ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 17 := ⟨k - 17, by omega⟩
  have hc := card_selQ (by omega : 7 ≤ j + 17)
  rw [show j + 17 - 2 = j + 15 by omega, show j + 17 - 1 = j + 16 by omega,
    show j + 17 - 3 = j + 14 by omega, show j + 17 - 4 = j + 13 by omega,
    show j + 17 - 5 = j + 12 by omega, show j + 17 - 6 = j + 11 by omega] at hc
  nlinarith [hc]

end JSP773.EqB
