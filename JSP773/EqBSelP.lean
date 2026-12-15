import JSP773.EqBSplit

/-!
# Appendix B §3, case `p ≥ 2k - 2`

**Leaf of this file.** `colFam_large_p` : for `k ≥ 7`, `p = q + h`, `h ≥ 1`, `(k-1) h < q`,
`gcd(p, q) = 1` and `p ≥ 2k - 2`, the triangles (2) of B §3 provide a `ColFam k q p`.

Plan: plan_B §1.3 ("情形 p ≥ 2k−2").  Paper: B §3, "If `p ≥ 2k-2` …".

The columns.  Take the three triangles of B §3 (2):

  `T₀ = {(0, a, b) : a + b ≤ k-3}`, `T₁ = {(1, a, b) : a + b ≤ k-3}`,
  `T₂ = {(2, a, b) : a + b ≤ k-4}`, `T₃ = {(3, a, b) : a + b ≤ k-5}`.

Positivity of the slack.  Use the second form `d_{rab} = (k-3-a-b) q + ((2-r)A - 1 - b) h`
(`dslack_alt` below, worth proving first) together with `q > A h`:
* `r = 0`: `(2-r)A - 1 - b = 2A - 1 - b ≥ 2A - 1 - (k-3) = k > 0` and `k-3-a-b ≥ 0`;
* `r = 1`: `A - 1 - b ≥ A - 1 - (k-3) = 1 > 0`;
* `r = 2`: `(2-r)A - 1 - b = -1 - b`, so `d = (k-3-a-b) q - (1+b) h ≥ q - (1+b) h`
  (as `a+b ≤ k-4`), and `(1+b) h ≤ (k-3) h ≤ A h < q`;
* `r = 3`: `d = (k-3-a-b) q - (A + 1 + b) h ≥ 2q - (A+1+b) h` (as `a+b ≤ k-5`), and
  `(A + 1 + b) h ≤ (A + k - 4) h ≤ 2 A h < 2 q`.

No collisions.  Two columns of the same parity with equal slack satisfy (1):
`(a - a' - (r-r')A, b - b' + (r-r')A) = 2z(p, -q)`.  The first entry has absolute value at most
`3A + k - 3 = 4k - 6 < 2p` since `p ≥ 2k - 2`, so `z = 0`; then `a - a' = (r-r')A`, and for
`r > r'` this needs `a ≥ A = k - 1 > k - 3 ≥ a`, impossible; so `r = r'`, `a = a'`, `b = b'`.

Counting.  `|T₀| + |T₁| + |T₂| + |T₃| = (k-1)(k-2) + (k-2)(k-3)/2 + (k-3)(k-4)/2 = 2k² - 9k + 11`,
which exceeds `k²` exactly for `k ≥ 8`; then apply `colFam_of_card`.

The case `k = 7` is separate: `2k² - 9k + 11 = 46 < 49`.  Use the even–even class alone
(`A = k - 1 = 6` is even, so the parity of a column is `(a mod 2, b mod 2)`): it contains
`6 + 6 + 3 + 3 = 18` columns — the `(a, b)` with `a, b` both even and `a + b ≤ 4` (6 of them) for
`r = 0, 1`, and `a + b ≤ 3` resp. `a + b ≤ 2` (3 of them each) for `r = 2, 3` — against the
dimension `nrep 7 0 * nrep 7 0 = 4 * 4 = 16`.

Hints.
* Prove `dslack_alt` first; everything else is `omega` once the `ℤ`-arithmetic is in that form.
* The collision bound is the only place where `Nat.Coprime p q` is used (through the step
  "orthogonal to `(q, p)` and `gcd(p,q) = 1` ⟹ a multiple of `(p, -q)`"); state that step as a
  private lemma, it is shared with `EqBSelQ` and `EqBSelK`.
* For `k = 7` the explicit `Finset` can be given by `decide` on an explicit list.
* Estimated 450 lines (consider moving the shared collision lemma to a private section).
-/


noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- **Leaf (easy).** The second form of the slack, B §3: `d = (k-3-a-b) q + ((2-r)A - 1 - b) h`
with `p = q + h`.  Pure `ring`-arithmetic over `ℤ` after `Nat.cast_add`. -/
lemma dslack_alt {k q p h : ℕ} (hpq : p = q + h) (x : Col) :
    dslack k q p x =
      (((k : ℤ) - 3) - x.2.1 - x.2.2) * (q : ℤ) +
        ((2 - (x.1 : ℤ)) * ((k : ℤ) - 1) - 1 - x.2.2) * (h : ℤ) := by
  subst hpq
  simp only [dslack]
  push_cast
  ring

/-! ### The triangles of B §3 (2) -/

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

/-! ### The column set: the three triangles of B §3 (2) -/

/-- The columns of B §3 (2): `a + b ≤ k-3` for `r = 0, 1`, `a + b ≤ k-4` for `r = 2`,
`a + b ≤ k-5` for `r = 3`. -/
private def selP (k : ℕ) : Finset Col :=
  tri 0 (k - 3) ∪ tri 1 (k - 3) ∪ tri 2 (k - 4) ∪ tri 3 (k - 5)

private lemma mem_selP {k : ℕ} {x : Col} : x ∈ selP k ↔
    (x.1 = 0 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨ (x.1 = 1 ∧ x.2.1 + x.2.2 ≤ k - 3) ∨
      (x.1 = 2 ∧ x.2.1 + x.2.2 ≤ k - 4) ∨ (x.1 = 3 ∧ x.2.1 + x.2.2 ≤ k - 5) := by
  simp only [selP, Finset.mem_union, mem_tri]
  tauto

/-- The range conditions: `r ≤ 3` and `a + b + 3 ≤ k`. -/
private lemma selP_range {k : ℕ} (hk : 7 ≤ k) {x : Col} (hx : x ∈ selP k) :
    x.1 ≤ 3 ∧ x.2.1 + x.2.2 + 3 ≤ k := by
  rcases mem_selP.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ <;> omega

private lemma card_selP {k : ℕ} (hk : 7 ≤ k) :
    2 * (selP k).card =
      (k - 2) * (k - 1) + (k - 2) * (k - 1) + ((k - 3) * (k - 2) + (k - 4) * (k - 3)) := by
  have hcard : (selP k).card =
      (tri 0 (k - 3)).card + (tri 1 (k - 3)).card + (tri 2 (k - 4)).card + (tri 3 (k - 5)).card := by
    rw [selP, Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨⟨tri_disj (by norm_num), tri_disj (by norm_num)⟩, tri_disj (by norm_num)⟩),
        Finset.card_union_of_disjoint (by
          simp only [Finset.disjoint_union_left]
          exact ⟨tri_disj (by norm_num), tri_disj (by norm_num)⟩),
        Finset.card_union_of_disjoint (tri_disj (by norm_num))]
  have h0 := card_tri 0 (k - 3)
  have h1 := card_tri 1 (k - 3)
  have h2 := card_tri 2 (k - 4)
  have h3 := card_tri 3 (k - 5)
  rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega] at h0 h1
  rw [show k - 4 + 1 = k - 3 by omega, show k - 4 + 2 = k - 2 by omega] at h2
  rw [show k - 5 + 1 = k - 4 by omega, show k - 5 + 2 = k - 3 by omega] at h3
  rw [hcard]
  linarith

/-! ### Positivity of the slacks -/

private lemma selP_pos {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) : ∀ x ∈ selP k, 0 < dslack k q p x := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  have hqZ : ((k : ℤ) - 1) * (h : ℤ) < (q : ℤ) := by
    have h1 : (((k - 1) * h : ℕ) : ℤ) < ((q : ℕ) : ℤ) := Int.ofNat_lt.2 hq
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
  have hq0Z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
  have hh0Z : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  intro x hx
  rw [dslack_alt hpq]
  rcases mem_selP.1 hx with ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ | ⟨hr, hab⟩ <;> rw [hr]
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
  · -- r = 3: two units of `q` pay for `(A + 1 + b) h ≤ 2 A h < 2 q`
    push_cast
    have c1 : (0 : ℤ) ≤ (k : ℤ) - 5 - x.2.1 - x.2.2 := by omega
    have c2 : (k : ℤ) + x.2.2 ≤ 2 * ((k : ℤ) - 1) := by omega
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

/-- **B §3, case `p ≥ 2k - 2`.** Two columns of the triangles (2) in the same parity class with
the same slack coincide: the first coordinate of (1) has absolute value at most `4k - 6 < 2p`. -/
private lemma key_eq {k q p h : ℕ} (hk : 7 ≤ k) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) (hp : 2 * k - 2 ≤ p)
    {x y : Col} (hxr : x.1 ≤ 3) (hyr : y.1 ≤ 3)
    (hxa : x.2.1 + x.2.2 + 3 ≤ k) (hya : y.2.1 + y.2.2 + 3 ≤ k)
    (hpar : cpar k x = cpar k y) (hd : dslack k q p x = dslack k q p y) : x = y := by
  obtain ⟨r, a, b⟩ := x
  obtain ⟨r', a', b'⟩ := y
  simp only at hxr hyr hxa hya
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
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
    push_cast [Nat.cast_sub hk1, Nat.cast_sub hxr, Nat.cast_sub hyr]
    ring
  have heq : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) * (q : ℤ)
      + ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) * (p : ℤ) = 0 := by
    simp only [dslack] at hd
    rw [hmZ, hm'Z]
    linear_combination -hd
  have hXe : ((a : ℤ) - (a' : ℤ) - ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by omega
  have hYe : ((b : ℤ) - (b' : ℤ) + ((m : ℤ) - (m' : ℤ))) % 2 = 0 := by rw [hmn]; omega
  have hmle : m ≤ (k - 1) * 3 := by rw [← hm]; exact Nat.mul_le_mul_left _ hxr
  have hm'le : m' ≤ (k - 1) * 3 := by rw [← hm']; exact Nat.mul_le_mul_left _ hyr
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
  · -- `|X| ≥ 2p ≥ 4k - 4` is impossible: `|X| ≤ (k-3) + 3A = 4k - 6`
    omega
  · omega

/-- The 18 even–even columns of (2) at `k = 7`: `a, b` both even with `a + b ≤ 4` for `r = 0, 1`,
`a + b ≤ 3` for `r = 2` and `a + b ≤ 2` for `r = 3`. -/
private def cols7 : Finset Col :=
  {(0, 0, 0), (0, 0, 2), (0, 0, 4), (0, 2, 0), (0, 2, 2), (0, 4, 0),
   (1, 0, 0), (1, 0, 2), (1, 0, 4), (1, 2, 0), (1, 2, 2), (1, 4, 0),
   (2, 0, 0), (2, 0, 2), (2, 2, 0),
   (3, 0, 0), (3, 0, 2), (3, 2, 0)}

private lemma cols7_sub : cols7 ⊆ (selP 7).filter fun x => cpar 7 x = (0, 0) := by
  intro x hx
  fin_cases hx <;> exact Finset.mem_filter.2 ⟨mem_selP.2 (by decide), by decide⟩

/-- `k = 7`: the even–even class of (2) has 18 columns against the dimension
`nrep 7 0 * nrep 7 0 = 16`. -/
private lemma card_selP7 :
    nrep 7 0 * nrep 7 0 < ((selP 7).filter fun x => cpar 7 x = (0, 0)).card := by
  have h1 := Finset.card_le_card cols7_sub
  have h2 : cols7.card = 18 := by decide
  simp only [nrep]
  omega

/-- **Leaf (medium–hard).** B §3, case `p ≥ 2k - 2`: the three triangles of (2) give a parity
class exceeding its dimension. -/
theorem colFam_large_p {k q p h : ℕ} (hk : 7 ≤ k) (hh : 1 ≤ h) (hpq : p = q + h)
    (hq : (k - 1) * h < q) (hcop : Nat.Coprime p q) (hp : 2 * k - 2 ≤ p) :
    Nonempty (ColFam k q p) := by
  have hinj : ∀ x ∈ selP k, ∀ y ∈ selP k, cpar k x = cpar k y →
      dslack k q p x = dslack k q p y → x = y := fun x hx y hy hpar hd =>
    key_eq hk hpq hq hcop hp (selP_range hk hx).1 (selP_range hk hy).1 (selP_range hk hx).2
      (selP_range hk hy).2 hpar hd
  rcases eq_or_lt_of_le hk with h7 | h8
  · -- `k = 7`: the even–even class alone, 18 columns against the dimension 16
    subst h7
    refine ⟨{ Cols := (selP 7).filter fun x => cpar 7 x = (0, 0)
              u := 0
              v := 0
              hu := by norm_num
              hv := by norm_num
              hr := fun x hx => (selP_range hk (Finset.mem_filter.1 hx).1).1
              ha := fun x hx => by
                have := (selP_range hk (Finset.mem_filter.1 hx).1).2; omega
              hb := fun x hx => by
                have := (selP_range hk (Finset.mem_filter.1 hx).1).2; omega
              hparX := fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                simp only [cpar, Prod.mk.injEq] at h
                omega
              hparY := fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                simp only [cpar, Prod.mk.injEq] at h
                omega
              hpos := fun x hx => selP_pos hk hh hpq hq x (Finset.mem_filter.1 hx).1
              hinj := fun x hx y hy hd =>
                hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
                  ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hd
              hcard := card_selP7 }⟩
  · -- `k ≥ 8`: all four triangles, `2k² - 9k + 11 > k²`
    refine colFam_of_card (selP k) (fun x hx => (selP_range hk hx).1)
      (fun x hx => by have := (selP_range hk hx).2; omega)
      (fun x hx => by have := (selP_range hk hx).2; omega) (selP_pos hk hh hpq hq) hinj ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    have hc := card_selP (by omega : 7 ≤ j + 8)
    rw [show j + 8 - 2 = j + 6 by omega, show j + 8 - 1 = j + 7 by omega,
      show j + 8 - 3 = j + 5 by omega, show j + 8 - 4 = j + 4 by omega] at hc
    nlinarith [hc]

end JSP773.EqB
