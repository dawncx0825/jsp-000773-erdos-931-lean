import JSP773.DCut31

/-!
# Appendix D §3.1: the four arithmetic hypotheses of `no_relation_three`

`JSP773.DSec1.no_relation_three` reduces §3.1 to four statements in `(k, ℓ, m, n, p, q)` alone,
where `m = deg f`, `n = deg g` and `ρ = n/m = p/q` in lowest terms.  This file proves all four.

* `hX_of_width` / `hY_of_width` — the two weight conditions.  The `X` weight of the tower at step
  `t` is `a + 3t - k r + 4 - k`, and the `Y` weight is `b + 3t + ℓ r - 4ℓ + 4`; both are nonzero
  on the whole box exactly when the box is short enough:
  `A₀ + 3 s₀ + 10 ≤ k` and `B₀ + 3 s₀ + 10 ≤ ℓ`.  **These bounds are sharp** (see the module note
  below), so the caller may not take `A₀ = k`.
* `slice_card_le` — one row of a level set of the exponent inside the box carries at most
  `(A₀ - 1)/p + 1` monomials, which is `hslice` with `s₀ = (A₀ - 1)/p + 1`.
* `hcut_of_cut` — the cut in its integer form gives the hypothesis `hcut`, and `hcut_of_cut_row`
  gives the weaker row-restricted form (`j ≤ 3`) that `no_relation_three`'s own proof uses.
* `int_cut_of_real` — the bridge from Peilin's real cut (8) to the integer form of the cut.

## Sharpness of the two weight conditions

For `r = 0` the `X` weight is `a + 3t + 4 - k`, and `{a + 3t : a < A₀, t < 3 + s₀}` is all of
`[0, A₀ + 3 s₀ + 5]` as soon as `A₀ ≥ 3`.  So for `A₀ ≥ 3` the condition `hX` of
`no_relation_three` holds **iff** `k ≥ A₀ + 3 s₀ + 10` (`k ≥ 4`, which §3.1 has).  Likewise `hY`
at `r = 3` is `b + 3t + 4 - ℓ`, so for `B₀ ≥ 3` it holds iff `ℓ ≥ B₀ + 3 s₀ + 10`.
Concretely, at `k = A₀ = 110`, `s₀ = 1`, `hX` fails at `(a, r, t) = (106, 0, 0)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset

/-! ### The two weight conditions -/

/-- **`hX` of `no_relation_three`.**  The `X` weight `a + 3t - k r + 4 - k` of the tower never
vanishes on a box of width `A₀` with `A₀ + 3 s₀ + 10 ≤ k`: the positive part `a + 3t + 4` is at
most `A₀ + 3 s₀ + 9`, and `k (r + 1) ≥ k` exceeds it. -/
theorem hX_of_width {k A₀ s₀ : ℕ} (hk : A₀ + 3 * s₀ + 10 ≤ k) :
    ∀ a : ℕ, a < A₀ → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + s₀ →
      (a : ℤ) + 3 * t - (k : ℤ) * r + 4 - k ≠ 0 := by
  intro a ha r _ t ht h
  have hkr : (0 : ℤ) ≤ (k : ℤ) * r := mul_nonneg (by positivity) (by positivity)
  have h1 : (a : ℤ) + 1 ≤ (A₀ : ℤ) := by exact_mod_cast ha
  have h2 : (t : ℤ) + 1 ≤ 3 + (s₀ : ℤ) := by exact_mod_cast ht
  have h3 : (A₀ : ℤ) + 3 * s₀ + 10 ≤ (k : ℤ) := by exact_mod_cast hk
  linarith

/-- **`hY` of `no_relation_three`.**  The `Y` weight `b + 3t + ℓ r - 4ℓ + 4` never vanishes on a
box of height `B₀` with `B₀ + 3 s₀ + 10 ≤ ℓ`: with `r ≤ 3` the negative part `ℓ (4 - r)` is at
least `ℓ`, which exceeds `b + 3t + 4 ≤ B₀ + 3 s₀ + 9`. -/
theorem hY_of_width {ℓ B₀ s₀ : ℕ} (hl : B₀ + 3 * s₀ + 10 ≤ ℓ) :
    ∀ b : ℕ, b < B₀ → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + s₀ →
      (b : ℤ) + 3 * t + (ℓ : ℤ) * r - 4 * ℓ + 4 ≠ 0 := by
  intro b hb r hr t ht h
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast hr
  have hl0 : (0 : ℤ) ≤ (ℓ : ℤ) := by positivity
  have hmul : (ℓ : ℤ) * r ≤ 3 * (ℓ : ℤ) := by nlinarith
  have h1 : (b : ℤ) + 1 ≤ (B₀ : ℤ) := by exact_mod_cast hb
  have h2 : (t : ℤ) + 1 ≤ 3 + (s₀ : ℤ) := by exact_mod_cast ht
  have h3 : (B₀ : ℤ) + 3 * s₀ + 10 ≤ (ℓ : ℤ) := by exact_mod_cast hl
  linarith

/-- **The width condition is not a slack of the proof: at full width `A₀ = k` the `X` weight does
vanish.**  With `k = A₀ = 110` and `s₀ = 1`, the monomial `a = k - 4` kills it at `r = t = 0`.
So `no_relation_three` cannot be applied with `A₀ = k`. -/
theorem hX_fails_at_full_width :
    ¬ (∀ a : ℕ, a < 110 → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + 1 →
      (a : ℤ) + 3 * t - (110 : ℤ) * r + 4 - 110 ≠ 0) := by
  intro h
  exact h 106 (by norm_num) 0 (by norm_num) 0 (by norm_num) (by norm_num)

/-- The same for the `Y` weight, at `r = 3`: with `ℓ = 112`, `B₀ = 100`, `s₀ = 1` it vanishes at
`b = 99`, `t = 3`. -/
theorem hY_fails_at_full_height :
    ¬ (∀ b : ℕ, b < 100 → ∀ r : ℕ, r ≤ 3 → ∀ t : ℕ, t < 3 + 1 →
      (b : ℤ) + 3 * t + (112 : ℤ) * r - 4 * 112 + 4 ≠ 0) := by
  intro h
  exact h 99 (by norm_num) 3 (by norm_num) 3 (by norm_num) (by norm_num)

/-! ### One row of a level set: the count `hslice` -/

/-- **The columns of one row of a level set are `p` apart**, for `ρ = n/m = p/q` in lowest terms.
Equal exponent at a fixed `r` reads `m(a - a') = n(b' - b)`; multiplying by `p` and using
`m p = n q` gives `q(a - a') = p(b' - b)`, and `p, q` coprime forces `p ∣ a - a'`.  (With `m, n`
coprime this is `dvd_sub_of_expo_eq`; in general the spacing is `n / gcd (m, n) = p`.) -/
lemma dvd_sub_of_weight_eq {m n P Q : ℕ} (hn : 1 ≤ n) (hPQ : Nat.Coprime P Q)
    (hρ : (m : ℤ) * P = (n : ℤ) * Q) {a a' b b' : ℕ}
    (h : (a : ℤ) * m + (b : ℤ) * n = (a' : ℤ) * m + (b' : ℤ) * n) :
    (P : ℤ) ∣ ((a : ℤ) - a') := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hm : (m : ℤ) * ((a : ℤ) - a') = (n : ℤ) * ((b' : ℤ) - b) := by linarith
  have key : (n : ℤ) * ((Q : ℤ) * ((a : ℤ) - a')) = (n : ℤ) * ((P : ℤ) * ((b' : ℤ) - b)) := by
    calc (n : ℤ) * ((Q : ℤ) * ((a : ℤ) - a')) = ((m : ℤ) * P) * ((a : ℤ) - a') := by
          rw [hρ]; ring
      _ = (P : ℤ) * ((m : ℤ) * ((a : ℤ) - a')) := by ring
      _ = (P : ℤ) * ((n : ℤ) * ((b' : ℤ) - b)) := by rw [hm]
      _ = (n : ℤ) * ((P : ℤ) * ((b' : ℤ) - b)) := by ring
  have key' : (Q : ℤ) * ((a : ℤ) - a') = (P : ℤ) * ((b' : ℤ) - b) :=
    mul_left_cancel₀ (ne_of_gt hn0) key
  have hcop : IsCoprime (P : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hPQ
  exact hcop.dvd_of_dvd_mul_left ⟨(b' : ℤ) - b, key'⟩

/-- **Counting one row.**  A set of monomials in the box whose columns are distinct and pairwise
congruent modulo `d` has at most `(A₀ - 1)/d + 1` elements. -/
theorem card_le_of_spacing {A₀ d : ℕ} (hd : 0 < d) {T : Finset (ℕ × ℕ × ℕ)}
    (hA : ∀ z ∈ T, z.1 < A₀) (hinj : Set.InjOn (fun z : ℕ × ℕ × ℕ => z.1) T)
    (hdvd : ∀ z ∈ T, ∀ z' ∈ T, (d : ℤ) ∣ ((z.1 : ℤ) - (z'.1 : ℤ))) :
    T.card ≤ (A₀ - 1) / d + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with hempty | hTne
  · simp [hempty]
  · set S := T.image (fun z : ℕ × ℕ × ℕ => z.1) with hS
    have hSne : S.Nonempty := hTne.image _
    have hcard : T.card = S.card := (Finset.card_image_of_injOn hinj).symm
    have hcong : ∀ a ∈ S, ∀ a' ∈ S, a % d = a' % d := by
      intro a ha a' ha'
      rw [hS, Finset.mem_image] at ha ha'
      obtain ⟨z, hz, rfl⟩ := ha
      obtain ⟨z', hz', rfl⟩ := ha'
      exact (Nat.modEq_iff_dvd.2 (hdvd z hz z' hz')).symm
    have hmax := le_max_of_congruent (d := d) hSne hcong
    have hlt : S.max' hSne ≤ A₀ - 1 := by
      obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 (S.max'_mem hSne)
      have := hA z hz
      omega
    have hmain : (S.card - 1) * d ≤ A₀ - 1 := by
      rw [Nat.mul_comm]; exact le_trans hmax hlt
    rw [hcard]
    exact Nat.sub_le_iff_le_add.1 ((Nat.le_div_iff_mul_le hd).2 hmain)

/-- The data a row of a level set inside the box carries: the bounds, the weight identity and the
injectivity of the column. -/
theorem slice_data {k ℓ m n A₀ B₀ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {E r : ℕ}
    {T : Finset (ℕ × ℕ × ℕ)}
    (hsub : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E) :
    (∀ z ∈ T, z.1 < A₀) ∧ Set.InjOn (fun z : ℕ × ℕ × ℕ => z.1) T ∧
      (∀ z ∈ T, ∀ z' ∈ T,
        (z.1 : ℤ) * m + (z.2.1 : ℤ) * n = (z'.1 : ℤ) * m + (z'.2.1 : ℤ) * n) := by
  have hw : ∀ z ∈ T, ∀ z' ∈ T,
      (z.1 : ℤ) * m + (z.2.1 : ℤ) * n = (z'.1 : ℤ) * m + (z'.2.1 : ℤ) * n := by
    intro z hz z' hz'
    refine weight_eq_of_expo_eq (k := k) (ℓ := ℓ) (w := 3) hm hn
      (hsub z hz).1.2.2 (hsub z' hz').1.2.2 ?_ ?_
    · rw [(hsub z hz).2.1, (hsub z' hz').2.1]
    · rw [(hsub z hz).2.2, (hsub z' hz').2.2]
  refine ⟨fun z hz => (hsub z hz).1.1, ?_, hw⟩
  intro z hz z' hz' hzz
  simp only [Finset.mem_coe] at hz hz'
  simp only at hzz
  have h := hw z hz z' hz'
  rw [hzz] at h
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hb : (z.2.1 : ℤ) = (z'.2.1 : ℤ) :=
    mul_right_cancel₀ (ne_of_gt hn0) (by linarith : (z.2.1 : ℤ) * n = (z'.2.1 : ℤ) * n)
  have hb' : z.2.1 = z'.2.1 := by exact_mod_cast hb
  have hr' : z.2.2 = z'.2.2 := by rw [(hsub z hz).2.1, (hsub z' hz').2.1]
  obtain ⟨a, b, c⟩ := z
  obtain ⟨a', b', c'⟩ := z'
  simp only [Prod.mk.injEq]
  exact ⟨hzz, hb', hr'⟩

/-- **The count of one row, for any set of monomials sitting in one row of a level set.**  This is
the reusable core: `hslice` in whatever shape `no_relation_three` asks for it follows by feeding in
the membership facts of its filter. -/
theorem slice_card_le_sub {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E) :
    T.card ≤ (A₀ - 1) / P + 1 := by
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  exact card_le_of_spacing hP hA hinj
    (fun z hz z' hz' => dvd_sub_of_weight_eq hn hPQ hρ (hw z hz z' hz'))

/-- **The same count inside one parity class, where the spacing is `2p`.**  Peilin's §2 remark is
about a fixed parity class, and there the columns of a row are `2p` apart (for odd `p`; for even
`p` the parity is already implied and `slice_card_le_sub` is the same bound).  So a
parity-restricted form of `hslice` halves `s₀`, and with it the two width conditions and the cut. -/
theorem slice_card_le_sub_parity {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q)
    {E r : ℕ} {T : Finset (ℕ × ℕ × ℕ)}
    (hT : ∀ z ∈ T, (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)
    (hpar : ∀ z ∈ T, ∀ z' ∈ T, z.1 % 2 = z'.1 % 2) :
    T.card ≤ (A₀ - 1) / (2 * P) + 1 := by
  obtain ⟨hA, hinj, hw⟩ := slice_data (A₀ := A₀) (B₀ := B₀) hm hn hT
  refine card_le_of_spacing (by omega) hA hinj (fun z hz z' hz' => ?_)
  have h2 : ((2 : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) := by
    have hmod : Nat.ModEq 2 z.1 z'.1 := hpar z hz z' hz'
    exact dvd_sub_comm.1 (Nat.modEq_iff_dvd.1 hmod)
  have hPd : ((P : ℤ)) ∣ ((z.1 : ℤ) - (z'.1 : ℤ)) :=
    dvd_sub_of_weight_eq hn hPQ hρ (hw z hz z' hz')
  have hcop : IsCoprime (2 : ℤ) (P : ℤ) := by
    have : IsCoprime ((2 : ℕ) : ℤ) ((P : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hodd
    simpa using this
  have := hcop.mul_dvd h2 hPd
  push_cast
  exact this

/-- The membership facts of the box filter `hslice` is stated on. -/
theorem mem_slice_box {k ℓ m n A₀ B₀ E r : ℕ} {z : ℕ × ℕ × ℕ}
    (hz : z ∈ (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)) :
    (z.1 < A₀ ∧ z.2.1 < B₀ ∧ z.2.2 ≤ 3) ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E := by
  classical
  rw [Finset.mem_filter] at hz
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
  have h5 := Finset.mem_range.1 h4
  exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.1, hz.2.2⟩

/-- **`hslice` of `no_relation_three`, with `s₀ = (A₀ - 1)/p + 1`.**  Inside the box, the monomials
of one level set of the exponent with a fixed `r` have pairwise distinct columns `a` (the weight
pins `b`), and those columns lie in one residue class modulo `p`; a residue class meets
`[0, A₀)` in at most `(A₀ - 1)/p + 1` points. -/
theorem slice_card_le {k ℓ m n A₀ B₀ P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / P + 1 :=
  slice_card_le_sub (E := E) (r := r) hm hn hP hPQ hρ (fun _ hz => mem_slice_box hz)

/-- `slice_card_le` for coprime degrees, where `ρ = n/m` is already in lowest terms. -/
theorem slice_card_le_coprime {k ℓ m n A₀ B₀ : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hco : Nat.Coprime n m) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / n + 1 :=
  slice_card_le hm hn (by omega) hco (by ring) E r

/-- The parity-restricted count, with the class written out as in `hu`. -/
theorem slice_card_le_parity {k ℓ m n A₀ B₀ P Q u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => (z.1 + (k - 1) * z.2.2) % 2 = u % 2 ∧ z.2.2 = r ∧
          expo k ℓ m n 3 z = E)).card ≤ (A₀ - 1) / (2 * P) + 1 := by
  classical
  refine slice_card_le_sub_parity (k := k) (ℓ := ℓ) (A₀ := A₀) (B₀ := B₀) (E := E) (r := r)
    hm hn hP hodd hPQ hρ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    have h5 := Finset.mem_range.1 h4
    exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.2.1, hz.2.2.2⟩
  · intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have er : z.2.2 = z'.2.2 := by rw [hz.2.2.1, hz'.2.2.1]
    have e1 := hz.2.1
    have e2 := hz'.2.1
    rw [er] at e1
    omega

/-- The parity-restricted count with the class written through `clsX`, as `DCut31`'s own
`card_eq_sum_classes` states it. -/
theorem slice_card_le_clsX {k ℓ m n A₀ B₀ P Q u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hodd : Nat.Coprime 2 P) (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (E r : ℕ) :
    ((range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
        (fun z => clsX k z = u ∧ z.2.2 = r ∧ expo k ℓ m n 3 z = E)).card
      ≤ (A₀ - 1) / (2 * P) + 1 := by
  classical
  refine slice_card_le_sub_parity (k := k) (ℓ := ℓ) (A₀ := A₀) (B₀ := B₀) (E := E) (r := r)
    hm hn hP hodd hPQ hρ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz.1
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h2
    have h5 := Finset.mem_range.1 h4
    exact ⟨⟨Finset.mem_range.1 h1, Finset.mem_range.1 h3, by omega⟩, hz.2.2.1, hz.2.2.2⟩
  · intro z hz z' hz'
    rw [Finset.mem_filter] at hz hz'
    have er : z.2.2 = z'.2.2 := by rw [hz.2.2.1, hz'.2.2.1]
    have e1 := hz.2.1
    have e2 := hz'.2.1
    simp only [clsX] at e1 e2
    rw [er] at e1
    omega

/-! ### The cut -/

/-- **From Peilin's real cut (8) to the integer cut.**  The coefficient `1 + 3/(2p)` of `a` only
makes the left side larger, so the real cut with a margin `E` gives `m a + n b + E < m D_r`. -/
lemma int_cut_of_real {m n P : ℕ} (hm : 0 < m) (hP : 0 < P) {Dm E : ℤ} {a b : ℕ}
    (h : (1 + 3 / (2 * (P : ℝ))) * a + ((n : ℝ) / m) * b < ((Dm - E : ℤ) : ℝ) / m) :
    (m : ℤ) * a + (n : ℤ) * b + E < Dm := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP' : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hmul := mul_lt_mul_of_pos_left h hm'
  have e1 : (m : ℝ) * ((1 + 3 / (2 * (P : ℝ))) * a + ((n : ℝ) / m) * b)
      = (m : ℝ) * a + (n : ℝ) * b + 3 * (m : ℝ) * a / (2 * P) := by
    field_simp; ring
  have e2 : (m : ℝ) * (((Dm - E : ℤ) : ℝ) / m) = ((Dm - E : ℤ) : ℝ) := by field_simp
  rw [e1, e2] at hmul
  have hpos : (0 : ℝ) ≤ 3 * (m : ℝ) * a / (2 * P) := by positivity
  have key : (m : ℤ) * a + (n : ℤ) * b < Dm - E := by
    have hR : (((m : ℤ) * a + (n : ℤ) * b : ℤ) : ℝ) < ((Dm - E : ℤ) : ℝ) := by
      push_cast; push_cast at hmul; linarith
    exact_mod_cast hR
  linarith

/-- **`hcut` of `no_relation_three`.**  With `ρ ≥ 1`, that is `m ≤ n`, the shift
`3(i m + j n)` over the triangle `i + j + 1 ≤ 3 + s₀` is largest at `j = 2 + s₀`, so a cut with
margin `3(2 + s₀) n` carries every shift. -/
theorem hcut_of_cut {k ℓ m n s₀ : ℕ} (hmn : m ≤ n) {Sset : Finset (ℕ × ℕ × ℕ)}
    (hc : ∀ z ∈ Sset, (m : ℤ) * z.1 + (n : ℤ) * z.2.1 + 3 * (2 + (s₀ : ℤ)) * n
      < DmR k ℓ m n z.2.2) :
    ∀ z ∈ Sset, ∀ i j : ℕ, i + j + 1 ≤ 3 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 z := by
  intro z hz i j hij
  have h := hc z hz
  have hs : slack k ℓ m n 3 1 1 z
      = DmR k ℓ m n z.2.2 - (m : ℤ) * z.1 - (n : ℤ) * z.2.1 := slack_three k ℓ m n z.1 z.2.1 z.2.2
  have hmn' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  have hij' : (i : ℤ) + (j : ℤ) ≤ 2 + (s₀ : ℤ) := by
    have : i + j ≤ 2 + s₀ := by omega
    exact_mod_cast this
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  rw [hs]
  push_cast
  nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hmn'), mul_nonneg hn0 (sub_nonneg.mpr hij')]

/-- **`hcut` in the row-restricted form the tower actually uses.**  `no_relation_three` only ever
applies its `hcut` with `j ≤ p₁.2.2 ≤ 3`, and on that smaller range the margin is Peilin's own
`3 ρ r₀ + 3 (s - 1)`, that is `9 n + 3 (2 + s₀) m`, which is smaller than `3 (2 + s₀) n` by a
factor `ρ`.  Weakening `hcut` in `DCut31.lean` to carry the extra hypothesis `j ≤ 3` therefore
costs its proof nothing and buys §3.1 the whole factor `ρ` in the cut. -/
theorem hcut_of_cut_row {k ℓ m n s₀ : ℕ} {Sset : Finset (ℕ × ℕ × ℕ)}
    (hc : ∀ z ∈ Sset, (m : ℤ) * z.1 + (n : ℤ) * z.2.1 + (9 * (n : ℤ) + 3 * (2 + (s₀ : ℤ)) * m)
      < DmR k ℓ m n z.2.2) :
    ∀ z ∈ Sset, ∀ i j : ℕ, j ≤ 3 → i + j + 1 ≤ 3 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 z := by
  intro z hz i j hj hij
  have h := hc z hz
  have hs : slack k ℓ m n 3 1 1 z
      = DmR k ℓ m n z.2.2 - (m : ℤ) * z.1 - (n : ℤ) * z.2.1 := slack_three k ℓ m n z.1 z.2.1 z.2.2
  have hj' : (j : ℤ) ≤ 3 := by exact_mod_cast hj
  have hi' : (i : ℤ) ≤ 2 + (s₀ : ℤ) := by
    have : i ≤ 2 + s₀ := by omega
    exact_mod_cast this
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := by positivity
  rw [hs]
  push_cast
  nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hi'), mul_nonneg hn0 (sub_nonneg.mpr hj')]

/-- **The cut as positivity of the slack with a margin.**  `slack_pos_iff_three` reads the cut off
the slack; this is the same equivalence with the margin `C` that the tower needs. -/
lemma margin_cut_iff {k ℓ m n a b r : ℕ} {C : ℤ} :
    C < slack k ℓ m n 3 1 1 (a, b, r) ↔ (m : ℤ) * a + (n : ℤ) * b + C < DmR k ℓ m n r := by
  rw [slack_three]
  omega

end JSP773.DSec1

end
