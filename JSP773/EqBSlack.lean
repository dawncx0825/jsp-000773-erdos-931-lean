import JSP773.EqBCheck

/-!
# Appendix B §5.2: the endpoint inequalities give positivity and a unique minimum

**Leaf of this file.** `slack_of_endpointOK` : if every term of the table satisfies
`I + L ≥ 0` and `(k-1) I + k L ≥ β ≥ 1`, and exactly one term has `(I, L) = (-β, β)`, then for all
`1 ≤ m < n` with `(k-1) n < k m` every slack `I m + L n` is positive and the minimum is attained
exactly at that term.

Plan: plan_B §1.5, §2.4, task **B13**.  Paper: B §5.2, "The second finite test checks that
`I + L ≥ 0`, `(k-1) I + k L ≥ β` …".

**Argument — no division, no real numbers.**  The paper argues by linearity in `ρ = n/m` on the
interval `(1, k/(k-1))`; the integral form of that is the identity

  `I m + L n = (k m - (k-1) n) · (I + L) + (n - m) · ((k-1) I + k L)`.

Check it by `ring`.  Both coefficients are positive (`k m - (k-1) n > 0` is the strict degree bound,
`n - m > 0` is power separation), so
* positivity: `I m + L n ≥ 0 + (n - m) · β ≥ 1 > 0`;
* minimality: with `(I₀, L₀) = (-β, β)`, the same identity gives
  `(I m + L n) - (I₀ m + L₀ n) = (k m - (k-1) n)(I + L) + (n - m)((k-1) I + k L - β) ≥ 0`,
  with equality only if both summands vanish, i.e. `I + L = 0` and `(k-1) I + k L = β`, i.e.
  `(I, L) = (-β, β)` — which by the uniqueness test is the leading term itself.

So the comparison is strict for every *other* term, which is exactly what Theorem X's `huniq`
needs, and the minimum term is unique as a `Term` (the test counts the terms with
`(I, L) = (-β, β)`, so another term with the same `(I, L)` is excluded).

**Hints.**
* All arithmetic is in `ℤ`; `nlinarith`/`positivity` are not needed, `mul_pos` and `omega`-style
  reasoning on products of nonnegatives suffice after the `ring` identity.
* The `Bool`-valued `endpointOK` is `decide`-checkable on the three tables
  (916 / 176 / 143 terms, small integers — plan_B §3.1 calls this "轻松").
* Estimated 200 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- The second finite test of B §5.2: every term has nonzero coefficient, weight `w`,
`I + L ≥ 0` and `(k-1) I + k L ≥ β`, and exactly one term has `(I, L) = (-β, β)`. -/
def endpointOK (k w beta : ℕ) (tb : List (Term × ℤ)) : Bool :=
  tb.all (fun ex => decide (ex.2 ≠ 0) && decide (ex.1.wt = w) &&
      decide (0 ≤ ex.1.Iv k + ex.1.Lv k) &&
      decide ((beta : ℤ) ≤ ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k)) &&
    decide ((tb.filter fun ex =>
      decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))).length = 1)

/-! ### Unpacking the finite test -/

/-- Every entry of a table that passes the endpoint test satisfies the four conditions. -/
private lemma endpoint_entry {k w beta : ℕ} {tb : List (Term × ℤ)} (hchk : endpointOK k w beta tb = true)
    {ex : Term × ℤ} (hex : ex ∈ tb) :
    ex.2 ≠ 0 ∧ ex.1.wt = w ∧ 0 ≤ ex.1.Iv k + ex.1.Lv k ∧
      (beta : ℤ) ≤ ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k := by
  rw [endpointOK, Bool.and_eq_true] at hchk
  have h := List.all_eq_true.mp hchk.1 ex hex
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The table that passes the endpoint test has exactly one entry at the endpoint `(-β, β)`. -/
private lemma endpoint_unique {k w beta : ℕ} {tb : List (Term × ℤ)} (hchk : endpointOK k w beta tb = true) :
    ∃ z ∈ tb, (z.1.Iv k = -(beta : ℤ) ∧ z.1.Lv k = (beta : ℤ)) ∧
      ∀ ex ∈ tb, ex.1.Iv k = -(beta : ℤ) → ex.1.Lv k = (beta : ℤ) → ex = z := by
  rw [endpointOK, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hchk.2
  have hzmem : z ∈ tb.filter
      (fun ex => decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))) := by
    rw [hz]; simp
  refine ⟨z, List.mem_of_mem_filter hzmem, ?_, ?_⟩
  · simpa using List.of_mem_filter hzmem
  · intro ex hex hI hL
    have : ex ∈ tb.filter
        (fun ex => decide (ex.1.Iv k = -(beta : ℤ) ∧ ex.1.Lv k = (beta : ℤ))) := by
      rw [List.mem_filter]; exact ⟨hex, by simp [hI, hL]⟩
    rw [hz] at this
    simpa using this

/-- The integral form of the paper's linear-interpolation argument. -/
private lemma slack_decomp (k m n : ℕ) (t : Term) :
    t.slack k m n = ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (t.Iv k + t.Lv k) +
      ((n : ℤ) - m) * (((k : ℤ) - 1) * t.Iv k + (k : ℤ) * t.Lv k) := by
  simp only [Term.slack]; ring

/-- **Leaf (easy — plan_B task B13).** B §5.2: the endpoint inequalities imply positive slacks and
a unique least slack, for every admissible `(m, n)`. -/
theorem slack_of_endpointOK {k w beta : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hbeta : 1 ≤ beta)
    (hchk : endpointOK k w beta tb = true) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hub : (k - 1) * n < k * m) :
    (∀ ex ∈ tb, 0 < ex.1.slack k m n) ∧
      ∃ ex₀ ∈ tb, ex₀.1.Iv k = -(beta : ℤ) ∧ ex₀.1.Lv k = (beta : ℤ) ∧
        ∀ ex ∈ tb, ex.1 ≠ ex₀.1 → ex₀.1.slack k m n < ex.1.slack k m n := by
  have hk1 : 1 ≤ k := by omega
  -- the two positive coefficients of the decomposition
  have hA : 0 < (k : ℤ) * m - ((k : ℤ) - 1) * n := by
    have := hub
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      push_cast [Nat.cast_sub hk1]; ring
    have h2 : ((k - 1 : ℕ) : ℤ) * (n : ℤ) < (k : ℤ) * (m : ℤ) := by exact_mod_cast this
    rw [hcast] at h2
    omega
  have hB : 0 < (n : ℤ) - (m : ℤ) := by
    have : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
    omega
  have hbeta' : (1 : ℤ) ≤ (beta : ℤ) := by exact_mod_cast hbeta
  -- positivity of every slack
  have hpos : ∀ ex ∈ tb, 0 < ex.1.slack k m n := by
    intro ex hex
    obtain ⟨-, -, hIL, hbet⟩ := endpoint_entry hchk hex
    rw [slack_decomp]
    have h1 : 0 ≤ ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) :=
      mul_nonneg hA.le hIL
    have h2 : 0 < ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k) :=
      mul_pos hB (by linarith)
    linarith
  refine ⟨hpos, ?_⟩
  obtain ⟨z, hztb, ⟨hzI, hzL⟩, hzuniq⟩ := endpoint_unique hchk
  refine ⟨z, hztb, hzI, hzL, ?_⟩
  intro ex hex hne
  obtain ⟨-, -, hIL, hbet⟩ := endpoint_entry hchk hex
  -- the slack of the endpoint term
  have hzslack : z.1.slack k m n = ((n : ℤ) - m) * (beta : ℤ) := by
    rw [slack_decomp, hzI, hzL]; ring
  by_contra hcon
  push_neg at hcon
  rw [hzslack, slack_decomp] at hcon
  -- both nonnegative summands must vanish
  have h1 : 0 ≤ ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) :=
    mul_nonneg hA.le hIL
  have h2 : 0 ≤ ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) :=
    mul_nonneg hB.le (by linarith)
  have hsum : ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) +
      ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) ≤ 0 := by
    nlinarith [hcon]
  have hz1 : ((k : ℤ) * m - ((k : ℤ) - 1) * n) * (ex.1.Iv k + ex.1.Lv k) = 0 := by linarith
  have hz2 : ((n : ℤ) - m) * (((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ)) = 0 := by
    linarith
  have hu0 : ex.1.Iv k + ex.1.Lv k = 0 := by
    rcases mul_eq_zero.mp hz1 with hc | hc
    · omega
    · exact hc
  have hv0 : ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * ex.1.Lv k - (beta : ℤ) = 0 := by
    rcases mul_eq_zero.mp hz2 with hc | hc
    · omega
    · exact hc
  -- hence `(I, L) = (-β, β)`, so `ex` is the endpoint term itself
  have hL : ex.1.Lv k = - ex.1.Iv k := by linarith
  have hexp : ((k : ℤ) - 1) * ex.1.Iv k + (k : ℤ) * (- ex.1.Iv k) = - ex.1.Iv k := by ring
  rw [hL, hexp] at hv0
  have hI : ex.1.Iv k = -(beta : ℤ) := by linarith
  exact hne (congrArg Prod.fst (hzuniq ex hex hI (by rw [hL, hI]; ring)))

/-- **Leaf (easy).** The same conclusion, packaged in the `Finset`/`tblCoef` form that Theorem X
consumes.  Bookkeeping only: the sum over `tblSupp tb` is the sum over the list `tb` because the
keys are `Nodup`, and `tblCoef tb t ≠ 0` iff `t` occurs with a nonzero coefficient. -/
theorem thmX_slack_data {k w beta : ℕ} {tb : List (Term × ℤ)} (hk : 4 ≤ k) (hbeta : 1 ≤ beta)
    (hnd : (tb.map Prod.fst).Nodup) (hchk : endpointOK k w beta tb = true) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (hub : (k - 1) * n < k * m) :
    ∃ t₀ ∈ tblSupp tb, tblCoef tb t₀ ≠ 0 ∧
      (∀ t ∈ tblSupp tb, tblCoef tb t ≠ 0 → 0 < t.slack k m n) ∧
      (∀ t ∈ tblSupp tb, t ≠ t₀ → tblCoef tb t ≠ 0 → t₀.slack k m n < t.slack k m n) := by
  obtain ⟨hpos, ex₀, hex₀, hI₀, hL₀, huniq⟩ :=
    slack_of_endpointOK hk hbeta hchk hm hmn hub
  refine ⟨ex₀.1, mem_tblSupp_iff.mpr ⟨ex₀, hex₀, rfl⟩, ?_, ?_, ?_⟩
  · rw [tblCoef_of_mem hnd hex₀]
    exact_mod_cast (endpoint_entry hchk hex₀).1
  · intro t ht _
    obtain ⟨ex, hex, rfl⟩ := mem_tblSupp_iff.mp ht
    exact hpos ex hex
  · intro t ht hne _
    obtain ⟨ex, hex, rfl⟩ := mem_tblSupp_iff.mp ht
    exact huniq ex hex hne

end JSP773.EqB
