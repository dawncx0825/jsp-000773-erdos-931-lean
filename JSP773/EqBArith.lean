import JSP773.EqBCol

/-!
# Appendix B §1: the numerical range

**Leaf of this file.** `exists_reduction` : from `1 ≤ m < n` and `(k-1) n < k m` extract the
reduced fraction `n/m = p/q` with `s = gcd(m, n)`, `h = p - q ≥ 1` and `(k-1) h < q`
(whence `q ≥ k`).

Plan: plan_B §1.1.  Paper: B §1, "Put `A = k-1` and reduce `n/m = p/q` …".

Argument.  Put `s = Nat.gcd m n`, `q = m / s`, `p = n / s`, `h = p - q`.
* `s ≥ 1` since `m ≥ 1`; `m = s q`, `n = s p` by `Nat.div_mul_cancel (Nat.gcd_dvd_left …)`;
* `Nat.coprime_div_gcd_div_gcd` gives `gcd q p = 1`, so `Nat.Coprime p q` after `Nat.coprime_comm`;
* `m < n` gives `q < p`, hence `h ≥ 1` (multiply back by `s > 0`);
* `(k-1) n < k m` divided by `s` gives `(k-1) p < k q`, i.e. `(k-1)(q + h) < k q`, i.e.
  `(k-1) h < q`.

Hints.
* The division steps are easiest as: from `(k-1) * (s*p) < k * (s*q)` and `0 < s` conclude
  `(k-1) * p < k * q` by `Nat.lt_of_mul_lt_mul_left` after `ring_nf` moves `s` to the front.
* Estimated 120 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

/-- **Leaf (easy).** B §1: the reduced numerical range. -/
theorem exists_reduction {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmn : m < n)
    (hub : (k - 1) * n < k * m) :
    ∃ s q p h : ℕ, 1 ≤ s ∧ 1 ≤ q ∧ m = s * q ∧ n = s * p ∧ p = q + h ∧ 1 ≤ h ∧
      Nat.Coprime p q ∧ (k - 1) * h < q := by
  -- `s = gcd m n`, `q = m / s`, `p = n / s`
  have hgcd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  obtain ⟨s, q, p, hs0, hcop, hmq, hnp⟩ := Nat.exists_coprime' hgcd
  -- `1 ≤ q`
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd hmq (by simp [h]; omega)
    · exact h
  -- `q < p`
  have hqp : q < p := by
    refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
    rw [← hmq, ← hnp]; exact hmn
  -- divide the upper bound by `s`
  have hdiv : (k - 1) * p < k * q := by
    refine Nat.lt_of_mul_lt_mul_right (a := s) ?_
    calc (k - 1) * p * s = (k - 1) * n := by rw [hnp]; ring
      _ < k * m := hub
      _ = k * q * s := by rw [hmq]; ring
  refine ⟨s, q, p, p - q, hs0, hq1, by rw [hmq]; ring, by rw [hnp]; ring, by omega, by omega,
    hcop.symm, ?_⟩
  -- `(k-1)(p-q) < q`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h, p = q + h := ⟨p - q, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hdiv ⊢
  have hexp : k' * q + k' * h < k' * q + q := by
    calc k' * q + k' * h = k' * (q + h) := by ring
      _ < (k' + 1) * q := hdiv
      _ = k' * q + q := by ring
  exact Nat.lt_of_add_lt_add_left hexp

end JSP773.EqB
