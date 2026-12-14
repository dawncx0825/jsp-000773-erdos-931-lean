/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# Assembly of the unequal-length half, segment 1: `ℓ ≥ 108`

`Final.lean` closes Erdős 931 from two halves.  The unequal half is

```
hUn : ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ < k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)
```

and no file in the tree produced `IsEmpty (OnePoleData k ℓ)` in any form: every branch proved its
own exclusion about *polynomials and slopes* and stopped.  This file writes the seam for the first
coverage segment, `108 ≤ ℓ`, all `k > ℓ`, which is §3.1's range (`DPar.excluded_of_cond1_all`).

Everything used here already exists:

* `OnePoleStrict.natDegree_neg_add_one`, `OnePoleData.symm_card`,
  `OnePoleData.strict_degree_bound`, `OnePoleData.lower_degree_bound` (appendix A §§1-2);
* `OnePoleEqual.OnePoleData.not_equal_degree` (appendix A §3, equal degrees excluded);
* `DUn.exists_tstar_marks`, `DUn.cond1_pq` (`DUnequal.lean`, the seam lemmas);
* `DPar.excluded_of_cond1_all` (§3.1, every `p ≥ 2`).

Nothing in this file touches another line's files.
-/
import JSP773.OnePoleStrict
import JSP773.DPar31
import JSP773.DUnequal
import JSP773.DLApply

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

attribute [local instance] Classical.decEq

/-- In the unequal range the two degrees are **strictly** ordered: `deg F ≤ deg G` is part of the
data, and `deg F = deg G` is excluded by appendix A §3.  This is the step that supplies the
manuscript's strict `m < n`; note that the `k = ℓ + 1` branch of the slope window gives nothing
here, so it has to come from `not_equal_degree`. -/
theorem OnePoleData.degF_lt_degG {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ) :
    D.F.natDegree < D.G.natDegree := by
  rcases lt_or_eq_of_le D.deg_le with h | h
  · exact h
  · exact (D.not_equal_degree hℓ hk h).elim

/-- **Segment 1 of the unequal half.**  For `108 ≤ ℓ < k` there is no one-pole datum. -/
theorem isEmpty_onePoleData_of_108 {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k) :
    IsEmpty (OnePoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hl3 : 3 ≤ ℓ := by omega
  have hlk' : ℓ ≤ k := le_of_lt hlk
  have hone : (1 : K) ≠ 0 := by simp
  -- degrees
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree := D.degF_lt_degG hl3 hlk'
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hm
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by
    rw [natDegree_neg_add_one]; exact le_trans hm (le_of_lt hmn)
  -- the single exceptional mark, from the matching condition
  obtain ⟨tstar, hlone⟩ := DUn.exists_tstar_marks D.symm_card
  -- the slope in lowest terms, with condition (1) in `DPar`'s shape
  obtain ⟨pn, qn, hcop, hq1, hqp, hp2, hrho, hA, hB⟩ :=
    DUn.cond1_pq hm hmn (by omega) (by omega)
      D.lower_degree_bound (D.strict_degree_bound hl3 hlk)
  refine DPar.excluded_of_cond1_all hf hg hone hone (Ag := k - 1) (Bg := ℓ - 1)
    (by omega) (by omega) hlone hp2 hq1 hqp hcop hl108 hlk' ?_ hA hB
  rw [natDegree_neg_add_one, natDegree_neg_add_one]
  exact hrho


/-! ## The two-pole half of the same band

§3.1's two-pole entry `DSec1.excluded_of_cond1_all_two_pole` takes exactly the fields of
`TwoPoleData` -- degrees `2m`, `2n`, nonzero constant terms, the matching condition in product
form -- plus the slope in lowest terms.  Two things it does **not** get from the data, and that
no file in the tree proves yet:

* `D.m ≠ D.n`.  `m_le` gives only `m ≤ n`, and `DSec1.k_eq_succ_of_eq_orders_of_matching` turns
  `m = n` into `k = ℓ + 1`, which is *allowed* in this band.  Ruling it out is appendix A's
  quadratic trace (the `k > ℓ` branch).
* the **strict** upper bound `(ℓ - 1) n < k m`.  `LCount.upper_bound_of_matching'` gives only
  `≤`; `LCount.extremalL_of_eq` describes the equality configuration but does not refute it.

So this half is stated conditionally on those two, with the two-pole assembly itself finished.
Whoever proves them plugs them in and gets `hUn` on this band with no further work.
-/

/-- **Segment 1, two-pole half**, conditional on the two facts appendix A §2 still owes:
`m ≠ n` and the strict upper bound. -/
theorem isEmpty_twoPoleData_of_108_of {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k)
    (hne : ∀ D : TwoPoleData k ℓ, D.m ≠ D.n)
    (hstrict : ∀ D : TwoPoleData k ℓ, (ℓ - 1) * D.n < k * D.m) :
    IsEmpty (TwoPoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hmn : D.m < D.n := lt_of_le_of_ne D.m_le (hne D)
  obtain ⟨pn, qn, hcop, hq1, hqp, _hp2, hpq, _, _⟩ := DUn.exists_pq hm hmn
  exact DSec1.excluded_of_cond1_all_two_pole hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (Bg := ℓ - 1) (by omega) (by omega) D.matching hq1 hqp hcop hl108
    (le_of_lt hlk) (by exact_mod_cast hpq) (hstrict D)

/-- **`hUn` on the band `108 ≤ ℓ < k`**, conditional on the two-pole half's two owed facts.
The one-pole half is unconditional (`isEmpty_onePoleData_of_108`). -/
theorem halves_of_108_of
    (hne : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n)
    (hstrict : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ,
      (ℓ - 1) * D.n < k * D.m) :
    ∀ k ℓ : ℕ, 108 ≤ ℓ → ℓ < k →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun k ℓ hl hk => ⟨isEmpty_onePoleData_of_108 hl hk,
    isEmpty_twoPoleData_of_108_of hl hk (hne k ℓ hl hk) (hstrict k ℓ hl hk)⟩

end JSP773
