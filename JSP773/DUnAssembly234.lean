/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# Assembly of the unequal-length half, segment 2: `31 ≤ ℓ ≤ 107`, `k ≥ 234`

Same seam as `DUnAssembly.isEmpty_onePoleData_of_108`, with §3.1's entry for the new band
(`DWin31.excluded_of_cond1_234`) in place of `DPar.excluded_of_cond1_all`: the thresholds
`108 ≤ ℓ ≤ k` become `31 ≤ ℓ ≤ 107`, `234 ≤ k`, and nothing else changes.  The seam lemmas are
`DUnequal.lean`'s (`DUn.exists_tstar_marks`, `DUn.cond1_pq`), so the two segments read the same.

The two-pole half of this band is already unconditional
(`DStrictWin31.isEmpty_twoPoleData_of_234`: `hne` from `TwoPoleNe.twoPole_ne_of_four`,
`hstrict` from `TwoPoleData.strict_bound`), so `halves_of_234` below needs no hypothesis —
unlike `halves_of_108_of`, which was stated before those two landed.

Nothing in this file touches another line's files.
-/
import JSP773.DUnAssembly
import JSP773.DWin31
import JSP773.DStrictWin31
import JSP773.DWin31Cut

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

attribute [local instance] Classical.decEq

/-- **Segment 2 of the unequal half, one pole.**  For `31 ≤ ℓ ≤ 107` and `234 ≤ k` there is no
one-pole datum. -/
theorem isEmpty_onePoleData_of_234 {k ℓ : ℕ} (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107)
    (hk234 : 234 ≤ k) :
    IsEmpty (OnePoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hl3 : 3 ≤ ℓ := by omega
  have hlk : ℓ < k := by omega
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
  -- the slope in lowest terms, with condition (1) in §3.1's shape
  obtain ⟨pn, qn, hcop, hq1, hqp, hp2, hrho, hA, hB⟩ :=
    DUn.cond1_pq hm hmn (by omega) (by omega)
      D.lower_degree_bound (D.strict_degree_bound hl3 hlk)
  refine DSec1.excluded_of_cond1_234 hf hg hone hone (Ag := k - 1) (Bg := ℓ - 1)
    (by omega) (by omega) hlone hp2 hq1 hqp hcop hl31 hl107 hk234 ?_ hA hB
  rw [natDegree_neg_add_one, natDegree_neg_add_one]
  exact hrho

/-- **`hUn` on the band `31 ≤ ℓ ≤ 107`, `234 ≤ k`**, with no hypotheses: the one-pole half is
the theorem above, the two-pole half is `isEmpty_twoPoleData_of_234`. -/
theorem halves_of_234 :
    ∀ k ℓ : ℕ, 31 ≤ ℓ → ℓ ≤ 107 → 234 ≤ k →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun _ _ hl31 hl107 hk234 =>
    ⟨isEmpty_onePoleData_of_234 hl31 hl107 hk234,
      isEmpty_twoPoleData_of_234 hl31 hl107 hk234⟩

/-! ## The same band at the pair-level cut

`DWin31Cut` shows that §3.1's band needs only the cut `ℓ(3ℓ+12) ≤ 2(ℓ-24)(k-1)`, not
`k ≥ 234`; the manuscript's range bookkeeping leaves every pair satisfying the cut to §3.1, so
the `k ≥ 234` form left 4,133 pairs (`32 ≤ ℓ ≤ 107`, `ℓ < k < 234`) claimed by no branch.
These two theorems close them, and the `234` versions above are their corollaries. -/

/-- **One pole, cut form**: `31 ≤ ℓ < k` with `ℓ(3ℓ+12) ≤ 2(ℓ-24)(k-1)`. -/
theorem isEmpty_onePoleData_of_cut {k ℓ : ℕ} (hl31 : 31 ≤ ℓ) (hlk : ℓ < k)
    (hcut : DSec1.PairCut k ℓ) :
    IsEmpty (OnePoleData k ℓ) := by
  refine ⟨fun D => ?_⟩
  have hl3 : 3 ≤ ℓ := by omega
  have hlk' : ℓ ≤ k := le_of_lt hlk
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree := D.degF_lt_degG hl3 hlk'
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hm
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by
    rw [natDegree_neg_add_one]; exact le_trans hm (le_of_lt hmn)
  obtain ⟨tstar, hlone⟩ := DUn.exists_tstar_marks D.symm_card
  obtain ⟨pn, qn, hcop, hq1, hqp, hp2, hrho, hA, hB⟩ :=
    DUn.cond1_pq hm hmn (by omega) (by omega)
      D.lower_degree_bound (D.strict_degree_bound hl3 hlk)
  refine DSec1.excluded_of_cond1_cut hf hg hone hone (Ag := k - 1) (Bg := ℓ - 1)
    (by omega) (by omega) hlone hp2 hq1 hqp hcop hl31 hlk' hcut ?_ hA hB
  rw [natDegree_neg_add_one, natDegree_neg_add_one]
  exact hrho

/-- **Two poles, cut form.**  `hne` from `TwoPoleNe.twoPole_ne_of_four`, `hstrict` from
`TwoPoleData.strict_bound`, as in `isEmpty_twoPoleData_of_234`. -/
theorem isEmpty_twoPoleData_of_cut {k ℓ : ℕ} (hl31 : 31 ≤ ℓ) (hlk : ℓ < k)
    (hcut : DSec1.PairCut k ℓ) :
    IsEmpty (TwoPoleData k ℓ) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hmn : D.m < D.n := lt_of_le_of_ne D.m_le (twoPole_ne_of_four (by omega) hlk D)
  obtain ⟨pn, qn, hcop, hq1, hqp, _hp2, hpq, _, _⟩ := DUn.exists_pq hm hmn
  exact DSec1.excluded_of_cond1_cut_two_pole hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (Bg := ℓ - 1) (by omega) (by omega) D.matching hq1 hqp hcop hl31
    (le_of_lt hlk) hcut (by exact_mod_cast hpq) (D.strict_bound (by omega) hlk)

/-- **`hUn` on the whole cut region**, no hypotheses. -/
theorem halves_of_cut :
    ∀ k ℓ : ℕ, 31 ≤ ℓ → ℓ < k → DSec1.PairCut k ℓ →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun _ _ hl31 hlk hcut =>
    ⟨isEmpty_onePoleData_of_cut hl31 hlk hcut, isEmpty_twoPoleData_of_cut hl31 hlk hcut⟩

end JSP773
