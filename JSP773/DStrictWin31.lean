/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# Discharging `hstrict` on the band `31 ≤ ℓ ≤ 107`, `k ≥ 234`

`DWin31.excluded_of_cond1_234_two_pole` takes the strict upper bound `Bg n < k m` as an input.
`DStrictAssembly.TwoPoleData.strict_bound` supplies it on `K` from `TwoPoleData`'s own data, and
`TwoPoleNe.twoPole_ne_of_four` supplies `m ≠ n`, so this band's two-pole half is unconditional.
Shape copied from `isEmpty_twoPoleData_of_108`; no existing file is touched.
-/
import JSP773.DStrictAssembly
import JSP773.DWin31
import JSP773.TwoPoleNe

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial Finset

/-- **Segment 2, two-pole half**: `31 ≤ ℓ ≤ 107` and `234 ≤ k`. -/
theorem isEmpty_twoPoleData_of_234 {k ℓ : ℕ} (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk234 : 234 ≤ k) :
    IsEmpty (TwoPoleData k ℓ) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hlk : ℓ < k := by omega
  have hmn : D.m < D.n := lt_of_le_of_ne D.m_le (twoPole_ne_of_four (by omega) hlk D)
  obtain ⟨pn, qn, hcop, hq1, hqp, _hp2, hpq, _, _⟩ := DUn.exists_pq hm hmn
  exact DSec1.excluded_of_cond1_234_two_pole hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (Bg := ℓ - 1) (by omega) (by omega) D.matching hq1 hqp hcop hl31 hl107 hk234
    (by exact_mod_cast hpq) (D.strict_bound (by omega) hlk)

/-- **Segment 1 two-pole half, unconditional**: with `twoPole_ne_of_four` now in the tree, the
`hne` input of `isEmpty_twoPoleData_of_108` is discharged too.  (Kept here so this band and the
`234` band close the same way; drop it if the `hne` line writes its own.) -/
theorem isEmpty_twoPoleData_of_108_uncond {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k) :
    IsEmpty (TwoPoleData k ℓ) :=
  isEmpty_twoPoleData_of_108 hl108 hlk (fun D => twoPole_ne_of_four (by omega) hlk D)

end JSP773

end
