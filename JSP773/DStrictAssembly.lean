/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# Discharging `hstrict` on the band `108 ≤ ℓ < k`

`DUnAssembly.isEmpty_twoPoleData_of_108_of` takes the strict upper bound `(ℓ-1) n < k m` as a
hypothesis.  `DStrictTwo.strict_bound` proves it for any field with a complex embedding under
which the two leading coefficients are real, so on `K` it follows from `TwoPoleData`'s own
`realF`/`realG` and `matching`.  This file does that instantiation and restates the two
assembly theorems without `hstrict`.
-/
import JSP773.DUnAssembly
import JSP773.DStrictTwo

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial Finset

/-- On `K`, `cx` is the ring homomorphism `cxHom`. -/
lemma cx_eq_cxHom (z : K) : cx z = cxHom z := rfl

/-- A real polynomial has a real leading coefficient. -/
lemma im_leadingCoeff_eq_zero {p : K[X]} (hp : IsRealPoly p) :
    (cxHom p.leadingCoeff).im = 0 := by
  rw [← cx_eq_cxHom]; exact hp _

/-- **The strict upper bound for two-pole data**, `4 ≤ ℓ < k`. -/
theorem TwoPoleData.strict_bound {k ℓ : ℕ} (hl : 4 ≤ ℓ) (hlk : ℓ < k) (D : TwoPoleData k ℓ) :
    (ℓ - 1) * D.n < k * D.m := by
  classical
  exact StrictTwo.strict_bound cxHom D.m_pos (le_trans D.m_pos D.m_le) D.degF D.degG D.F0 D.G0
    (im_leadingCoeff_eq_zero D.realF) (im_leadingCoeff_eq_zero D.realG) hl hlk D.matching

/-- **Segment 1, two-pole half**, now conditional on `m ≠ n` alone. -/
theorem isEmpty_twoPoleData_of_108 {k ℓ : ℕ} (hl108 : 108 ≤ ℓ) (hlk : ℓ < k)
    (hne : ∀ D : TwoPoleData k ℓ, D.m ≠ D.n) :
    IsEmpty (TwoPoleData k ℓ) :=
  isEmpty_twoPoleData_of_108_of hl108 hlk hne
    (fun D => D.strict_bound (by omega) hlk)

/-- **`hUn` on the band `108 ≤ ℓ < k`**, now conditional on `m ≠ n` alone. -/
theorem halves_of_108 (hne : ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n) :
    ∀ k ℓ : ℕ, 108 ≤ ℓ → ℓ < k →
      IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ) :=
  fun k ℓ hl hk => ⟨isEmpty_onePoleData_of_108 hl hk, isEmpty_twoPoleData_of_108 hl hk (hne k ℓ hl hk)⟩

end JSP773

end
