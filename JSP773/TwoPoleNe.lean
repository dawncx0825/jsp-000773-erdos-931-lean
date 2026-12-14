import JSP773.Interface
import JSP773.TwoPoleEqMain

/-!
# JSP-773: two-pole data with `4 ≤ ℓ < k` has unequal pole orders

`twoPole_ne_of_four` unpacks `TwoPoleData` and applies the structure-free
`TwoPoleEq.eq_orders_false` (`TwoPoleEqMain.lean`, which needs only Mathlib).
`twoPole_ne_of_108` is the `hne` hypothesis of `isEmpty_twoPoleData_of_108_of` /
`halves_of_108_of` (`DUnAssembly.lean`).

The ring hom `ψ` is the one behind `cx`, written as in `Glue/TwoConj.lean`
(`ψ_eq_cx` holds by `rfl` there).
-/

noncomputable section

namespace JSP773

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

namespace TwoPoleNe

open OAI.NumberTheory.Transcendence

/-- The embedding `K → ℂ` underlying `cx`. -/
def ψ : K →+* ℂ := (algebraMap qbar ℂ).comp (toQbar : K →+* qbar)

theorem ψ_eq_cx (z : K) : ψ z = cx z := rfl

end TwoPoleNe

/-- Two-pole data with `4 ≤ ℓ < k` cannot have equal pole orders. -/
theorem twoPole_ne_of_four {k ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hk : ℓ < k) (D : TwoPoleData k ℓ) :
    D.m ≠ D.n := by
  haveI : CharZero K := RingHom.charZero TwoPoleNe.ψ
  intro he
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, he]
  refine TwoPoleEq.eq_orders_false TwoPoleNe.ψ hℓ hk D.m_pos D.degF hG D.F0 D.G0
    (fun i => by rw [TwoPoleNe.ψ_eq_cx]; exact D.realF i)
    (fun i => by rw [TwoPoleNe.ψ_eq_cx]; exact D.realG i) ?_
  intro τ hτ
  have h := D.matching τ hτ
  rw [← he] at h
  exact h

/-- The `hne` input of `halves_of_108_of`. -/
theorem twoPole_ne_of_108 :
    ∀ (k ℓ : ℕ), 108 ≤ ℓ → ℓ < k → ∀ D : TwoPoleData k ℓ, D.m ≠ D.n :=
  fun _ _ hl hk D => twoPole_ne_of_four (by omega) hk D

end JSP773
