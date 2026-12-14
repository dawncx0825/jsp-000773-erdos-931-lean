import JSP773.Interface

/-!
# JSP-000773: assembling `CoreExclusion` from the equal- and unequal-length halves

`CoreExclusion` splits along `ℓ = k` versus `ℓ < k`. The equal-length half is Peilin Liu's
Appendices B (`k = ℓ ≥ 4`) and C (`k = ℓ = 3`); the unequal-length half is Appendix A §§1–2, §5
together with the main note (§§1–5) and Appendix D.
-/

noncomputable section

namespace JSP773

/-- `CoreExclusion` from its two halves. -/
theorem coreExclusion_of
    (hEq : ∀ k : ℕ, 3 ≤ k → IsEmpty (OnePoleData k k) ∧ IsEmpty (TwoPoleData k k))
    (hUn : ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ < k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) :
    CoreExclusion := by
  intro k ℓ hℓ hk
  rcases eq_or_lt_of_le hk with h | h
  · exact h ▸ hEq ℓ hℓ
  · exact hUn k ℓ hℓ h

end JSP773
