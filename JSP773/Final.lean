import JSP773.Core
import JSP773.Glue.Main

/-!
# JSP-000773 / Erdős 931: reduction to the two cases

`glue : GlueStatement` is proved. Erdős 931 therefore follows from `CoreExclusion` alone, and
`CoreExclusion` splits into the equal-length half (Appendices B, C) and the unequal-length half
(Appendix A §§1–2, §5, the main note §§1–5, Appendix D).
-/

noncomputable section

namespace JSP773

/-- Erdős 931 from `CoreExclusion`. -/
theorem erdos931_of_coreExclusion (hc : CoreExclusion) : Erdos931Statement :=
  erdos931_of_core glue hc

/-- Erdős 931 from the two halves of `CoreExclusion`. -/
theorem erdos931_from_cases
    (hEq : ∀ k : ℕ, 3 ≤ k → IsEmpty (OnePoleData k k) ∧ IsEmpty (TwoPoleData k k))
    (hUn : ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ < k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) :
    Erdos931Statement :=
  erdos931_of_coreExclusion (coreExclusion_of hEq hUn)

end JSP773
