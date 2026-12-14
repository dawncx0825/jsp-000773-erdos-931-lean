import Mathlib

/-!
# Erdős problem 931 (JSP-000773): the statement

Copied verbatim from Formal Conjectures, `FormalConjectures/ErdosProblems/931.lean`,
theorem `Erdos931.erdos_931` (body unchanged).
-/

namespace JSP773

/-- Formal Conjectures `Erdos931.erdos_931`, body verbatim. -/
def Erdos931Statement : Prop :=
  ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite

/-- The solution set for fixed block lengths. -/
def Sol (k ℓ : ℕ) : Set (ℕ × ℕ) :=
  { p | p.1 + k ≤ p.2 ∧
      (∏ i ∈ Finset.Icc 1 k, (p.1 + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 ℓ, (p.2 + j)).primeFactors }

end JSP773
