import JSP773.Solution

/- Copyright 2025 The Formal Conjectures Authors. Apache-2.0. See NOTICE.md.
The type below is from google-deepmind/formal-conjectures at
1888ddd409b7063999cf825847611f92f786f481, FormalConjectures/ErdosProblems/931.lean.
Only the main theorem is used. -/
namespace Erdos931

theorem erdos_931 : ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
    { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite :=
  JSP773.erdos_931

#check erdos_931
#print axioms erdos_931
#print axioms JSP773.erdos931_of_halves
#print axioms JSP773.erdos_931

end Erdos931
