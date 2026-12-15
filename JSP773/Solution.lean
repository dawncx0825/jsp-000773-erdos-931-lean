import JSP773.DLinksClosed
import JSP773.EqualLengths
import JSP773.Triples

/-! The full statement for disjoint blocks of length at least three. -/
namespace JSP773

/-- Both pole configurations are impossible on the diagonal. -/
theorem equalLengths_isEmpty (k : ℕ) (hk : 3 ≤ k) :
    IsEmpty (OnePoleData k k) ∧ IsEmpty (TwoPoleData k k) := by
  rcases hk.eq_or_lt with rfl | h
  · exact ⟨triples_onePole_isEmpty, triples_twoPole_isEmpty⟩
  · exact ⟨equalLengths_onePole_isEmpty h, equalLengths_twoPole_isEmpty h⟩

/-- All lengths in the reduction to exceptional curves. -/
theorem coreExclusion : CoreExclusion :=
  coreExclusion_of equalLengths_isEmpty DFiniteSlope.unequal_closed

/-- Erdős problem 931, with both cases discharged. -/
theorem erdos931_of_halves : Erdos931Statement :=
  erdos931_from_cases equalLengths_isEmpty DFiniteSlope.unequal_closed

/-- The original statement with all quantifiers displayed. -/
theorem erdos_931 :
    ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
      { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
        (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite :=
  erdos931_of_halves

#check equalLengths_isEmpty
#print axioms equalLengths_isEmpty
#check coreExclusion
#print axioms coreExclusion
#check erdos931_of_halves
#print axioms erdos931_of_halves
#check erdos_931
#print axioms erdos_931

end JSP773
