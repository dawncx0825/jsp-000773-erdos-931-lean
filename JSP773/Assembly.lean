import JSP773.Gluing
import JSP773.Statement

/-!
# Assembly: Erdős 931 from the exceptional-curve statement

`ExceptionalFinite` is what stage 3 must prove: on an exceptional curve only finitely many
pairs with `x + k ≤ y` and equal prime supports lie on the curve.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial

/-- The stage-3 statement. -/
def ExceptionalFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ s : Curve, Exceptional k ℓ s →
    {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
      eval (pt q.1 q.2) s.poly = 0}.Finite

theorem erdos931_of_exceptionalFinite (h : ExceptionalFinite) : Erdos931Statement := by
  intro k ℓ hℓ hk
  obtain ⟨ps, hps, hfin⟩ := reduce_to_curves k ℓ hℓ hk
  have hcurve : ∀ p ∈ ps, {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧
      (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧ eval (pt q.1 q.2) p = 0}.Finite := by
    intro p hp
    obtain ⟨s, rfl, hex⟩ := hps p hp
    exact h k ℓ hℓ hk s hex
  refine (hfin.union (ps.finite_toSet.biUnion hcurve)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpf⟩
  have hpf' : (blk k x).primeFactors = (blk ℓ y).primeFactors := hpf
  by_cases hall : ∀ p ∈ ps, eval (pt x y) p ≠ 0
  · exact Or.inl ⟨by omega, hpf', hall⟩
  · push Not at hall
    obtain ⟨p, hp, h0⟩ := hall
    exact Or.inr (Set.mem_biUnion hp ⟨hxy, hpf', h0⟩)

end JSP773
