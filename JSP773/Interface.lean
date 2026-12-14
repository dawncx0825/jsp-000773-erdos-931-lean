import JSP773.PolyReduction

/-!
# JSP-000773: interface between the arithmetic glue and the algebraic exclusion

Peilin Liu's proof, after its §1 reduction, works with one of two normalised situations over `ℂ`:

* **one pole**: real polynomials `F, G` (degrees `m ≤ n`, `m ≥ 1`) such that at most one parameter value is a
  zero of exactly one of `∏_{i=1}^k (F + i)` and `∏_{j=1}^ℓ (G + j)`;
* **two poles**: real Laurent polynomials `F/t^m, G/t^n` with poles of order `m, n` at both `0` and `∞`
  (`m ≤ n`), whose marked preimages in `ℂ^×` coincide.

In both cases infinitely many parameter values give admissible pairs. `CoreExclusion` says neither
situation occurs; `GlueStatement` says that `PolyFinite` follows from `CoreExclusion`. Together they give
Erdős 931 (`erdos931_of_core`).
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

/-- Complex value of an algebraic number. -/
def cx (z : K) : ℂ := (toQbar z : ℂ)

/-- A polynomial with real coefficients. -/
def IsRealPoly (p : K[X]) : Prop := ∀ i, (cx (p.coeff i)).im = 0

/-- Parameter values where exactly one of two polynomials vanishes. -/
def xorZeros (A B : K[X]) : Set K := {τ | (A.eval τ = 0 ∧ B.eval τ ≠ 0) ∨ (A.eval τ ≠ 0 ∧ B.eval τ = 0)}

/-- The one-pole situation. -/
structure OnePoleData (k ℓ : ℕ) where
  F : K[X]
  G : K[X]
  realF : IsRealPoly F
  realG : IsRealPoly G
  degF_pos : 1 ≤ F.natDegree
  deg_le : F.natDegree ≤ G.natDegree
  matching : (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).Finite ∧
    (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).ncard ≤ 1
  infinite : {τ : K | ∃ x y : ℕ, F.eval τ = x ∧ G.eval τ = y ∧ x + k ≤ y ∧
    (blk k x).primeFactors = (blk ℓ y).primeFactors}.Infinite

/-- The two-pole situation, poles at `0` and `∞`: `f = F/t^m`, `g = G/t^n`. -/
structure TwoPoleData (k ℓ : ℕ) where
  F : K[X]
  G : K[X]
  m : ℕ
  n : ℕ
  realF : IsRealPoly F
  realG : IsRealPoly G
  m_pos : 1 ≤ m
  m_le : m ≤ n
  F0 : F.eval 0 ≠ 0
  G0 : G.eval 0 ≠ 0
  degF : F.natDegree = 2 * m
  degG : G.natDegree = 2 * n
  matching : ∀ τ : K, τ ≠ 0 →
    ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ n)) = 0)
  infinite : {τ : K | τ ≠ 0 ∧ ∃ x y : ℕ, F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ n ∧ x + k ≤ y ∧
    (blk k x).primeFactors = (blk ℓ y).primeFactors}.Infinite

/-- Peilin §§2–3 and Appendices A–D, plus power separation: neither situation occurs. -/
def CoreExclusion : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)

/-- Peilin §1 after the curve reduction (descent to a real parameter, no two rational poles,
equal pole orders, `m ≤ n`), in polynomial form. -/
def GlueStatement : Prop := CoreExclusion → PolyFinite

theorem erdos931_of_core (hg : GlueStatement) (hc : CoreExclusion) : Erdos931Statement :=
  erdos931_of_polyFinite (hg hc)

end JSP773
