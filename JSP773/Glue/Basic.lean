import JSP773.Glue.Defs

/-!
# The descent of Liu §1: definitions shared by all steps

Route (see `oai_cross/jsp773/DESIGN.md`, section "GlueStatement"):

1. `exists_normal`: from the hypotheses of `PolyFinite` and an infinite `ParamSet`, build two
   rational functions `f, g ∈ K(t)` with at most two *bad* points (poles of `f` or `g`, and points
   where exactly one of `f, g` takes a marked value `-1..-k` resp. `-1..-ℓ`), all of them finite
   (`∞` is good), and infinitely many solution values. (Change of variable `τ = c + 1/s` with `c`
   generic.)
2. `exists_normal_gen`: by Lüroth (`RatFunc.Luroth.algEquiv`) we may assume `K(f, g) = K(t)`.
3. `exists_normal_rat`: Galois descent. Put three solution parameters at `0, 1, 2`; for
   `σ ∈ Aut(K/ℚ)` the inverse map gives a Möbius `μ` with `f ∘ μ = fᵠ`, `g ∘ μ = gᵠ` fixing
   `0, 1, 2`, so `μ = id`: `f, g ∈ ℚ(t)` and the solution parameters are rational.
4. `classify`: the pole set is Galois-stable of size `1` or `2`.
   one rational pole → `OnePoleData`; two rational poles → finitely many values (integrality);
   conjugate non-real poles → finitely many values (boundedness on ℝ);
   conjugate real poles → `TwoPoleData`.
-/

namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

noncomputable section

/-- `τ` is a pole of `f` (zero of the reduced denominator). -/
def IsPole (f : RatFunc K) (τ : K) : Prop := f.denom.eval τ = 0

/-- Value at a non-pole. -/
def val (f : RatFunc K) (τ : K) : K := f.num.eval τ / f.denom.eval τ

/-- `f` takes one of the marked values `-1, …, -k` at the non-pole `τ`. -/
def Marked (k : ℕ) (f : RatFunc K) (τ : K) : Prop :=
  ¬ IsPole f τ ∧ ∃ i ∈ Finset.Icc 1 k, val f τ = -(i : K)

/-- Bad finite points: poles of `f` or `g`, and unmatched marked points. -/
def Bad (k ℓ : ℕ) (f g : RatFunc K) : Set K :=
  {τ | IsPole f τ ∨ IsPole g τ ∨ ¬ (Marked k f τ ↔ Marked ℓ g τ)}

/-- `f` is regular at `∞`. -/
def RegInf (f : RatFunc K) : Prop := f.num.natDegree ≤ f.denom.natDegree

/-- Value at `∞` (meaningful when `RegInf f`). -/
def valInf (f : RatFunc K) : K := f.num.coeff f.denom.natDegree / f.denom.leadingCoeff

def MarkedInf (k : ℕ) (f : RatFunc K) : Prop := ∃ i ∈ Finset.Icc 1 k, valInf f = -(i : K)

/-- `∞` is not a bad point. -/
def GoodInf (k ℓ : ℕ) (f g : RatFunc K) : Prop :=
  RegInf f ∧ RegInf g ∧ (MarkedInf k f ↔ MarkedInf ℓ g)

/-- Solution values attained at parameters in a set `S`. -/
def Values (k ℓ : ℕ) (f g : RatFunc K) (S : Set K) : Set (ℕ × ℕ) :=
  {q | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
    ∃ τ ∈ S, ¬ IsPole f τ ∧ ¬ IsPole g τ ∧ val f τ = q.1 ∧ val g τ = q.2}

/-- The rational numbers inside `K`. -/
def ratPts : Set K := Set.range (algebraMap ℚ K)

/-- A rational function with rational coefficients (reduced form). -/
def IsRat (f : RatFunc K) : Prop := (∀ i, f.num.coeff i ∈ ratPts) ∧ (∀ i, f.denom.coeff i ∈ ratPts)

/-- Normal form of a curve carrying infinitely many solutions. -/
structure Normal (k ℓ : ℕ) where
  f : RatFunc K
  g : RatFunc K
  bad_fin : (Bad k ℓ f g).Finite
  bad_card : (Bad k ℓ f g).ncard ≤ 2
  inf : GoodInf k ℓ f g
  vals : (Values k ℓ f g Set.univ).Infinite

open Classical in
/-- Number of bad points on `P¹`, counting `∞`. -/
def badCount (k ℓ : ℕ) (f g : RatFunc K) : ℕ :=
  (Bad k ℓ f g).ncard + if GoodInf k ℓ f g then 0 else 1

/-- A curve carrying infinitely many solutions, `∞` possibly bad. -/
structure Curve (k ℓ : ℕ) where
  f : RatFunc K
  g : RatFunc K
  bad_fin : (Bad k ℓ f g).Finite
  bad_card : badCount k ℓ f g ≤ 2
  vals : (Values k ℓ f g Set.univ).Infinite

/-- `K(f, g) = K(t)`. -/
def Gen (f g : RatFunc K) : Prop :=
  IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) = ⊤

/-- Rational coefficients and infinitely many solution values at rational parameters. -/
def RatData (k ℓ : ℕ) (f g : RatFunc K) : Prop :=
  IsRat f ∧ IsRat g ∧ (Values k ℓ f g ratPts).Infinite

end

end JSP773.Glue
