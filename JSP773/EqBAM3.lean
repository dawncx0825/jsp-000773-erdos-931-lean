import JSP773.EqBAM3Fib
import JSP773.EqBAM2CoreCx

/-!
# Appendix A milestone M3: the two-pole case with equal per-pole orders is impossible

```
theorem twoPole_not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (h : D.m = D.n) : False
```

This is the frozen `JSP773.TwoPoleData.not_equal_degree` of `JSP773/EqBMile.lean`.  It is the
composite of two halves, neither of which uses Venkat's Theorem 3.1 or Bilu–Tichy:

* the **endgame**, `TwoPoleData.not_equal_degree_of_conic` in `JSP773/EqBAM3Conic.lean` (another
  agent): from a monic quadratic `U` and a quadratic `W` with `U(F/X^m) = W(G/X^n)`, derive `False`;
* the **upstream half**, Venkat §4.8, in `JSP773/EqBAM3Avg.lean` (the rational averaging core) and
  `JSP773/EqBAM3Fib.lean` (the pencil, the Laurent traces and the zero count).

Everything realness is used for in the upstream half is the single hypothesis `hsq` of
`M3F.conic_of_matching`, discharged here: the quantity
`z = (r₊² - r₋²)/(2r₊r₋)`, `r₊ = lc G / lc F`, `r₋ = G(0)/F(0)`, is a *real* element of `K`
(`EqBA2.IsRealPoly.leadingCoeff`, `.eval_zero`), so a rational number equal to `z²` is
nonnegative (`EqBA2.rat_pos_of_real_sq`, or `z = 0`).  Together with `λ ≤ 1` from the stochastic
bound this gives `λ = 1`, i.e. `r₊² = r₋²`, which is what makes `lc W = 1/r₊²` cancel the leading
term and what Venkat §4.8 obtains from Cauchy–Schwarz.

## Coordinate convention (the one place a sign error would hide)

`JSP773.EqB.LTr` and `JSP773.EqB.M3F.lvl` work with the **level** `i`: the marked points of the
`F`-pencil at level `i` satisfy `F + i·X^m = 0`, i.e. `f = F/X^m = -i`.  The endgame's `U`, `W` are
polynomials in the **value** of `f` resp. `g`.  The two polynomials handed over by
`M3F.conic_of_matching` are therefore already the `-X`-composites of the level polynomials: the
monic one is `X² - g·X` where the level polynomial is `X² + g·X`, and `W` likewise has its linear
coefficient negated.  This is checked by the kernel, not by hand: `M3F.conic_of_matching` proves the
identity `conicClear m U F = conicClear m W G` about `D.F` and `D.G` themselves, and
`conicClear_eval` pins `conicClear m U F` to `τ^(2m)·U(F(τ)/τ^m)` — the value coordinate.
-/

noncomputable section

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

attribute [local instance] Classical.decEq

/-- **Milestone M3** (power separation, two poles): the per-pole orders cannot be equal. -/
theorem twoPole_not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (h : D.m = D.n) : False := by
  have hG : D.G.natDegree = 2 * D.m := by rw [D.degG, h]
  -- the matching, with `n` replaced by `m`
  have hmatch : ∀ τ : K, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (D.F.eval τ + (i : K) * τ ^ D.m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 ℓ, (D.G.eval τ + (j : K) * τ ^ D.m)) = 0) := by
    intro τ hτ
    have hmt := D.matching τ hτ
    rw [← h] at hmt
    exact hmt
  -- realness: `z = (r₊² - r₋²)/(2 r₊ r₋)` is real, so a rational square of it is `≥ 0`
  have hraR : EqBA2.IsRealVal D.F.leadingCoeff := EqBA2.IsRealPoly.leadingCoeff D.realF
  have hrbR : EqBA2.IsRealVal (D.F.eval 0) := EqBA2.IsRealPoly.eval_zero D.realF
  have hrcR : EqBA2.IsRealVal D.G.leadingCoeff := EqBA2.IsRealPoly.leadingCoeff D.realG
  have hrdR : EqBA2.IsRealVal (D.G.eval 0) := EqBA2.IsRealPoly.eval_zero D.realG
  have hzreal : EqBA2.IsRealVal
      ((((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2))
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) :=
    (((hrcR.div hraR).pow 2).sub ((hrdR.div hrbR).pow 2)).div
      ((EqBA2.isRealVal_two.mul (hrcR.div hraR)).mul (hrdR.div hrbR))
  have hsq : ∀ q : ℚ, (q : K) =
      (((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2)
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) ^ 2 →
      0 ≤ q := by
    intro q hq
    by_cases hz0 : (((D.G.leadingCoeff / D.F.leadingCoeff) ^ 2 - (D.G.eval 0 / D.F.eval 0) ^ 2)
        / (2 * (D.G.leadingCoeff / D.F.leadingCoeff) * (D.G.eval 0 / D.F.eval 0))) = 0
    · rw [hz0] at hq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hq
      have : q = 0 := by exact_mod_cast hq
      exact le_of_eq this.symm
    · exact le_of_lt (EqBA2.rat_pos_of_real_sq hz0 hzreal hq.symm)
  -- Venkat §4.8 (the upstream half)
  obtain ⟨U, W, hUm, hUd, hWd, hUW⟩ :=
    M3F.conic_of_matching hℓ hk D.m_pos D.degF hG D.F0 D.G0 hmatch hsq
  -- the endgame
  refine D.not_equal_degree_of_conic hℓ hk h U W hUm hUd hWd ?_
  rw [← h]
  exact hUW

end JSP773.EqB
