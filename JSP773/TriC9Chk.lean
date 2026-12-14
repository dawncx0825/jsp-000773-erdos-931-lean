import JSP773.TriC3Core

/-!
# Appendix C, general `(k, ℓ)`: the slack check at a *single* closed slope

`JSP773.TriC3.slackOK` guards itself with `intervalOK`, which rejects a degenerate range
`ln/ld = hn/hd`.  The general setting of the manuscript §5 (`verify_small.py`, where the slope
window of one identity is `L ≤ H` with `L = H` allowed — 75 of the 103 closed endpoints are single
points) needs the same check at one slope, so it is split off here.

`pointSlackOK c I J xn xd` is `JSP773.TriC3.slackOK` with both ends of the range equal to `xn/xd`
and nothing else: every certificate row's class `(i, j)` satisfies `i + j·ρ ≥ I + J·ρ` at
`ρ = xn/xd`.  Soundness is `JSP773.TriC9.slackOKG_of_pointSlackOK` in `JSP773/TriC9Ends.lean`.

Like `JSP773.TriC0` and `JSP773.TriC3Core`, this module is free of `import Mathlib`, so that a
generated data module can discharge `pointSlackOK c I J xn xd = true` by `decide +kernel` next to
the `endsOK` replay of the same endpoint.
-/

namespace JSP773.TriC9

open JSP773.TriC0 JSP773.TriC3

/-- One class satisfies the slack inequality at the single slope `xn/xd`: the `pairSlackOK` of
`JSP773.TriC3` with both ends of the range equal. -/
def pointSlack (xn xd I J : Int) (x : Int × Int) : Bool :=
  decide (0 ≤ xd * (x.1 - I) + xn * (x.2 - J))

/-- **`infinity`'s slack check at one closed slope `xn/xd`.**  Every certificate row's class
satisfies `i + j·ρ ≥ I + J·ρ` there.  `0 < xd` keeps the slope a genuine fraction. -/
def pointSlackOK (c : Cert) (I J xn xd : Int) : Bool :=
  decide (0 < xd) && (rowClasses c).all (pointSlack xn xd I J)

/-- **Gluing lemma** for a chunked kernel replay of `pointSlackOK`'s row scan (Cloud ruling of
2026-12-14: chunks must be joined back by a lemma).  No class is examined by it. -/
theorem pointSlack_all_append (xn xd I J : Int) (a b : List (Int × Int)) :
    (a ++ b).all (pointSlack xn xd I J)
      = (a.all (pointSlack xn xd I J) && b.all (pointSlack xn xd I J)) :=
  List.all_append

/-! ## The `(k, ℓ)` level data

`JSP773.TriC2.markR`, `markRInv`, `markU` and `JSP773.TriC0.facTab` carry the level structure of the
`k = 3` grid as a single `Bool` (`false` = outer, `true` = centre), because the three-point centred
grid has exactly two kinds of level.  A `k`-point grid has `k` of them, indexed by `i < k`; this is
`marks(r, a, s)` of `src/data/verify_small.py`:

  `v = 2i + 1 − k`,   `R = (−1)^i · C(k−1, i)`,   `exponent = (if v = 0 then s else A)`.

`gridV`, `gridR`, `gridE` below are those three, and `preLev`, `rowIG`, `rowJG` are the degree
bookkeeping of `verify_small.py:infinity` (`xf`, `yf`, `i`, `j`).  The `k = 3` bridges
(`gridR_three_*`, `rowIG_three`, …) are in `JSP773/TriC9Grid.lean`.
-/

/-- The doubled grid value of level `i` of a `k`-point centred grid: `v = 2i + 1 − k`.  For `k = 3`
the values are `−2, 0, 2`, i.e. twice the Appendix C grid `{1, 0, −1}`. -/
def gridV (k i : Nat) : Int := 2 * (i : Int) + 1 - (k : Int)

/-- The level constant (the residue of the invariant logarithmic differential) at level `i`:
`R = (−1)^i · C(k−1, i)`.  For `k = 3` these are `1, −2, 1`, i.e. `JSP773.TriC2.markR false`,
`markR true`, `markR false`. -/
def gridR (k i : Nat) : Int :=
  (if i % 2 == 0 then 1 else -1) * ((binom (k - 1) i : Nat) : Int)

/-- The prefactor exponent carried by level `i`: the centre level `v = 0` carries `sB` (the
exponent `s` of `f` in `J`'s prefactor), every outer level carries `aB` (the exponent `A` of
`f² − 1`).  This is the third component of `verify_small.py:marks`. -/
def gridE (sB aB k i : Nat) : Nat := if gridV k i == 0 then sB else aB

/-- The degree the whole prefactor contributes at infinity, `verify_small.py`'s `xf`:
`2·⌊k/2⌋·A + s` for odd `k`, `2·⌊k/2⌋·A` for even `k`. -/
def preLev (sB aB k : Nat) : Int :=
  2 * ((k / 2 : Nat) : Int) * (aB : Int) + (if k % 2 == 1 then (sB : Int) else 0)

/-- `i = (k−1)·u − xf − a`: the exponent of `λ⁻¹` of a row in the general `(k, ℓ)` format, where a
row carries `f^a` (not `f^{2a}`).  `JSP773.TriC3.rowI` is `k = 3` with `a` doubled
(`JSP773.TriC9.rowIG_three`). -/
def rowIG (c : Cert) (k : Nat) (u a : Nat) : Int :=
  ((k : Int) - 1) * (u : Int) - preLev c.s c.A k - (a : Int)

/-- `j = (ℓ−1)·v − yf − b`, the `G`-side of `rowIG`. -/
def rowJG (c : Cert) (l : Nat) (v b : Nat) : Int :=
  ((l : Int) - 1) * (v : Int) - preLev c.t0 c.B l - (b : Int)

end JSP773.TriC9
