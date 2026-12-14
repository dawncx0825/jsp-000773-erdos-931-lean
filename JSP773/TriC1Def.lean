import JSP773.TriC0

/-!
# Appendix C (k = ℓ = 3): the soundness bridge for the `marks` certificate, data layer (task T8)

This file carries the *computable* ingredients of the bridge `JSP773.TriC1`:

* `certWF` — a cheap decidable well-formedness check on a `Cert`.  It is **needed for soundness**,
  not cosmetic: the checker of `JSP773.TriC0` packs `(grp, u₂, v₂)` into one sort key
  `grp * 1024 + u₂ * 32 + v₂` and encodes the label multiset pair `(D₁, D₂)` in base `β = w + 1`,
  so entries of *different* classes would collide (and the check pass vacuously) unless
  `u₂, v₂ < 32` and the label multiplicities stay below `β`.
* `ecode` / `codeOf` / `kOf` — the mathematical meaning of `grp` and of the sort key.
* `blocksOf`, `capMax` — the two names used by the frozen statement `marks_sound`.

No `import Mathlib`, so that these can be evaluated by `decide +kernel` next to the block checks.
-/

namespace JSP773.TriC1

open JSP773.TriC0

/-- `powersFrom b v n = [v, v*b, …, v*b^{n-1}]`. -/
def powersFrom (b : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | v, n + 1 => v :: powersFrom b (v * b) n

/-- Well-formedness of one `B_k`: the declared bidegree dominates every monomial's and every
label is a real jet index `1 ≤ i ≤ o`. -/
def jetWF (c : Cert) (j : Jet) : Bool :=
  decide (j.u ≤ c.w) && decide (j.v ≤ c.w) &&
    j.ms.all fun m =>
      decide (m.c.length ≤ j.u) && decide (m.d.length ≤ j.v) &&
        m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o)) &&
        m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ c.o))

/-- **The well-formedness check.**  `shF`, `shG` really are the base-`β` place values, the row
grouping has the length of the jet list, every exponent is in the range tabulated by `facTab`, and
`w < 32` keeps `(grp, u₂, v₂)` separated in the sort key. -/
def certWF (c : Cert) : Bool :=
  decide (3 ≤ c.w) && decide (c.w < 32) && decide (1 ≤ c.o) &&
    (c.shF == powersFrom (c.w + 1) 1 c.o) &&
    (c.shG == powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o) &&
    (c.rows.length == c.jets.length) &&
    c.jets.all (jetWF c) &&
    c.rows.all (fun rs => rs.all fun r => decide (r.a ≤ c.w) && decide (r.b ≤ c.w))

/-- Every `(r, h, X, Y)` with `X, Y ≥ 1` and `X + Y < w`; `[]` for a certificate that fails
`certWF`.  (A narrower list — e.g. only the blocks that carry a row, as
`tools_c/gen_tric0.py:all_blocks` enumerates — may replace `blockList` without touching any proof
in `JSP773.TriC1`: the soundness proof uses `hblock` only through `certWF c`, `1 ≤ X`, `1 ≤ Y`
and `X + Y < c.w`.) -/
def blockList (c : Cert) : List (Bool × Bool × Nat × Nat) :=
  [false, true].flatMap fun cF =>
    [false, true].flatMap fun cG =>
      (List.range c.w).flatMap fun X0 =>
        (List.range c.w).filterMap fun Y0 =>
          if (X0 + 1) + (Y0 + 1) < c.w then some (cF, cG, X0 + 1, Y0 + 1) else none

/-- The blocks of a certificate. -/
def blocksOf (c : Cert) : List (Bool × Bool × Nat × Nat) :=
  if certWF c then blockList c else []

/-- The truncation bound at which the hoisted expansion table is built: `c.w - Xmin - Ymin - 1`
for the `Xmin = Ymin = 1` of `blockList`.  Any other `capT` with `c.w - X - Y - 1 ≤ capT < c.w`
works too — use `block_sound` / `blockG_sound`, which take it as a parameter (the generator builds
the table at the maximum over the blocks that *carry a row*, which is smaller: 10, not 14, for
`triple-high`). -/
def capMax (c : Cert) : Nat := c.w - 3

/-- The `grp` code of one side's label multiset: `Σ_{i ∈ D} sh_{i-1}`. -/
def ecode (sh : List Nat) : List Nat → Nat
  | [] => 0
  | i :: D => sh.getD (i - 1) 0 + ecode sh D

/-- The `grp` code of a label multiset pair. -/
def codeOf (c : Cert) (D₁ D₂ : List Nat) : Nat := ecode c.shF D₁ + ecode c.shG D₂

/-- The sort key of the entry carrying `S^{D₁} T^{D₂}` in the expansion of a `B_k` of
bidegree `(u, v)`. -/
def kOf (c : Cert) (u v : Nat) (D₁ D₂ : List Nat) : Nat :=
  codeOf c D₁ D₂ * 1024 + (u - D₁.length) * 32 + (v - D₂.length)

end JSP773.TriC1
