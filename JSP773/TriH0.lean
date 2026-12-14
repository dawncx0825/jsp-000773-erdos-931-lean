import JSP773.TriD0
import JSP773.TriC1Def

/-!
# The general §5 format: the marked-point specification and checker (the `hmark` half, step 0)

`JSP773/TriD0.lean` is the computable layer of the manuscript's general §5 format *at infinity*
(the class polynomial and the slope checks).  This file is the same layer **at a common marked
point**: the general-format counterpart of `JSP773.TriC0.specCoef` and of the `blockOK*` family.

## The design decision: two-sided, not one-sided

`src/data/verify_small.py:regularity` runs the **one-sided** route — `verify_931_triples.expansion`
replaces every `F_i` by its exact leading constant `p(−1)^{i−1}` and only the `G_i` by
`q(−1)^{i−1} + T_i`, so the only label classes it ever examines are `D₁ = []`.  That route is not
available in the layer this development works in: dropping the `f`-side error terms is sound only
after a change to an `f`-adapted local coordinate together with the reparametrisation invariance of
every `B_k` (the derivation test of `verify_931_triples.check_polys`), and neither exists over the
global coordinate `t` of `RatFunc 𝕜`.  The order filtration `JSP773.TriC2.ordGE_aeval`, which is
what turns vanishing coefficients into `ord_τ (x^w J) ≥ w`, quantifies over **every** monomial of
the formal expansion, hence over every `(X, Y, D₁, D₂)`.

So `specCoefG` below keeps the error terms on both sides, exactly as `JSP773.TriC0.specCoef` does
(`marks_low` is already stated for every `D₁`).  **The cost** is that the `D₁ ≠ []` equations are
not the ones `verify_small.py` checks: they are extra, and rest on this development's own
recomputation.  They were recomputed in Python before being formalised — for the 48 identities of
the five length pairs `(4,3), (5,3), (5,4), (6,3), (7,3)`, the one-sided route is 39 796 equations
and the two-sided route 102 093, and all of them hold.

## The shape

A level of a side is a triple `(v, R, e)` of `JSP773.TriD.SideG.levs`.  At a common marked point of
level `(v_f, R_f, e_f)` on the `f` side and `(v_g, R_g, e_g)` on the `g` side, with local
multiplicities `p`, `q`:

* `facIG` — the coefficient of `ϖ^Z` in `ϖ^{e} (ϖ + v)^{str·a}`, i.e. what one row contributes at
  level `Z`.  This is `verify_small.py`'s `comb(a,i) * X**(a-i)` together with the shift by the
  prefactor exponent `h`: **signed**, because a general grid value `v` is negative at half the
  levels.  `JSP773.TriC2.facI` is not usable: its two cases are `v = 0` (where only `Z = s + 2a`
  survives) and the *pair* of outer levels `v = ±1` read through `ϖ = f² − 1`.
* `rowAggG` — `Σ_rows C · facIG_f · facIG_g`, times the residue powers `R_f^u R_g^v`
  (`verify_small.py`'s `c = z * R**u * S**v`).
* `specCoefG` — the coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `x^w J`, as a plain double sum.

## The checker

Rather than re-deriving the sorted-merge aggregation of `JSP773.TriC0`, the checker reuses it:
`certAt` is the certificate whose rows have already been aggregated to one row `⟨0, 0, z⁺, z⁻⟩`
per `k`, with `A := X` and `B := Y`.  At `centF = centG = false` the two-level row factor
`JSP773.TriC0.facI false sBase aBase X a` is `binom 0 0 = 1` on such a row, so
`JSP773.TriC0.specCoef (certAt …) false false X Y p q D₁ D₂` **is** `specCoefG`
(`specCoefG_eq_specCoef`), and `JSP773.TriC1.block_sound` applies verbatim, with one and the same
hoisted table `Ltab` for every block of the certificate (`certAt` changes neither `jets` nor
`shF`/`shG`).
-/

namespace JSP773.TriH

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9 JSP773.TriD JSP773.TriC1

/-! ## The row factor of a general level -/

/-- **The row factor of a general level.**  `facIG (v, R, e) str Z a` is the coefficient of `ϖ^Z`
in `ϖ^e · (ϖ + v)^{str·a}`, `ϖ = f − v`: the general-format `JSP773.TriC2.facI`.  Unlike the latter
it is signed, `v` being negative at half the levels of a grid. -/
def facIG (lev : Int × Int × Nat) (str Z a : Nat) : Int :=
  if Z < lev.2.2 then 0
  else (binom (str * a) (Z - lev.2.2) : Int) * lev.1 ^ (str * a - (Z - lev.2.2))

/-- **The row aggregate of one `k`** at the level pair and the level powers `(X, Y)`:
`(Σ_rows C · facIG_f(X, a) · facIG_g(Y, b)) · R_f^u · R_g^v`. -/
def rowAggG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat) : Int :=
  ((c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a * facIG lg T.str Y r.b) 0)
    * lf.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).u * lg.2.1 ^ (c.jets.getD k ⟨0, 0, []⟩).v

/-- **The general marked-point specification.**  The coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in
`x^w J` at the level pair `(lf, lg)` and the multiplicities `(p, q)`, written as a plain double sum
with no sorting, merging, aggregation or truncation.  `JSP773.TriC0.specCoef` is the two-level
analogue. -/
def specCoefG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y p q : Nat)
    (D₁ D₂ : List Nat) : Int :=
  (List.range c.jets.length).foldl (fun acc k =>
    let j := c.jets.getD k ⟨0, 0, []⟩
    acc + rowAggG c S T lf lg X Y k *
      (j.ms.foldl (fun a m =>
        a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0) *
      (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)) 0

/-! ## The aggregated certificate -/

/-- An integer as a single certificate row with no function factor. -/
def rowOfInt (z : Int) : Row := ⟨0, 0, z.toNat, (-z).toNat⟩

/-- **The aggregated certificate** of one block: the rows of each `k` replaced by the single row
carrying `rowAggG`, with `A := X` and `B := Y` so that the two-level row factor is `1`.  Neither
`jets` nor `shF`/`shG` nor `w`, `o` change, so one hoisted expansion table serves every block. -/
def certAt (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) : Cert :=
  { c with
    A := X, B := Y,
    rows := (List.range c.jets.length).map
      (fun k => [rowOfInt (rowAggG c S T lf lg X Y k)]) }

/-! ## Side checks -/

/-- The entries of an integer list are pairwise distinct. -/
def distinctU : List Int → Bool
  | [] => true
  | v :: l => l.all (fun u => !(u == v)) && distinctU l

/-- **The marked-point side check**: every residue is nonzero (the normalisation `r⁻¹` of the jets
needs it) and the grid values are pairwise distinct (so that at most one level is hit at a regular
point, and the complementary half of the prefactor is a unit).  `JSP773.TriD.sideOK` checks
neither. -/
def sideMarkOK (S : SideG) : Bool :=
  S.levs.all (fun l => !(l.2.1 == 0)) && distinctU (S.levs.map (fun l => l.1))

/-- **The extra well-formedness** the aggregated certificate needs and `JSP773.TriD.certWFG` does
not have: the bounds and the place values of `JSP773.TriC1.certWF`.  (`certWFG` does not imply the
bidegree bounds, because a `B_k` with no monomial passes it vacuously.) -/
def certWFX (c : Cert) : Bool :=
  decide (3 ≤ c.w) && decide (c.w < 32) &&
    (c.shF == powersFrom (c.w + 1) 1 c.o) &&
    (c.shG == powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o) &&
    c.jets.all (jetWF c)

/-- **The truncation bound of the function factors**: every row of the certificate contributes only
levels `Z ≤ bnd`, at every level of either side. -/
def bndOK (c : Cert) (S T : SideG) (bnd : Nat) : Bool :=
  S.levs.all (fun l =>
      c.rows.all (fun rs => rs.all (fun r => decide (l.2.2 + S.str * r.a ≤ bnd)))) &&
    T.levs.all (fun l =>
      c.rows.all (fun rs => rs.all (fun r => decide (l.2.2 + T.str * r.b ≤ bnd))))

/-! ## The blocks of the general marked-point check -/

/-- Every `(lf, lg, X, Y)` with `X, Y ≥ 1` and `X + Y < w`: the blocks a certificate has to pass.
The truncation `pX + qY + ΣD₁ + ΣD₂ < w` with `p, q ≥ 1` forces `1 ≤ X, Y` and `X + Y < w`, and
the levels `X = 0`, `Y = 0` are free because every level exponent is positive. -/
def blocksG (c : Cert) (S T : SideG) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  S.levs.flatMap fun lf =>
    T.levs.flatMap fun lg =>
      (List.range c.w).flatMap fun X0 =>
        (List.range c.w).filterMap fun Y0 =>
          if (X0 + 1) + (Y0 + 1) < c.w then some (lf, lg, X0 + 1, Y0 + 1) else none

/-- **One block of the general marked-point check**, against the hoisted expansion table. -/
def blockOKGen (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (b : (Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) : Bool :=
  blockOKT (certAt c S T b.1 b.2.1 b.2.2.1 b.2.2.2) Ltab false false b.2.2.1 b.2.2.2

/-- **A chunk of the general marked-point check**: many blocks in one declaration. -/
def chunkOKGen (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (bs : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat)) : Bool :=
  bs.all (blockOKGen c S T Ltab)

/-- **The whole general marked-point check.** -/
def marksOKG (c : Cert) (S T : SideG) (Ltab : List (List Ent)) : Bool :=
  chunkOKGen c S T Ltab (blocksG c S T)

/-! ## Gluing lemmas for chunked kernel replays

(Cloud ruling of 2026-12-14: a chunked replay must be joined back by a lemma.) -/

/-- **Gluing lemma** for a chunked replay of the block list. -/
theorem chunkOKGen_append (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (a b : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat)) :
    chunkOKGen c S T Ltab (a ++ b)
      = (chunkOKGen c S T Ltab a && chunkOKGen c S T Ltab b) :=
  List.all_append

/-- **Gluing lemma**: the whole check is the chunked check on the whole block list. -/
theorem marksOKG_eq (c : Cert) (S T : SideG) (Ltab : List (List Ent)) :
    marksOKG c S T Ltab = chunkOKGen c S T Ltab (blocksG c S T) := rfl

end JSP773.TriH
