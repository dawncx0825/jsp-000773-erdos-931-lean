import JSP773.TriC1Def

/-!
# Appendix C (k = ℓ = 3): the block checker of the full `marks` replay (task T15), data layer

`JSP773.TriC0.blockOKT` checks one block `(r, h, X, Y)` against the expansion table hoisted out of
the block loop, and `JSP773.TriC1.block_sound` turns that into the per-term statement `specCoef … =
0` provided the table's truncation `capT` is at least the block's own `cap = w − X − Y − 1`.

The table is built at
`capT = max { w − X − Y − 1 : the block (r, h, X, Y) carries a row }`
(10 / 11 / 11 for `triple-{high,middle,low}`), which is the cheapest truncation that serves every
block carrying a row — the kernel cost of a block is dominated by `filterCap` walking the table of
every active `k`, so a larger `capT` is paid for in every block (measured: `capT = w − 3`, the value
`JSP773.TriC1.capMax` fixes, costs 28% more kernel work over the three certificates).

The blocks with a *larger* own `cap`, i.e. `X + Y` below the minimum of the row-carrying blocks,
carry no row whatsoever: their every aggregate `zOf` vanishes, so `rowsET` skips every `k` and the
merged list `E` is empty, whatever table it is handed.  For them `blockOKA` therefore passes the
block its *own* expansion `expandAll two c.shF c.shG (w − X − Y − 1) c.jets`, a term the kernel never
forces (`rowsET` only matches the spine of the table, and `List.cons` is lazy in its head), and
`block_sound` applies with `capT := w − X − Y − 1` and `hL := rfl`.  No block is left out, so the
replay covers all of `JSP773.TriC1.blockList` with no side condition — see
`JSP773.TriC4.marksA_sound`.

No `import Mathlib`: the generated `Cert/TriC4Blk*` modules evaluate `marksOKA` with
`decide +kernel` and must not drag it in.
-/

namespace JSP773.TriC4

open JSP773.TriC0 JSP773.TriC1

/-- The truncation bound of one block: `w − X − Y − 1`. -/
def capOf (c : Cert) (X Y : Nat) : Nat := c.w - X - Y - 1

/-- **One block, with a fallback table.**  Against the hoisted table `Ltab` when its truncation
`capT` covers this block, and against the block's own expansion otherwise (which only happens for
blocks that carry no row, where nothing is expanded at all). -/
def blockOKA1 (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y : Nat) : Bool :=
  if capOf c X Y ≤ capT then blockOKT c Ltab centF centG X Y
  else blockOKT c (expandAll two c.shF c.shG (capOf c X Y) c.jets) centF centG X Y

/-- `blockOKA1` on a packed block, as `JSP773.TriC1.blockList` stores them. -/
def blockOKA (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (b : Bool × Bool × Nat × Nat) : Bool :=
  blockOKA1 c two Ltab capT b.1 b.2.1 b.2.2.1 b.2.2.2

/-- **The whole `marks` check of a certificate**, as one decidable statement over a list of blocks.
It is evaluated in slices `((bs.drop lo).take n).all …`, glued back by `JSP773.TriC4.all_step` /
`all_done`. -/
def marksOKA (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (bs : List (Bool × Bool × Nat × Nat)) : Bool :=
  bs.all (blockOKA c two Ltab capT)

end JSP773.TriC4
