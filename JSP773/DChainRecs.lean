/-
Appendix D, §4.1 — the records themselves, as Lean data.

`r{i}` is record `i` of `rank-intervals.json`, `s{i}` the header of record `i` of
`small-identities.json`.  Machine-written by `gen_recs_lean.py`; `DChainData` builds its
chains out of `recLink`/`srecLink` applied to these, so a chain cannot claim an interval the
record does not have.

Each rank record also carries a designated term `(r, a, b)` — fields 14..16 of the JSON row,
used by `record_no_relation`, not by the chain — kept here as `rt{i}` so the certificate
modules and the coverage layer read the same source.
-/
import JSP773.DSmallId

namespace JSP773.DChain.Recs

open JSP773.Comp

def r0 : Rec := { k := 6, l := 4, Ln := 5, Ld := 4, op := true, Hn := 4, Hd := 3, w := 5, x := 1, y := 2, u := 1, v := 0, I := -5, J := 4 }
def rt0 : Nat × Nat × Nat := (1, 4, 0)
def r1 : Rec := { k := 6, l := 4, Ln := 4, Ld := 3, op := true, Hn := 19, Hd := 14, w := 5, x := 1, y := 2, u := 1, v := 0, I := 19, J := -14 }
def rt1 : Nat × Nat × Nat := (5, 0, 6)
def r2 : Rec := { k := 7, l := 4, Ln := 3, Ld := 2, op := true, Hn := 8, Hd := 5, w := 5, x := 1, y := 2, u := 0, v := 0, I := -3, J := 2 }
def rt2 : Nat × Nat × Nat := (1, 2, 2)
def r3 : Rec := { k := 7, l := 4, Ln := 8, Ld := 5, op := true, Hn := 5, Hd := 3, w := 6, x := 2, y := 2, u := 0, v := 0, I := 10, J := -6 }
def rt3 : Nat × Nat × Nat := (4, 0, 4)
def r4 : Rec := { k := 7, l := 4, Ln := 5, Ld := 3, op := true, Hn := 12, Hd := 7, w := 6, x := 2, y := 2, u := 0, v := 0, I := -10, J := 6 }
def rt4 : Nat × Nat × Nat := (1, 2, 1)
def r5 : Rec := { k := 7, l := 4, Ln := 12, Ld := 7, op := false, Hn := 7, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 0, I := 7, J := -4 }
def rt5 : Nat × Nat × Nat := (4, 3, 9)
def r6 : Rec := { k := 7, l := 4, Ln := 7, Ld := 4, op := false, Hn := 2, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 2, J := -1 }
def rt6 : Nat × Nat × Nat := (3, 2, 9)
def r7 : Rec := { k := 7, l := 4, Ln := 2, Ld := 1, op := true, Hn := 7, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 0, I := -4, J := 2 }
def rt7 : Nat × Nat × Nat := (2, 2, 9)
def r8 : Rec := { k := 8, l := 4, Ln := 7, Ld := 4, op := false, Hn := 11, Hd := 6, w := 5, x := 1, y := 2, u := 1, v := 0, I := 11, J := -6 }
def rt8 : Nat × Nat × Nat := (3, 2, 4)
def r9 : Rec := { k := 8, l := 4, Ln := 11, Ld := 6, op := false, Hn := 2, Hd := 1, w := 5, x := 1, y := 2, u := 0, v := 1, I := 2, J := -1 }
def rt9 : Nat × Nat × Nat := (2, 4, 2)
def r10 : Rec := { k := 8, l := 4, Ln := 2, Ld := 1, op := true, Hn := 15, Hd := 7, w := 6, x := 2, y := 2, u := 0, v := 0, I := -4, J := 2 }
def rt10 : Nat × Nat × Nat := (2, 2, 2)
def r11 : Rec := { k := 8, l := 4, Ln := 15, Ld := 7, op := false, Hn := 5, Hd := 2, w := 7, x := 2, y := 1, u := 0, v := 0, I := -4, J := 2 }
def rt11 : Nat × Nat × Nat := (2, 2, 9)
def r12 : Rec := { k := 8, l := 4, Ln := 5, Ld := 2, op := false, Hn := 8, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 0, I := 16, J := -6 }
def rt12 : Nat × Nat × Nat := (5, 3, 8)
def r13 : Rec := { k := 9, l := 4, Ln := 2, Ld := 1, op := true, Hn := 21, Hd := 10, w := 5, x := 2, y := 1, u := 1, v := 0, I := 21, J := -10 }
def rt13 : Nat × Nat × Nat := (5, 1, 6)
def r14 : Rec := { k := 9, l := 4, Ln := 21, Ld := 10, op := false, Hn := 13, Hd := 6, w := 5, x := 1, y := 2, u := 1, v := 0, I := -4, J := 2 }
def rt14 : Nat × Nat × Nat := (1, 3, 2)
def r15 : Rec := { k := 9, l := 4, Ln := 13, Ld := 6, op := false, Hn := 9, Hd := 4, w := 5, x := 1, y := 2, u := 0, v := 0, I := 9, J := -4 }
def rt15 : Nat × Nat × Nat := (3, 6, 2)
def r16 : Rec := { k := 9, l := 4, Ln := 9, Ld := 4, op := false, Hn := 7, Hd := 3, w := 6, x := 2, y := 2, u := 0, v := 0, I := 14, J := -6 }
def rt16 : Nat × Nat × Nat := (4, 0, 4)
def r17 : Rec := { k := 9, l := 4, Ln := 7, Ld := 3, op := false, Hn := 11, Hd := 4, w := 7, x := 2, y := 1, u := 0, v := 1, I := -2, J := 1 }
def rt17 : Nat × Nat × Nat := (2, 0, 10)
def r18 : Rec := { k := 9, l := 4, Ln := 11, Ld := 4, op := false, Hn := 3, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt18 : Nat × Nat × Nat := (3, 0, 4)
def r19 : Rec := { k := 10, l := 4, Ln := 9, Ld := 4, op := false, Hn := 5, Hd := 2, w := 5, x := 1, y := 2, u := 1, v := 0, I := 5, J := -2 }
def rt19 : Nat × Nat × Nat := (2, 3, 3)
def r20 : Rec := { k := 10, l := 4, Ln := 5, Ld := 2, op := false, Hn := 3, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt20 : Nat × Nat × Nat := (3, 1, 10)
def r21 : Rec := { k := 10, l := 4, Ln := 3, Ld := 1, op := false, Hn := 10, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 0, I := 20, J := -6 }
def rt21 : Nat × Nat × Nat := (5, 5, 8)
def r22 : Rec := { k := 11, l := 4, Ln := 5, Ld := 2, op := false, Hn := 11, Hd := 4, w := 5, x := 1, y := 2, u := 0, v := 0, I := 11, J := -4 }
def rt22 : Nat × Nat × Nat := (3, 8, 2)
def r23 : Rec := { k := 11, l := 4, Ln := 11, Ld := 4, op := false, Hn := 3, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt23 : Nat × Nat × Nat := (3, 2, 4)
def r24 : Rec := { k := 11, l := 4, Ln := 3, Ld := 1, op := false, Hn := 11, Hd := 3, w := 7, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt24 : Nat × Nat × Nat := (3, 7, 8)
def r25 : Rec := { k := 12, l := 4, Ln := 11, Ld := 4, op := false, Hn := 3, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt25 : Nat × Nat × Nat := (3, 3, 4)
def r26 : Rec := { k := 12, l := 4, Ln := 3, Ld := 1, op := false, Hn := 19, Hd := 5, w := 7, x := 2, y := 1, u := 0, v := 1, I := 4, J := -1 }
def rt26 : Nat × Nat × Nat := (3, 5, 9)
def r27 : Rec := { k := 12, l := 4, Ln := 19, Ld := 5, op := false, Hn := 4, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -2 }
def rt27 : Nat × Nat × Nat := (3, 1, 4)
def r28 : Rec := { k := 13, l := 4, Ln := 3, Ld := 1, op := false, Hn := 10, Hd := 3, w := 5, x := 1, y := 2, u := 0, v := 0, I := 7, J := -2 }
def rt28 : Nat × Nat × Nat := (2, 4, 3)
def r29 : Rec := { k := 13, l := 4, Ln := 10, Ld := 3, op := false, Hn := 7, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -4 }
def rt29 : Nat × Nat × Nat := (4, 8, 3)
def r30 : Rec := { k := 13, l := 4, Ln := 7, Ld := 2, op := false, Hn := 4, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 1, I := 4, J := -1 }
def rt30 : Nat × Nat × Nat := (3, 6, 3)
def r31 : Rec := { k := 13, l := 4, Ln := 4, Ld := 1, op := false, Hn := 13, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 0, I := 26, J := -6 }
def rt31 : Nat × Nat × Nat := (5, 8, 8)
def r32 : Rec := { k := 14, l := 4, Ln := 13, Ld := 4, op := false, Hn := 7, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 7, J := -2 }
def rt32 : Nat × Nat × Nat := (2, 5, 1)
def r33 : Rec := { k := 14, l := 4, Ln := 7, Ld := 2, op := false, Hn := 4, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 1, I := 4, J := -1 }
def rt33 : Nat × Nat × Nat := (3, 7, 3)
def r34 : Rec := { k := 14, l := 4, Ln := 4, Ld := 1, op := false, Hn := 14, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt34 : Nat × Nat × Nat := (3, 1, 10)
def r35 : Rec := { k := 15, l := 4, Ln := 7, Ld := 2, op := false, Hn := 4, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -2 }
def rt35 : Nat × Nat × Nat := (3, 4, 4)
def r36 : Rec := { k := 15, l := 4, Ln := 4, Ld := 1, op := false, Hn := 13, Hd := 3, w := 6, x := 2, y := 2, u := 1, v := 0, I := 9, J := -2 }
def rt36 : Nat × Nat × Nat := (3, 3, 3)
def r37 : Rec := { k := 15, l := 4, Ln := 13, Ld := 3, op := false, Hn := 5, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 2 }
def rt37 : Nat × Nat × Nat := (2, 6, 3)
def r38 : Rec := { k := 16, l := 4, Ln := 15, Ld := 4, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -2 }
def rt38 : Nat × Nat × Nat := (2, 6, 1)
def r39 : Rec := { k := 16, l := 4, Ln := 4, Ld := 1, op := false, Hn := 9, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := 9, J := -2 }
def rt39 : Nat × Nat × Nat := (3, 4, 4)
def r40 : Rec := { k := 16, l := 4, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt40 : Nat × Nat × Nat := (3, 3, 4)
def r41 : Rec := { k := 16, l := 4, Ln := 5, Ld := 1, op := false, Hn := 16, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 11, J := -2 }
def rt41 : Nat × Nat × Nat := (3, 2, 4)
def r42 : Rec := { k := 17, l := 4, Ln := 4, Ld := 1, op := false, Hn := 9, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := 9, J := -2 }
def rt42 : Nat × Nat × Nat := (3, 5, 4)
def r43 : Rec := { k := 17, l := 4, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt43 : Nat × Nat × Nat := (3, 4, 4)
def r44 : Rec := { k := 17, l := 4, Ln := 5, Ld := 1, op := false, Hn := 17, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt44 : Nat × Nat × Nat := (3, 13, 2)
def r45 : Rec := { k := 18, l := 4, Ln := 17, Ld := 4, op := false, Hn := 9, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 9, J := -2 }
def rt45 : Nat × Nat × Nat := (2, 7, 1)
def r46 : Rec := { k := 18, l := 4, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt46 : Nat × Nat × Nat := (3, 5, 4)
def r47 : Rec := { k := 18, l := 4, Ln := 5, Ld := 1, op := false, Hn := 6, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 1, I := 6, J := -1 }
def rt47 : Nat × Nat × Nat := (3, 9, 3)
def r48 : Rec := { k := 19, l := 4, Ln := 9, Ld := 2, op := false, Hn := 19, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 19, J := -4 }
def rt48 : Nat × Nat × Nat := (3, 16, 0)
def r49 : Rec := { k := 19, l := 4, Ln := 19, Ld := 4, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 10, J := -2 }
def rt49 : Nat × Nat × Nat := (2, 7, 1)
def r50 : Rec := { k := 19, l := 4, Ln := 5, Ld := 1, op := false, Hn := 23, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 1, I := 6, J := -1 }
def rt50 : Nat × Nat × Nat := (3, 10, 3)
def r51 : Rec := { k := 19, l := 4, Ln := 23, Ld := 4, op := false, Hn := 19, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 6 }
def rt51 : Nat × Nat × Nat := (1, 14, 2)
def r52 : Rec := { k := 20, l := 4, Ln := 19, Ld := 4, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt52 : Nat × Nat × Nat := (2, 8, 1)
def r53 : Rec := { k := 20, l := 4, Ln := 5, Ld := 1, op := false, Hn := 6, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt53 : Nat × Nat × Nat := (3, 16, 2)
def r54 : Rec := { k := 20, l := 4, Ln := 6, Ld := 1, op := false, Hn := 20, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -2 }
def rt54 : Nat × Nat × Nat := (3, 3, 4)
def r55 : Rec := { k := 21, l := 4, Ln := 5, Ld := 1, op := false, Hn := 6, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -2 }
def rt55 : Nat × Nat × Nat := (3, 6, 4)
def r56 : Rec := { k := 21, l := 4, Ln := 6, Ld := 1, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -2 }
def rt56 : Nat × Nat × Nat := (3, 4, 4)
def r57 : Rec := { k := 22, l := 4, Ln := 21, Ld := 4, op := false, Hn := 11, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -10, J := 2 }
def rt57 : Nat × Nat × Nat := (1, 9, 0)
def r58 : Rec := { k := 22, l := 4, Ln := 11, Ld := 2, op := false, Hn := 23, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 23, J := -4 }
def rt58 : Nat × Nat × Nat := (3, 18, 0)
def r59 : Rec := { k := 22, l := 4, Ln := 23, Ld := 4, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 12, J := -2 }
def rt59 : Nat × Nat × Nat := (2, 8, 1)
def r60 : Rec := { k := 22, l := 4, Ln := 6, Ld := 1, op := false, Hn := 29, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt60 : Nat × Nat × Nat := (3, 18, 2)
def r61 : Rec := { k := 22, l := 4, Ln := 29, Ld := 4, op := false, Hn := 22, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -14, J := 2 }
def rt61 : Nat × Nat × Nat := (2, 12, 0)
def r62 : Rec := { k := 23, l := 4, Ln := 11, Ld := 2, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 12, J := -2 }
def rt62 : Nat × Nat × Nat := (2, 9, 1)
def r63 : Rec := { k := 23, l := 4, Ln := 6, Ld := 1, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -2 }
def rt63 : Nat × Nat × Nat := (3, 6, 4)
def r64 : Rec := { k := 23, l := 4, Ln := 7, Ld := 1, op := false, Hn := 23, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -2 }
def rt64 : Nat × Nat × Nat := (3, 4, 4)
def r65 : Rec := { k := 24, l := 4, Ln := 23, Ld := 4, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 12, J := -2 }
def rt65 : Nat × Nat × Nat := (2, 10, 1)
def r66 : Rec := { k := 24, l := 4, Ln := 6, Ld := 1, op := false, Hn := 22, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt66 : Nat × Nat × Nat := (3, 20, 2)
def r67 : Rec := { k := 24, l := 4, Ln := 22, Ld := 3, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 2 }
def rt67 : Nat × Nat × Nat := (2, 12, 3)
def r68 : Rec := { k := 25, l := 4, Ln := 6, Ld := 1, op := false, Hn := 13, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 13, J := -2 }
def rt68 : Nat × Nat × Nat := (2, 10, 1)
def r69 : Rec := { k := 25, l := 4, Ln := 13, Ld := 2, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt69 : Nat × Nat × Nat := (3, 21, 2)
def r70 : Rec := { k := 25, l := 4, Ln := 8, Ld := 1, op := false, Hn := 25, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 50, J := -6 }
def rt70 : Nat × Nat × Nat := (5, 20, 2)
def r71 : Rec := { k := 26, l := 4, Ln := 25, Ld := 4, op := false, Hn := 13, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -12, J := 2 }
def rt71 : Nat × Nat × Nat := (1, 11, 0)
def r72 : Rec := { k := 26, l := 4, Ln := 13, Ld := 2, op := false, Hn := 27, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 27, J := -4 }
def rt72 : Nat × Nat × Nat := (3, 22, 0)
def r73 : Rec := { k := 26, l := 4, Ln := 27, Ld := 4, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 14, J := -2 }
def rt73 : Nat × Nat × Nat := (2, 10, 1)
def r74 : Rec := { k := 26, l := 4, Ln := 7, Ld := 1, op := false, Hn := 26, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt74 : Nat × Nat × Nat := (3, 22, 2)
def r75 : Rec := { k := 27, l := 4, Ln := 13, Ld := 2, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 14, J := -2 }
def rt75 : Nat × Nat × Nat := (2, 11, 1)
def r76 : Rec := { k := 27, l := 4, Ln := 7, Ld := 1, op := false, Hn := 35, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt76 : Nat × Nat × Nat := (3, 23, 2)
def r77 : Rec := { k := 27, l := 4, Ln := 35, Ld := 4, op := false, Hn := 9, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 18, J := -2 }
def rt77 : Nat × Nat × Nat := (3, 6, 1)
def r78 : Rec := { k := 28, l := 4, Ln := 27, Ld := 4, op := false, Hn := 29, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -13, J := 2 }
def rt78 : Nat × Nat × Nat := (1, 12, 0)
def r79 : Rec := { k := 28, l := 4, Ln := 29, Ld := 4, op := false, Hn := 15, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -14, J := 2 }
def rt79 : Nat × Nat × Nat := (1, 13, 0)
def r80 : Rec := { k := 28, l := 4, Ln := 15, Ld := 2, op := false, Hn := 28, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt80 : Nat × Nat × Nat := (3, 24, 2)
def r81 : Rec := { k := 29, l := 4, Ln := 7, Ld := 1, op := false, Hn := 15, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 15, J := -2 }
def rt81 : Nat × Nat × Nat := (2, 12, 1)
def r82 : Rec := { k := 29, l := 4, Ln := 15, Ld := 2, op := false, Hn := 31, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 31, J := -4 }
def rt82 : Nat × Nat × Nat := (3, 24, 0)
def r83 : Rec := { k := 29, l := 4, Ln := 31, Ld := 4, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -15, J := 2 }
def rt83 : Nat × Nat × Nat := (1, 14, 0)
def r84 : Rec := { k := 29, l := 4, Ln := 8, Ld := 1, op := false, Hn := 29, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt84 : Nat × Nat × Nat := (3, 24, 2)
def r85 : Rec := { k := 30, l := 4, Ln := 29, Ld := 4, op := false, Hn := 23, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -14, J := 2 }
def rt85 : Nat × Nat × Nat := (1, 13, 0)
def r86 : Rec := { k := 30, l := 4, Ln := 23, Ld := 3, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 16, J := -2 }
def rt86 : Nat × Nat × Nat := (2, 12, 1)
def r87 : Rec := { k := 30, l := 4, Ln := 8, Ld := 1, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt87 : Nat × Nat × Nat := (3, 26, 2)
def r88 : Rec := { k := 31, l := 4, Ln := 15, Ld := 2, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 16, J := -2 }
def rt88 : Nat × Nat × Nat := (2, 13, 1)
def r89 : Rec := { k := 31, l := 4, Ln := 8, Ld := 1, op := false, Hn := 41, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt89 : Nat × Nat × Nat := (3, 27, 2)
def r90 : Rec := { k := 31, l := 4, Ln := 41, Ld := 4, op := false, Hn := 31, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -20, J := 2 }
def rt90 : Nat × Nat × Nat := (2, 18, 0)
def r91 : Rec := { k := 32, l := 4, Ln := 31, Ld := 4, op := false, Hn := 25, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -15, J := 2 }
def rt91 : Nat × Nat × Nat := (1, 14, 0)
def r92 : Rec := { k := 32, l := 4, Ln := 25, Ld := 3, op := false, Hn := 43, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -33, J := 4 }
def rt92 : Nat × Nat × Nat := (0, 1, 1)
def r93 : Rec := { k := 32, l := 4, Ln := 43, Ld := 5, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -17, J := 2 }
def rt93 : Nat × Nat × Nat := (1, 16, 0)
def r94 : Rec := { k := 32, l := 4, Ln := 9, Ld := 1, op := false, Hn := 32, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt94 : Nat × Nat × Nat := (3, 27, 2)
def r95 : Rec := { k := 33, l := 4, Ln := 8, Ld := 1, op := false, Hn := 17, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 17, J := -2 }
def rt95 : Nat × Nat × Nat := (2, 14, 1)
def r96 : Rec := { k := 33, l := 4, Ln := 17, Ld := 2, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 18, J := -2 }
def rt96 : Nat × Nat × Nat := (2, 13, 1)
def r97 : Rec := { k := 33, l := 4, Ln := 9, Ld := 1, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt97 : Nat × Nat × Nat := (3, 28, 2)
def r98 : Rec := { k := 34, l := 4, Ln := 33, Ld := 4, op := false, Hn := 35, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -16, J := 2 }
def rt98 : Nat × Nat × Nat := (1, 15, 0)
def r99 : Rec := { k := 34, l := 4, Ln := 35, Ld := 4, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 18, J := -2 }
def rt99 : Nat × Nat × Nat := (2, 14, 1)
def r100 : Rec := { k := 34, l := 4, Ln := 9, Ld := 1, op := false, Hn := 34, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 1, J := 0 }
def rt100 : Nat × Nat × Nat := (3, 30, 2)
def r101 : Rec := { k := 35, l := 4, Ln := 17, Ld := 2, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 18, J := -2 }
def rt101 : Nat × Nat × Nat := (2, 15, 1)
def r102 : Rec := { k := 35, l := 4, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 19, J := -2 }
def rt102 : Nat × Nat × Nat := (2, 14, 1)
def r103 : Rec := { k := 35, l := 4, Ln := 19, Ld := 2, op := false, Hn := 39, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 39, J := -4 }
def rt103 : Nat × Nat × Nat := (3, 28, 0)
def r104 : Rec := { k := 35, l := 4, Ln := 39, Ld := 4, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -19, J := 2 }
def rt104 : Nat × Nat × Nat := (1, 18, 0)
def r105 : Rec := { k := 35, l := 4, Ln := 10, Ld := 1, op := false, Hn := 35, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt105 : Nat × Nat × Nat := (3, 30, 2)
def r106 : Rec := { k := 36, l := 4, Ln := 35, Ld := 4, op := false, Hn := 19, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -17, J := 2 }
def rt106 : Nat × Nat × Nat := (1, 16, 0)
def r107 : Rec := { k := 36, l := 4, Ln := 19, Ld := 2, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 20, J := -2 }
def rt107 : Nat × Nat × Nat := (2, 14, 1)
def r108 : Rec := { k := 36, l := 4, Ln := 10, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt108 : Nat × Nat × Nat := (3, 31, 2)
def r109 : Rec := { k := 37, l := 4, Ln := 9, Ld := 1, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 20, J := -2 }
def rt109 : Nat × Nat × Nat := (2, 15, 1)
def r110 : Rec := { k := 37, l := 4, Ln := 10, Ld := 1, op := false, Hn := 37, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt110 : Nat × Nat × Nat := (3, 32, 2)
def r111 : Rec := { k := 38, l := 4, Ln := 37, Ld := 4, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -18, J := 2 }
def rt111 : Nat × Nat × Nat := (1, 17, 0)
def r112 : Rec := { k := 38, l := 4, Ln := 10, Ld := 1, op := false, Hn := 21, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 21, J := -2 }
def rt112 : Nat × Nat × Nat := (2, 15, 1)
def r113 : Rec := { k := 38, l := 4, Ln := 21, Ld := 2, op := false, Hn := 43, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 43, J := -4 }
def rt113 : Nat × Nat × Nat := (3, 30, 0)
def r114 : Rec := { k := 38, l := 4, Ln := 43, Ld := 4, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 22, J := -2 }
def rt114 : Nat × Nat × Nat := (2, 14, 1)
def r115 : Rec := { k := 38, l := 4, Ln := 11, Ld := 1, op := false, Hn := 38, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt115 : Nat × Nat × Nat := (3, 33, 2)
def r116 : Rec := { k := 39, l := 4, Ln := 19, Ld := 2, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 20, J := -2 }
def rt116 : Nat × Nat × Nat := (2, 17, 1)
def r117 : Rec := { k := 39, l := 4, Ln := 10, Ld := 1, op := false, Hn := 21, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 21, J := -2 }
def rt117 : Nat × Nat × Nat := (2, 16, 1)
def r118 : Rec := { k := 39, l := 4, Ln := 21, Ld := 2, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 22, J := -2 }
def rt118 : Nat × Nat × Nat := (2, 15, 1)
def r119 : Rec := { k := 39, l := 4, Ln := 11, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt119 : Nat × Nat × Nat := (3, 34, 2)
def r120 : Rec := { k := 40, l := 4, Ln := 39, Ld := 4, op := false, Hn := 21, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -19, J := 2 }
def rt120 : Nat × Nat × Nat := (1, 18, 0)
def r121 : Rec := { k := 40, l := 4, Ln := 21, Ld := 2, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 22, J := -2 }
def rt121 : Nat × Nat × Nat := (2, 16, 1)
def r122 : Rec := { k := 40, l := 4, Ln := 11, Ld := 1, op := false, Hn := 40, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := 0 }
def rt122 : Nat × Nat × Nat := (3, 35, 2)
def r123 : Rec := { k := 41, l := 4, Ln := 10, Ld := 1, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 22, J := -2 }
def rt123 : Nat × Nat × Nat := (2, 17, 1)
def r124 : Rec := { k := 41, l := 4, Ln := 11, Ld := 1, op := false, Hn := 23, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 23, J := -2 }
def rt124 : Nat × Nat × Nat := (2, 16, 1)
def r125 : Rec := { k := 41, l := 4, Ln := 23, Ld := 2, op := false, Hn := 47, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 47, J := -4 }
def rt125 : Nat × Nat × Nat := (3, 32, 0)
def r126 : Rec := { k := 41, l := 4, Ln := 47, Ld := 4, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -23, J := 2 }
def rt126 : Nat × Nat × Nat := (1, 22, 0)
def r127 : Rec := { k := 41, l := 4, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 25, J := -2 }
def rt127 : Nat × Nat × Nat := (3, 13, 1)
def r128 : Rec := { k := 41, l := 4, Ln := 25, Ld := 2, op := false, Hn := 13, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 26, J := -2 }
def rt128 : Nat × Nat × Nat := (3, 12, 1)
def r129 : Rec := { k := 41, l := 4, Ln := 13, Ld := 1, op := false, Hn := 41, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 28, J := -2 }
def rt129 : Nat × Nat × Nat := (3, 10, 1)
def r130 : Rec := { k := 42, l := 4, Ln := 41, Ld := 4, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -20, J := 2 }
def rt130 : Nat × Nat × Nat := (1, 19, 0)
def r131 : Rec := { k := 42, l := 4, Ln := 11, Ld := 1, op := false, Hn := 23, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 23, J := -2 }
def rt131 : Nat × Nat × Nat := (2, 17, 1)
def r132 : Rec := { k := 42, l := 4, Ln := 23, Ld := 2, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 24, J := -2 }
def rt132 : Nat × Nat × Nat := (2, 16, 1)
def r133 : Rec := { k := 42, l := 4, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 25, J := -2 }
def rt133 : Nat × Nat × Nat := (3, 14, 1)
def r134 : Rec := { k := 42, l := 4, Ln := 25, Ld := 2, op := false, Hn := 13, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 26, J := -2 }
def rt134 : Nat × Nat × Nat := (3, 13, 1)
def r135 : Rec := { k := 42, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 27, J := -2 }
def rt135 : Nat × Nat × Nat := (3, 12, 1)
def r136 : Rec := { k := 42, l := 4, Ln := 27, Ld := 2, op := false, Hn := 14, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 28, J := -2 }
def rt136 : Nat × Nat × Nat := (3, 11, 1)
def r137 : Rec := { k := 43, l := 4, Ln := 21, Ld := 2, op := false, Hn := 45, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -20, J := 2 }
def rt137 : Nat × Nat × Nat := (1, 19, 0)
def r138 : Rec := { k := 43, l := 4, Ln := 45, Ld := 4, op := false, Hn := 47, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -22, J := 2 }
def rt138 : Nat × Nat × Nat := (1, 21, 0)
def r139 : Rec := { k := 43, l := 4, Ln := 47, Ld := 4, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -23, J := 2 }
def rt139 : Nat × Nat × Nat := (1, 22, 0)
def r140 : Rec := { k := 43, l := 4, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 25, J := -2 }
def rt140 : Nat × Nat × Nat := (3, 15, 1)
def r141 : Rec := { k := 43, l := 4, Ln := 25, Ld := 2, op := false, Hn := 13, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 26, J := -2 }
def rt141 : Nat × Nat × Nat := (3, 14, 1)
def r142 : Rec := { k := 43, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 27, J := -2 }
def rt142 : Nat × Nat × Nat := (3, 13, 1)
def r143 : Rec := { k := 43, l := 4, Ln := 27, Ld := 2, op := false, Hn := 43, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -26, J := 2 }
def rt143 : Nat × Nat × Nat := (2, 24, 0)
def r144 : Rec := { k := 44, l := 4, Ln := 43, Ld := 4, op := false, Hn := 35, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -21, J := 2 }
def rt144 : Nat × Nat × Nat := (1, 20, 0)
def r145 : Rec := { k := 44, l := 4, Ln := 35, Ld := 3, op := false, Hn := 49, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -23, J := 2 }
def rt145 : Nat × Nat × Nat := (1, 22, 0)
def r146 : Rec := { k := 44, l := 4, Ln := 49, Ld := 4, op := false, Hn := 25, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -24, J := 2 }
def rt146 : Nat × Nat × Nat := (1, 23, 0)
def r147 : Rec := { k := 44, l := 4, Ln := 25, Ld := 2, op := false, Hn := 51, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 51, J := -4 }
def rt147 : Nat × Nat × Nat := (3, 34, 0)
def r148 : Rec := { k := 44, l := 4, Ln := 51, Ld := 4, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 26, J := -2 }
def rt148 : Nat × Nat × Nat := (2, 16, 1)
def r149 : Rec := { k := 44, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 27, J := -2 }
def rt149 : Nat × Nat × Nat := (3, 14, 1)
def r150 : Rec := { k := 44, l := 4, Ln := 27, Ld := 2, op := false, Hn := 43, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -26, J := 2 }
def rt150 : Nat × Nat × Nat := (2, 24, 0)
def r151 : Rec := { k := 44, l := 4, Ln := 43, Ld := 3, op := false, Hn := 44, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt151 : Nat × Nat × Nat := (2, 26, 0)
def r152 : Rec := { k := 45, l := 4, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 24, J := -2 }
def rt152 : Nat × Nat × Nat := (2, 19, 1)
def r153 : Rec := { k := 45, l := 4, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 25, J := -2 }
def rt153 : Nat × Nat × Nat := (2, 18, 1)
def r154 : Rec := { k := 45, l := 4, Ln := 25, Ld := 2, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 26, J := -2 }
def rt154 : Nat × Nat × Nat := (2, 17, 1)
def r155 : Rec := { k := 45, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 27, J := -2 }
def rt155 : Nat × Nat × Nat := (3, 15, 1)
def r156 : Rec := { k := 45, l := 4, Ln := 27, Ld := 2, op := false, Hn := 14, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 28, J := -2 }
def rt156 : Nat × Nat × Nat := (3, 14, 1)
def r157 : Rec := { k := 45, l := 4, Ln := 14, Ld := 1, op := false, Hn := 15, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt157 : Nat × Nat × Nat := (3, 12, 1)
def r158 : Rec := { k := 46, l := 4, Ln := 45, Ld := 4, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -22, J := 2 }
def rt158 : Nat × Nat × Nat := (1, 21, 0)
def r159 : Rec := { k := 46, l := 4, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 25, J := -2 }
def rt159 : Nat × Nat × Nat := (2, 19, 1)
def r160 : Rec := { k := 46, l := 4, Ln := 25, Ld := 2, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 26, J := -2 }
def rt160 : Nat × Nat × Nat := (2, 18, 1)
def r161 : Rec := { k := 46, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := 27, J := -2 }
def rt161 : Nat × Nat × Nat := (3, 16, 1)
def r162 : Rec := { k := 46, l := 4, Ln := 27, Ld := 2, op := false, Hn := 14, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 28, J := -2 }
def rt162 : Nat × Nat × Nat := (3, 15, 1)
def r163 : Rec := { k := 46, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 4, x := 2, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt163 : Nat × Nat × Nat := (3, 13, 1)
def r164 : Rec := { k := 46, l := 4, Ln := 29, Ld := 2, op := false, Hn := 46, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt164 : Nat × Nat × Nat := (2, 26, 0)
def r165 : Rec := { k := 47, l := 4, Ln := 23, Ld := 2, op := false, Hn := 37, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -22, J := 2 }
def rt165 : Nat × Nat × Nat := (1, 21, 0)
def r166 : Rec := { k := 47, l := 4, Ln := 37, Ld := 3, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -24, J := 2 }
def rt166 : Nat × Nat × Nat := (1, 23, 0)
def r167 : Rec := { k := 47, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 27, J := -2 }
def rt167 : Nat × Nat × Nat := (2, 18, 1)
def r168 : Rec := { k := 47, l := 4, Ln := 27, Ld := 2, op := false, Hn := 55, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 55, J := -4 }
def rt168 : Nat × Nat × Nat := (3, 36, 0)
def r169 : Rec := { k := 47, l := 4, Ln := 55, Ld := 4, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -27, J := 2 }
def rt169 : Nat × Nat × Nat := (1, 26, 0)
def r170 : Rec := { k := 47, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 4, x := 2, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt170 : Nat × Nat × Nat := (3, 14, 1)
def r171 : Rec := { k := 47, l := 4, Ln := 29, Ld := 2, op := false, Hn := 31, Hd := 2, w := 4, x := 2, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt171 : Nat × Nat × Nat := (2, 26, 0)
def r172 : Rec := { k := 47, l := 4, Ln := 31, Ld := 2, op := false, Hn := 47, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt172 : Nat × Nat × Nat := (3, 12, 1)
def r173 : Rec := { k := 48, l := 4, Ln := 47, Ld := 4, op := false, Hn := 51, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -23, J := 2 }
def rt173 : Nat × Nat × Nat := (1, 22, 0)
def r174 : Rec := { k := 48, l := 4, Ln := 51, Ld := 4, op := false, Hn := 40, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -25, J := 2 }
def rt174 : Nat × Nat × Nat := (1, 24, 0)
def r175 : Rec := { k := 48, l := 4, Ln := 40, Ld := 3, op := false, Hn := 41, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -26, J := 2 }
def rt175 : Nat × Nat × Nat := (1, 25, 0)
def r176 : Rec := { k := 48, l := 4, Ln := 41, Ld := 3, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 28, J := -2 }
def rt176 : Nat × Nat × Nat := (2, 18, 1)
def r177 : Rec := { k := 48, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 4, x := 2, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt177 : Nat × Nat × Nat := (3, 15, 1)
def r178 : Rec := { k := 48, l := 4, Ln := 29, Ld := 2, op := false, Hn := 46, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt178 : Nat × Nat × Nat := (2, 26, 0)
def r179 : Rec := { k := 48, l := 4, Ln := 46, Ld := 3, op := false, Hn := 16, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -30, J := 2 }
def rt179 : Nat × Nat × Nat := (2, 28, 0)
def r180 : Rec := { k := 49, l := 4, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -23, J := 2 }
def rt180 : Nat × Nat × Nat := (1, 22, 0)
def r181 : Rec := { k := 49, l := 4, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 27, J := -2 }
def rt181 : Nat × Nat × Nat := (2, 20, 1)
def r182 : Rec := { k := 49, l := 4, Ln := 27, Ld := 2, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 28, J := -2 }
def rt182 : Nat × Nat × Nat := (2, 19, 1)
def r183 : Rec := { k := 49, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 4, x := 2, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt183 : Nat × Nat × Nat := (3, 16, 1)
def r184 : Rec := { k := 49, l := 4, Ln := 29, Ld := 2, op := false, Hn := 61, Hd := 4, w := 4, x := 2, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt184 : Nat × Nat × Nat := (2, 26, 0)
def r185 : Rec := { k := 49, l := 4, Ln := 61, Ld := 4, op := false, Hn := 49, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -30, J := 2 }
def rt185 : Nat × Nat × Nat := (2, 28, 0)
def r186 : Rec := { k := 50, l := 4, Ln := 49, Ld := 4, op := false, Hn := 53, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -24, J := 2 }
def rt186 : Nat × Nat × Nat := (1, 23, 0)
def r187 : Rec := { k := 50, l := 4, Ln := 53, Ld := 4, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -26, J := 2 }
def rt187 : Nat × Nat × Nat := (1, 25, 0)
def r188 : Rec := { k := 50, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 29, J := -2 }
def rt188 : Nat × Nat × Nat := (2, 19, 1)
def r189 : Rec := { k := 50, l := 4, Ln := 29, Ld := 2, op := false, Hn := 59, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 59, J := -4 }
def rt189 : Nat × Nat × Nat := (3, 38, 0)
def r190 : Rec := { k := 50, l := 4, Ln := 59, Ld := 4, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt190 : Nat × Nat × Nat := (2, 18, 1)
def r191 : Rec := { k := 50, l := 4, Ln := 15, Ld := 1, op := false, Hn := 16, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt191 : Nat × Nat × Nat := (3, 15, 1)
def r192 : Rec := { k := 50, l := 4, Ln := 16, Ld := 1, op := false, Hn := 50, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt192 : Nat × Nat × Nat := (3, 13, 1)
def r193 : Rec := { k := 51, l := 4, Ln := 25, Ld := 2, op := false, Hn := 27, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -24, J := 2 }
def rt193 : Nat × Nat × Nat := (1, 23, 0)
def r194 : Rec := { k := 51, l := 4, Ln := 27, Ld := 2, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 4 }
def rt194 : Nat × Nat × Nat := (0, 2, 1)
def r195 : Rec := { k := 51, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 29, J := -2 }
def rt195 : Nat × Nat × Nat := (2, 20, 1)
def r196 : Rec := { k := 51, l := 4, Ln := 29, Ld := 2, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 30, J := -2 }
def rt196 : Nat × Nat × Nat := (2, 19, 1)
def r197 : Rec := { k := 51, l := 4, Ln := 15, Ld := 1, op := false, Hn := 16, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt197 : Nat × Nat × Nat := (3, 16, 1)
def r198 : Rec := { k := 51, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt198 : Nat × Nat × Nat := (3, 14, 1)
def r199 : Rec := { k := 52, l := 4, Ln := 51, Ld := 4, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -25, J := 2 }
def rt199 : Nat × Nat × Nat := (1, 24, 0)
def r200 : Rec := { k := 52, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 29, J := -2 }
def rt200 : Nat × Nat × Nat := (2, 21, 1)
def r201 : Rec := { k := 52, l := 4, Ln := 29, Ld := 2, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 30, J := -2 }
def rt201 : Nat × Nat × Nat := (2, 20, 1)
def r202 : Rec := { k := 52, l := 4, Ln := 15, Ld := 1, op := false, Hn := 16, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt202 : Nat × Nat × Nat := (3, 17, 1)
def r203 : Rec := { k := 52, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt203 : Nat × Nat × Nat := (3, 15, 1)
def r204 : Rec := { k := 52, l := 4, Ln := 17, Ld := 1, op := false, Hn := 52, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 70, J := -4 }
def rt204 : Nat × Nat × Nat := (4, 30, 0)
def r205 : Rec := { k := 53, l := 4, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -25, J := 2 }
def rt205 : Nat × Nat × Nat := (1, 24, 0)
def r206 : Rec := { k := 53, l := 4, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 29, J := -2 }
def rt206 : Nat × Nat × Nat := (2, 22, 1)
def r207 : Rec := { k := 53, l := 4, Ln := 29, Ld := 2, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 30, J := -2 }
def rt207 : Nat × Nat × Nat := (2, 21, 1)
def r208 : Rec := { k := 53, l := 4, Ln := 15, Ld := 1, op := false, Hn := 31, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 31, J := -2 }
def rt208 : Nat × Nat × Nat := (2, 20, 1)
def r209 : Rec := { k := 53, l := 4, Ln := 31, Ld := 2, op := false, Hn := 63, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 63, J := -4 }
def rt209 : Nat × Nat × Nat := (3, 40, 0)
def r210 : Rec := { k := 53, l := 4, Ln := 63, Ld := 4, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -31, J := 2 }
def rt210 : Nat × Nat × Nat := (1, 30, 0)
def r211 : Rec := { k := 53, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt211 : Nat × Nat × Nat := (3, 16, 1)
def r212 : Rec := { k := 53, l := 4, Ln := 17, Ld := 1, op := false, Hn := 53, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt212 : Nat × Nat × Nat := (3, 14, 1)
def r213 : Rec := { k := 54, l := 4, Ln := 53, Ld := 4, op := false, Hn := 43, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -26, J := 2 }
def rt213 : Nat × Nat × Nat := (1, 25, 0)
def r214 : Rec := { k := 54, l := 4, Ln := 43, Ld := 3, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt214 : Nat × Nat × Nat := (1, 27, 0)
def r215 : Rec := { k := 54, l := 4, Ln := 15, Ld := 1, op := false, Hn := 31, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 31, J := -2 }
def rt215 : Nat × Nat × Nat := (2, 21, 1)
def r216 : Rec := { k := 54, l := 4, Ln := 31, Ld := 2, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt216 : Nat × Nat × Nat := (2, 20, 1)
def r217 : Rec := { k := 54, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt217 : Nat × Nat × Nat := (3, 17, 1)
def r218 : Rec := { k := 54, l := 4, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt218 : Nat × Nat × Nat := (3, 15, 1)
def r219 : Rec := { k := 55, l := 4, Ln := 27, Ld := 2, op := false, Hn := 29, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -26, J := 2 }
def rt219 : Nat × Nat × Nat := (1, 25, 0)
def r220 : Rec := { k := 55, l := 4, Ln := 29, Ld := 2, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -57, J := 4 }
def rt220 : Nat × Nat × Nat := (0, 2, 1)
def r221 : Rec := { k := 55, l := 4, Ln := 15, Ld := 1, op := false, Hn := 31, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 31, J := -2 }
def rt221 : Nat × Nat × Nat := (2, 22, 1)
def r222 : Rec := { k := 55, l := 4, Ln := 31, Ld := 2, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 32, J := -2 }
def rt222 : Nat × Nat × Nat := (2, 21, 1)
def r223 : Rec := { k := 55, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt223 : Nat × Nat × Nat := (3, 18, 1)
def r224 : Rec := { k := 55, l := 4, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt224 : Nat × Nat × Nat := (3, 16, 1)
def r225 : Rec := { k := 55, l := 4, Ln := 18, Ld := 1, op := false, Hn := 55, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 74, J := -4 }
def rt225 : Nat × Nat × Nat := (4, 32, 0)
def r226 : Rec := { k := 56, l := 4, Ln := 55, Ld := 4, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -27, J := 2 }
def rt226 : Nat × Nat × Nat := (1, 26, 0)
def r227 : Rec := { k := 56, l := 4, Ln := 15, Ld := 1, op := false, Hn := 31, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt227 : Nat × Nat × Nat := (2, 22, 1)
def r228 : Rec := { k := 56, l := 4, Ln := 31, Ld := 2, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt228 : Nat × Nat × Nat := (2, 22, 1)
def r229 : Rec := { k := 56, l := 4, Ln := 16, Ld := 1, op := false, Hn := 33, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 33, J := -2 }
def rt229 : Nat × Nat × Nat := (2, 21, 1)
def r230 : Rec := { k := 56, l := 4, Ln := 33, Ld := 2, op := false, Hn := 67, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 67, J := -4 }
def rt230 : Nat × Nat × Nat := (3, 42, 0)
def r231 : Rec := { k := 56, l := 4, Ln := 67, Ld := 4, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt231 : Nat × Nat × Nat := (2, 20, 1)
def r232 : Rec := { k := 56, l := 4, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt232 : Nat × Nat × Nat := (3, 17, 1)
def r233 : Rec := { k := 56, l := 4, Ln := 18, Ld := 1, op := false, Hn := 56, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt233 : Nat × Nat × Nat := (3, 15, 1)
def r234 : Rec := { k := 57, l := 4, Ln := 14, Ld := 1, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -27, J := 2 }
def rt234 : Nat × Nat × Nat := (1, 26, 0)
def r235 : Rec := { k := 57, l := 4, Ln := 15, Ld := 1, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 32, J := -2 }
def rt235 : Nat × Nat × Nat := (2, 23, 1)
def r236 : Rec := { k := 57, l := 4, Ln := 16, Ld := 1, op := false, Hn := 33, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 33, J := -2 }
def rt236 : Nat × Nat × Nat := (2, 22, 1)
def r237 : Rec := { k := 57, l := 4, Ln := 33, Ld := 2, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 34, J := -2 }
def rt237 : Nat × Nat × Nat := (2, 21, 1)
def r238 : Rec := { k := 57, l := 4, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt238 : Nat × Nat × Nat := (3, 18, 1)
def r239 : Rec := { k := 57, l := 4, Ln := 18, Ld := 1, op := false, Hn := 19, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt239 : Nat × Nat × Nat := (3, 16, 1)
def r240 : Rec := { k := 58, l := 4, Ln := 57, Ld := 4, op := false, Hn := 31, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -28, J := 2 }
def rt240 : Nat × Nat × Nat := (1, 27, 0)
def r241 : Rec := { k := 58, l := 4, Ln := 31, Ld := 2, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 32, J := -2 }
def rt241 : Nat × Nat × Nat := (2, 24, 1)
def r242 : Rec := { k := 58, l := 4, Ln := 16, Ld := 1, op := false, Hn := 33, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 33, J := -2 }
def rt242 : Nat × Nat × Nat := (2, 23, 1)
def r243 : Rec := { k := 58, l := 4, Ln := 33, Ld := 2, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt243 : Nat × Nat × Nat := (2, 22, 1)
def r244 : Rec := { k := 58, l := 4, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt244 : Nat × Nat × Nat := (3, 19, 1)
def r245 : Rec := { k := 58, l := 4, Ln := 18, Ld := 1, op := false, Hn := 58, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -35, J := 2 }
def rt245 : Nat × Nat × Nat := (2, 33, 0)
def r246 : Rec := { k := 59, l := 4, Ln := 29, Ld := 2, op := false, Hn := 47, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -28, J := 2 }
def rt246 : Nat × Nat × Nat := (1, 27, 0)
def r247 : Rec := { k := 59, l := 4, Ln := 47, Ld := 3, op := false, Hn := 33, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -31, J := 2 }
def rt247 : Nat × Nat × Nat := (1, 30, 0)
def r248 : Rec := { k := 59, l := 4, Ln := 33, Ld := 2, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 34, J := -2 }
def rt248 : Nat × Nat × Nat := (2, 23, 1)
def r249 : Rec := { k := 59, l := 4, Ln := 17, Ld := 1, op := false, Hn := 35, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 35, J := -2 }
def rt249 : Nat × Nat × Nat := (2, 22, 1)
def r250 : Rec := { k := 59, l := 4, Ln := 35, Ld := 2, op := false, Hn := 71, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 71, J := -4 }
def rt250 : Nat × Nat × Nat := (3, 44, 0)
def r251 : Rec := { k := 59, l := 4, Ln := 71, Ld := 4, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -35, J := 2 }
def rt251 : Nat × Nat × Nat := (1, 34, 0)
def r252 : Rec := { k := 59, l := 4, Ln := 18, Ld := 1, op := false, Hn := 19, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt252 : Nat × Nat × Nat := (3, 18, 1)
def r253 : Rec := { k := 59, l := 4, Ln := 19, Ld := 1, op := false, Hn := 59, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 40, J := -2 }
def rt253 : Nat × Nat × Nat := (3, 16, 1)
def r254 : Rec := { k := 60, l := 4, Ln := 59, Ld := 4, op := false, Hn := 16, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -29, J := 2 }
def rt254 : Nat × Nat × Nat := (1, 28, 0)
def r255 : Rec := { k := 60, l := 4, Ln := 16, Ld := 1, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 34, J := -2 }
def rt255 : Nat × Nat × Nat := (2, 24, 1)
def r256 : Rec := { k := 60, l := 4, Ln := 17, Ld := 1, op := false, Hn := 35, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 35, J := -2 }
def rt256 : Nat × Nat × Nat := (2, 23, 1)
def r257 : Rec := { k := 60, l := 4, Ln := 35, Ld := 2, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 36, J := -2 }
def rt257 : Nat × Nat × Nat := (2, 22, 1)
def r258 : Rec := { k := 60, l := 4, Ln := 18, Ld := 1, op := false, Hn := 19, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt258 : Nat × Nat × Nat := (3, 19, 1)
def r259 : Rec := { k := 60, l := 4, Ln := 19, Ld := 1, op := false, Hn := 20, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 40, J := -2 }
def rt259 : Nat × Nat × Nat := (3, 17, 1)
def r260 : Rec := { k := 61, l := 4, Ln := 15, Ld := 1, op := false, Hn := 65, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -29, J := 2 }
def rt260 : Nat × Nat × Nat := (1, 28, 0)
def r261 : Rec := { k := 61, l := 4, Ln := 65, Ld := 4, op := false, Hn := 17, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -32, J := 2 }
def rt261 : Nat × Nat × Nat := (1, 31, 0)
def r262 : Rec := { k := 61, l := 4, Ln := 17, Ld := 1, op := false, Hn := 35, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 35, J := -2 }
def rt262 : Nat × Nat × Nat := (2, 24, 1)
def r263 : Rec := { k := 61, l := 4, Ln := 35, Ld := 2, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 36, J := -2 }
def rt263 : Nat × Nat × Nat := (2, 23, 1)
def r264 : Rec := { k := 61, l := 4, Ln := 18, Ld := 1, op := false, Hn := 19, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt264 : Nat × Nat × Nat := (3, 20, 1)
def r265 : Rec := { k := 61, l := 4, Ln := 19, Ld := 1, op := false, Hn := 61, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -37, J := 2 }
def rt265 : Nat × Nat × Nat := (2, 35, 0)
def r266 : Rec := { k := 62, l := 4, Ln := 61, Ld := 4, op := false, Hn := 33, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -30, J := 2 }
def rt266 : Nat × Nat × Nat := (1, 29, 0)
def r267 : Rec := { k := 62, l := 4, Ln := 33, Ld := 2, op := false, Hn := 69, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -32, J := 2 }
def rt267 : Nat × Nat × Nat := (1, 31, 0)
def r268 : Rec := { k := 62, l := 4, Ln := 69, Ld := 4, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -34, J := 2 }
def rt268 : Nat × Nat × Nat := (1, 33, 0)
def r269 : Rec := { k := 62, l := 4, Ln := 18, Ld := 1, op := false, Hn := 37, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 37, J := -2 }
def rt269 : Nat × Nat × Nat := (2, 23, 1)
def r270 : Rec := { k := 62, l := 4, Ln := 37, Ld := 2, op := false, Hn := 75, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 75, J := -4 }
def rt270 : Nat × Nat × Nat := (3, 46, 0)
def r271 : Rec := { k := 62, l := 4, Ln := 75, Ld := 4, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt271 : Nat × Nat × Nat := (2, 22, 1)
def r272 : Rec := { k := 62, l := 4, Ln := 19, Ld := 1, op := false, Hn := 61, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -37, J := 2 }
def rt272 : Nat × Nat × Nat := (2, 35, 0)
def r273 : Rec := { k := 62, l := 4, Ln := 61, Ld := 3, op := false, Hn := 62, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -40, J := 2 }
def rt273 : Nat × Nat × Nat := (2, 38, 0)
def r274 : Rec := { k := 63, l := 4, Ln := 31, Ld := 2, op := false, Hn := 67, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -30, J := 2 }
def rt274 : Nat × Nat × Nat := (1, 29, 0)
def r275 : Rec := { k := 63, l := 4, Ln := 67, Ld := 4, op := false, Hn := 53, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -33, J := 2 }
def rt275 : Nat × Nat × Nat := (1, 32, 0)
def r276 : Rec := { k := 63, l := 4, Ln := 53, Ld := 3, op := false, Hn := 55, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -35, J := 2 }
def rt276 : Nat × Nat × Nat := (1, 34, 0)
def r277 : Rec := { k := 63, l := 4, Ln := 55, Ld := 3, op := false, Hn := 56, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -73, J := 4 }
def rt277 : Nat × Nat × Nat := (0, 10, 1)
def r278 : Rec := { k := 63, l := 4, Ln := 56, Ld := 3, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -37, J := 2 }
def rt278 : Nat × Nat × Nat := (1, 36, 0)
def r279 : Rec := { k := 63, l := 4, Ln := 19, Ld := 1, op := false, Hn := 20, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 40, J := -2 }
def rt279 : Nat × Nat × Nat := (3, 20, 1)
def r280 : Rec := { k := 63, l := 4, Ln := 20, Ld := 1, op := false, Hn := 21, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 42, J := -2 }
def rt280 : Nat × Nat × Nat := (3, 18, 1)
def r281 : Rec := { k := 64, l := 4, Ln := 63, Ld := 4, op := false, Hn := 69, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -31, J := 2 }
def rt281 : Nat × Nat × Nat := (1, 30, 0)
def r282 : Rec := { k := 64, l := 4, Ln := 69, Ld := 4, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -34, J := 2 }
def rt282 : Nat × Nat × Nat := (1, 33, 0)
def r283 : Rec := { k := 64, l := 4, Ln := 18, Ld := 1, op := false, Hn := 37, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 37, J := -2 }
def rt283 : Nat × Nat × Nat := (2, 25, 1)
def r284 : Rec := { k := 64, l := 4, Ln := 37, Ld := 2, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 38, J := -2 }
def rt284 : Nat × Nat × Nat := (2, 24, 1)
def r285 : Rec := { k := 64, l := 4, Ln := 19, Ld := 1, op := false, Hn := 20, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 40, J := -2 }
def rt285 : Nat × Nat × Nat := (3, 21, 1)
def r286 : Rec := { k := 64, l := 4, Ln := 20, Ld := 1, op := false, Hn := 64, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -38, J := 2 }
def rt286 : Nat × Nat × Nat := (2, 36, 0)
def r287 : Rec := { k := 65, l := 4, Ln := 16, Ld := 1, op := false, Hn := 52, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -31, J := 2 }
def rt287 : Nat × Nat × Nat := (1, 30, 0)
def r288 : Rec := { k := 65, l := 4, Ln := 52, Ld := 3, op := false, Hn := 73, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -34, J := 2 }
def rt288 : Nat × Nat × Nat := (1, 33, 0)
def r289 : Rec := { k := 65, l := 4, Ln := 73, Ld := 4, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -36, J := 2 }
def rt289 : Nat × Nat × Nat := (1, 35, 0)
def r290 : Rec := { k := 65, l := 4, Ln := 19, Ld := 1, op := false, Hn := 39, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 39, J := -2 }
def rt290 : Nat × Nat × Nat := (2, 24, 1)
def r291 : Rec := { k := 65, l := 4, Ln := 39, Ld := 2, op := false, Hn := 79, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 79, J := -4 }
def rt291 : Nat × Nat × Nat := (3, 48, 0)
def r292 : Rec := { k := 65, l := 4, Ln := 79, Ld := 4, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -39, J := 2 }
def rt292 : Nat × Nat × Nat := (1, 38, 0)
def r293 : Rec := { k := 65, l := 4, Ln := 20, Ld := 1, op := false, Hn := 43, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := -39, J := 2 }
def rt293 : Nat × Nat × Nat := (2, 37, 0)
def r294 : Rec := { k := 65, l := 4, Ln := 43, Ld := 2, op := false, Hn := 65, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt294 : Nat × Nat × Nat := (3, 18, 1)
def r295 : Rec := { k := 66, l := 4, Ln := 65, Ld := 4, op := false, Hn := 53, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -32, J := 2 }
def rt295 : Nat × Nat × Nat := (1, 31, 0)
def r296 : Rec := { k := 66, l := 4, Ln := 53, Ld := 3, op := false, Hn := 56, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -35, J := 2 }
def rt296 : Nat × Nat × Nat := (1, 34, 0)
def r297 : Rec := { k := 66, l := 4, Ln := 56, Ld := 3, op := false, Hn := 58, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -37, J := 2 }
def rt297 : Nat × Nat × Nat := (1, 36, 0)
def r298 : Rec := { k := 66, l := 4, Ln := 58, Ld := 3, op := false, Hn := 59, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -38, J := 2 }
def rt298 : Nat × Nat × Nat := (1, 37, 0)
def r299 : Rec := { k := 66, l := 4, Ln := 59, Ld := 3, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 40, J := -2 }
def rt299 : Nat × Nat × Nat := (2, 24, 1)
def r300 : Rec := { k := 66, l := 4, Ln := 20, Ld := 1, op := false, Hn := 64, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -39, J := 2 }
def rt300 : Nat × Nat × Nat := (2, 37, 0)
def r301 : Rec := { k := 66, l := 4, Ln := 64, Ld := 3, op := false, Hn := 22, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -42, J := 2 }
def rt301 : Nat × Nat × Nat := (2, 40, 0)
def r302 : Rec := { k := 67, l := 4, Ln := 33, Ld := 2, op := false, Hn := 18, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -32, J := 2 }
def rt302 : Nat × Nat × Nat := (1, 31, 0)
def r303 : Rec := { k := 67, l := 4, Ln := 18, Ld := 1, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 38, J := -2 }
def rt303 : Nat × Nat × Nat := (2, 27, 1)
def r304 : Rec := { k := 67, l := 4, Ln := 19, Ld := 1, op := false, Hn := 39, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 39, J := -2 }
def rt304 : Nat × Nat × Nat := (2, 26, 1)
def r305 : Rec := { k := 67, l := 4, Ln := 39, Ld := 2, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 40, J := -2 }
def rt305 : Nat × Nat × Nat := (2, 25, 1)
def r306 : Rec := { k := 67, l := 4, Ln := 20, Ld := 1, op := false, Hn := 21, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 42, J := -2 }
def rt306 : Nat × Nat × Nat := (3, 22, 1)
def r307 : Rec := { k := 67, l := 4, Ln := 21, Ld := 1, op := false, Hn := 67, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -40, J := 2 }
def rt307 : Nat × Nat × Nat := (2, 38, 0)
def r308 : Rec := { k := 68, l := 4, Ln := 67, Ld := 4, op := false, Hn := 55, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -33, J := 2 }
def rt308 : Nat × Nat × Nat := (1, 32, 0)
def r309 : Rec := { k := 68, l := 4, Ln := 55, Ld := 3, op := false, Hn := 77, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -36, J := 2 }
def rt309 : Nat × Nat × Nat := (1, 35, 0)
def r310 : Rec := { k := 68, l := 4, Ln := 77, Ld := 4, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -38, J := 2 }
def rt310 : Nat × Nat × Nat := (1, 37, 0)
def r311 : Rec := { k := 68, l := 4, Ln := 20, Ld := 1, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 41, J := -2 }
def rt311 : Nat × Nat × Nat := (2, 25, 1)
def r312 : Rec := { k := 68, l := 4, Ln := 41, Ld := 2, op := false, Hn := 83, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 83, J := -4 }
def rt312 : Nat × Nat × Nat := (3, 50, 0)
def r313 : Rec := { k := 68, l := 4, Ln := 83, Ld := 4, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 42, J := -2 }
def rt313 : Nat × Nat × Nat := (2, 24, 1)
def r314 : Rec := { k := 68, l := 4, Ln := 21, Ld := 1, op := false, Hn := 68, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -41, J := 2 }
def rt314 : Nat × Nat × Nat := (2, 39, 0)
def r315 : Rec := { k := 69, l := 4, Ln := 17, Ld := 1, op := false, Hn := 37, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -33, J := 2 }
def rt315 : Nat × Nat × Nat := (1, 32, 0)
def r316 : Rec := { k := 69, l := 4, Ln := 37, Ld := 2, op := false, Hn := 58, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -36, J := 2 }
def rt316 : Nat × Nat × Nat := (1, 35, 0)
def r317 : Rec := { k := 69, l := 4, Ln := 58, Ld := 3, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -77, J := 4 }
def rt317 : Nat × Nat × Nat := (0, 8, 1)
def r318 : Rec := { k := 69, l := 4, Ln := 20, Ld := 1, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 41, J := -2 }
def rt318 : Nat × Nat × Nat := (2, 26, 1)
def r319 : Rec := { k := 69, l := 4, Ln := 41, Ld := 2, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 42, J := -2 }
def rt319 : Nat × Nat × Nat := (2, 25, 1)
def r320 : Rec := { k := 69, l := 4, Ln := 21, Ld := 1, op := false, Hn := 45, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := -41, J := 2 }
def rt320 : Nat × Nat × Nat := (2, 39, 0)
def r321 : Rec := { k := 69, l := 4, Ln := 45, Ld := 2, op := false, Hn := 23, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 46, J := -2 }
def rt321 : Nat × Nat × Nat := (3, 20, 1)
def r322 : Rec := { k := 70, l := 4, Ln := 69, Ld := 4, op := false, Hn := 75, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -34, J := 2 }
def rt322 : Nat × Nat × Nat := (1, 33, 0)
def r323 : Rec := { k := 70, l := 4, Ln := 75, Ld := 4, op := false, Hn := 79, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -37, J := 2 }
def rt323 : Nat × Nat × Nat := (1, 36, 0)
def r324 : Rec := { k := 70, l := 4, Ln := 79, Ld := 4, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -39, J := 2 }
def rt324 : Nat × Nat × Nat := (1, 38, 0)
def r325 : Rec := { k := 70, l := 4, Ln := 41, Ld := 2, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 42, J := -2 }
def rt325 : Nat × Nat × Nat := (2, 26, 1)
def r326 : Rec := { k := 70, l := 4, Ln := 21, Ld := 1, op := false, Hn := 67, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -41, J := 2 }
def rt326 : Nat × Nat × Nat := (2, 39, 0)
def r327 : Rec := { k := 70, l := 4, Ln := 67, Ld := 3, op := false, Hn := 70, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -44, J := 2 }
def rt327 : Nat × Nat × Nat := (2, 42, 0)
def r328 : Rec := { k := 71, l := 4, Ln := 35, Ld := 2, op := false, Hn := 19, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -34, J := 2 }
def rt328 : Nat × Nat × Nat := (1, 33, 0)
def r329 : Rec := { k := 71, l := 4, Ln := 19, Ld := 1, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -37, J := 2 }
def rt329 : Nat × Nat × Nat := (1, 36, 0)
def r330 : Rec := { k := 71, l := 4, Ln := 20, Ld := 1, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 41, J := -2 }
def rt330 : Nat × Nat × Nat := (2, 28, 1)
def r331 : Rec := { k := 71, l := 4, Ln := 41, Ld := 2, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 42, J := -2 }
def rt331 : Nat × Nat × Nat := (2, 27, 1)
def r332 : Rec := { k := 71, l := 4, Ln := 21, Ld := 1, op := false, Hn := 43, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 43, J := -2 }
def rt332 : Nat × Nat × Nat := (2, 26, 1)
def r333 : Rec := { k := 71, l := 4, Ln := 43, Ld := 2, op := false, Hn := 87, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 87, J := -4 }
def rt333 : Nat × Nat × Nat := (3, 52, 0)
def r334 : Rec := { k := 71, l := 4, Ln := 87, Ld := 4, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -43, J := 2 }
def rt334 : Nat × Nat × Nat := (1, 42, 0)
def r335 : Rec := { k := 71, l := 4, Ln := 22, Ld := 1, op := false, Hn := 71, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -43, J := 2 }
def rt335 : Nat × Nat × Nat := (2, 41, 0)
def r336 : Rec := { k := 72, l := 4, Ln := 71, Ld := 4, op := false, Hn := 39, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -35, J := 2 }
def rt336 : Nat × Nat × Nat := (1, 34, 0)
def r337 : Rec := { k := 72, l := 4, Ln := 39, Ld := 2, op := false, Hn := 61, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -38, J := 2 }
def rt337 : Nat × Nat × Nat := (1, 37, 0)
def r338 : Rec := { k := 72, l := 4, Ln := 61, Ld := 3, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -40, J := 2 }
def rt338 : Nat × Nat × Nat := (1, 39, 0)
def r339 : Rec := { k := 72, l := 4, Ln := 21, Ld := 1, op := false, Hn := 43, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 43, J := -2 }
def rt339 : Nat × Nat × Nat := (2, 27, 1)
def r340 : Rec := { k := 72, l := 4, Ln := 43, Ld := 2, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt340 : Nat × Nat × Nat := (2, 26, 1)
def r341 : Rec := { k := 72, l := 4, Ln := 22, Ld := 1, op := false, Hn := 71, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -43, J := 2 }
def rt341 : Nat × Nat × Nat := (2, 41, 0)
def r342 : Rec := { k := 72, l := 4, Ln := 71, Ld := 3, op := false, Hn := 24, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := 48, J := -2 }
def rt342 : Nat × Nat × Nat := (3, 21, 1)
def r343 : Rec := { k := 73, l := 4, Ln := 18, Ld := 1, op := false, Hn := 39, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -35, J := 2 }
def rt343 : Nat × Nat × Nat := (1, 34, 0)
def r344 : Rec := { k := 73, l := 4, Ln := 39, Ld := 2, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -38, J := 2 }
def rt344 : Nat × Nat × Nat := (1, 37, 0)
def r345 : Rec := { k := 73, l := 4, Ln := 41, Ld := 2, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -81, J := 4 }
def rt345 : Nat × Nat × Nat := (0, 8, 1)
def r346 : Rec := { k := 73, l := 4, Ln := 21, Ld := 1, op := false, Hn := 43, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 43, J := -2 }
def rt346 : Nat × Nat × Nat := (2, 28, 1)
def r347 : Rec := { k := 73, l := 4, Ln := 43, Ld := 2, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 44, J := -2 }
def rt347 : Nat × Nat × Nat := (2, 27, 1)
def r348 : Rec := { k := 73, l := 4, Ln := 22, Ld := 1, op := false, Hn := 47, Hd := 2, w := 4, x := 2, y := 1, u := 1, v := 0, I := -43, J := 2 }
def rt348 : Nat × Nat × Nat := (2, 41, 0)
def r349 : Rec := { k := 73, l := 4, Ln := 47, Ld := 2, op := false, Hn := 73, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -46, J := 2 }
def rt349 : Nat × Nat × Nat := (2, 44, 0)
def r350 : Rec := { k := 74, l := 4, Ln := 73, Ld := 4, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -36, J := 2 }
def rt350 : Nat × Nat × Nat := (1, 35, 0)
def r351 : Rec := { k := 74, l := 4, Ln := 20, Ld := 1, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 42, J := -2 }
def rt351 : Nat × Nat × Nat := (2, 30, 1)
def r352 : Rec := { k := 74, l := 4, Ln := 21, Ld := 1, op := false, Hn := 43, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt352 : Nat × Nat × Nat := (2, 28, 1)
def r353 : Rec := { k := 74, l := 4, Ln := 43, Ld := 2, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt353 : Nat × Nat × Nat := (2, 28, 1)
def r354 : Rec := { k := 74, l := 4, Ln := 22, Ld := 1, op := false, Hn := 45, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 45, J := -2 }
def rt354 : Nat × Nat × Nat := (2, 27, 1)
def r355 : Rec := { k := 74, l := 4, Ln := 45, Ld := 2, op := false, Hn := 91, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 91, J := -4 }
def rt355 : Nat × Nat × Nat := (3, 54, 0)
def r356 : Rec := { k := 74, l := 4, Ln := 91, Ld := 4, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 46, J := -2 }
def rt356 : Nat × Nat × Nat := (2, 26, 1)
def r357 : Rec := { k := 74, l := 4, Ln := 23, Ld := 1, op := false, Hn := 74, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -44, J := 2 }
def rt357 : Nat × Nat × Nat := (2, 42, 0)
def r358 : Rec := { k := 75, l := 4, Ln := 37, Ld := 2, op := false, Hn := 20, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -36, J := 2 }
def rt358 : Nat × Nat × Nat := (1, 35, 0)
def r359 : Rec := { k := 75, l := 4, Ln := 20, Ld := 1, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -39, J := 2 }
def rt359 : Nat × Nat × Nat := (1, 38, 0)
def r360 : Rec := { k := 75, l := 4, Ln := 21, Ld := 1, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 44, J := -2 }
def rt360 : Nat × Nat × Nat := (2, 29, 1)
def r361 : Rec := { k := 75, l := 4, Ln := 22, Ld := 1, op := false, Hn := 45, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 45, J := -2 }
def rt361 : Nat × Nat × Nat := (2, 28, 1)
def r362 : Rec := { k := 75, l := 4, Ln := 45, Ld := 2, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 46, J := -2 }
def rt362 : Nat × Nat × Nat := (2, 27, 1)
def r363 : Rec := { k := 75, l := 4, Ln := 23, Ld := 1, op := false, Hn := 25, Hd := 1, w := 4, x := 2, y := 1, u := 1, v := 0, I := -45, J := 2 }
def rt363 : Nat × Nat × Nat := (2, 43, 0)
def r364 : Rec := { k := 76, l := 4, Ln := 75, Ld := 4, op := false, Hn := 41, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -37, J := 2 }
def rt364 : Nat × Nat × Nat := (1, 36, 0)
def r365 : Rec := { k := 76, l := 4, Ln := 41, Ld := 2, op := false, Hn := 43, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -40, J := 2 }
def rt365 : Nat × Nat × Nat := (1, 39, 0)
def r366 : Rec := { k := 76, l := 4, Ln := 43, Ld := 2, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt366 : Nat × Nat × Nat := (2, 30, 1)
def r367 : Rec := { k := 76, l := 4, Ln := 22, Ld := 1, op := false, Hn := 45, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 45, J := -2 }
def rt367 : Nat × Nat × Nat := (2, 29, 1)
def r368 : Rec := { k := 76, l := 4, Ln := 45, Ld := 2, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 46, J := -2 }
def rt368 : Nat × Nat × Nat := (2, 28, 1)
def r369 : Rec := { k := 76, l := 4, Ln := 23, Ld := 1, op := false, Hn := 74, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -45, J := 2 }
def rt369 : Nat × Nat × Nat := (2, 43, 0)
def r370 : Rec := { k := 76, l := 4, Ln := 74, Ld := 3, op := false, Hn := 76, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -98, J := 4 }
def rt370 : Nat × Nat × Nat := (1, 21, 1)
def r371 : Rec := { k := 77, l := 4, Ln := 19, Ld := 1, op := false, Hn := 62, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -37, J := 2 }
def rt371 : Nat × Nat × Nat := (1, 36, 0)
def r372 : Rec := { k := 77, l := 4, Ln := 62, Ld := 3, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -41, J := 2 }
def rt372 : Nat × Nat × Nat := (1, 40, 0)
def r373 : Rec := { k := 77, l := 4, Ln := 22, Ld := 1, op := false, Hn := 45, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 45, J := -2 }
def rt373 : Nat × Nat × Nat := (2, 30, 1)
def r374 : Rec := { k := 77, l := 4, Ln := 45, Ld := 2, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 46, J := -2 }
def rt374 : Nat × Nat × Nat := (2, 29, 1)
def r375 : Rec := { k := 77, l := 4, Ln := 23, Ld := 1, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 47, J := -2 }
def rt375 : Nat × Nat × Nat := (2, 28, 1)
def r376 : Rec := { k := 77, l := 4, Ln := 47, Ld := 2, op := false, Hn := 95, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 95, J := -4 }
def rt376 : Nat × Nat × Nat := (3, 56, 0)
def r377 : Rec := { k := 77, l := 4, Ln := 95, Ld := 4, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -47, J := 2 }
def rt377 : Nat × Nat × Nat := (1, 46, 0)
def r378 : Rec := { k := 77, l := 4, Ln := 24, Ld := 1, op := false, Hn := 77, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -46, J := 2 }
def rt378 : Nat × Nat × Nat := (2, 44, 0)
def r379 : Rec := { k := 78, l := 4, Ln := 77, Ld := 4, op := false, Hn := 21, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -38, J := 2 }
def rt379 : Nat × Nat × Nat := (1, 37, 0)
def r380 : Rec := { k := 78, l := 4, Ln := 21, Ld := 1, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 44, J := -2 }
def rt380 : Nat × Nat × Nat := (2, 32, 1)
def r381 : Rec := { k := 78, l := 4, Ln := 22, Ld := 1, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 46, J := -2 }
def rt381 : Nat × Nat × Nat := (2, 30, 1)
def r382 : Rec := { k := 78, l := 4, Ln := 23, Ld := 1, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 47, J := -2 }
def rt382 : Nat × Nat × Nat := (2, 29, 1)
def r383 : Rec := { k := 78, l := 4, Ln := 47, Ld := 2, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 48, J := -2 }
def rt383 : Nat × Nat × Nat := (2, 28, 1)
def r384 : Rec := { k := 78, l := 4, Ln := 24, Ld := 1, op := false, Hn := 26, Hd := 1, w := 4, x := 2, y := 1, u := 1, v := 0, I := -47, J := 2 }
def rt384 : Nat × Nat × Nat := (2, 45, 0)
def r385 : Rec := { k := 79, l := 4, Ln := 39, Ld := 2, op := false, Hn := 85, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -38, J := 2 }
def rt385 : Nat × Nat × Nat := (1, 37, 0)
def r386 : Rec := { k := 79, l := 4, Ln := 85, Ld := 4, op := false, Hn := 45, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -42, J := 2 }
def rt386 : Nat × Nat × Nat := (1, 41, 0)
def r387 : Rec := { k := 79, l := 4, Ln := 45, Ld := 2, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -89, J := 4 }
def rt387 : Nat × Nat × Nat := (0, 10, 1)
def r388 : Rec := { k := 79, l := 4, Ln := 23, Ld := 1, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 47, J := -2 }
def rt388 : Nat × Nat × Nat := (2, 30, 1)
def r389 : Rec := { k := 79, l := 4, Ln := 47, Ld := 2, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 48, J := -2 }
def rt389 : Nat × Nat × Nat := (2, 29, 1)
def r390 : Rec := { k := 79, l := 4, Ln := 24, Ld := 1, op := false, Hn := 26, Hd := 1, w := 4, x := 2, y := 1, u := 1, v := 0, I := -47, J := 2 }
def rt390 : Nat × Nat × Nat := (2, 45, 0)
def r391 : Rec := { k := 79, l := 4, Ln := 26, Ld := 1, op := false, Hn := 79, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 106, J := -4 }
def rt391 : Nat × Nat × Nat := (4, 48, 0)
def r392 : Rec := { k := 80, l := 4, Ln := 79, Ld := 4, op := false, Hn := 65, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -39, J := 2 }
def rt392 : Nat × Nat × Nat := (1, 38, 0)
def r393 : Rec := { k := 80, l := 4, Ln := 65, Ld := 3, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -43, J := 2 }
def rt393 : Nat × Nat × Nat := (1, 42, 0)
def r394 : Rec := { k := 80, l := 4, Ln := 23, Ld := 1, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 48, J := -2 }
def rt394 : Nat × Nat × Nat := (2, 30, 1)
def r395 : Rec := { k := 80, l := 4, Ln := 47, Ld := 2, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 48, J := -2 }
def rt395 : Nat × Nat × Nat := (2, 30, 1)
def r396 : Rec := { k := 80, l := 4, Ln := 24, Ld := 1, op := false, Hn := 49, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 49, J := -2 }
def rt396 : Nat × Nat × Nat := (2, 29, 1)
def r397 : Rec := { k := 80, l := 4, Ln := 49, Ld := 2, op := false, Hn := 99, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 99, J := -4 }
def rt397 : Nat × Nat × Nat := (3, 58, 0)
def r398 : Rec := { k := 80, l := 4, Ln := 99, Ld := 4, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 50, J := -2 }
def rt398 : Nat × Nat × Nat := (2, 28, 1)
def r399 : Rec := { k := 80, l := 4, Ln := 25, Ld := 1, op := false, Hn := 80, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -48, J := 2 }
def rt399 : Nat × Nat × Nat := (2, 46, 0)
def r400 : Rec := { k := 81, l := 4, Ln := 20, Ld := 1, op := false, Hn := 87, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -39, J := 2 }
def rt400 : Nat × Nat × Nat := (1, 38, 0)
def r401 : Rec := { k := 81, l := 4, Ln := 87, Ld := 4, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -43, J := 2 }
def rt401 : Nat × Nat × Nat := (1, 42, 0)
def r402 : Rec := { k := 81, l := 4, Ln := 23, Ld := 1, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 48, J := -2 }
def rt402 : Nat × Nat × Nat := (2, 31, 1)
def r403 : Rec := { k := 81, l := 4, Ln := 24, Ld := 1, op := false, Hn := 49, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 49, J := -2 }
def rt403 : Nat × Nat × Nat := (2, 30, 1)
def r404 : Rec := { k := 81, l := 4, Ln := 49, Ld := 2, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 50, J := -2 }
def rt404 : Nat × Nat × Nat := (2, 29, 1)
def r405 : Rec := { k := 81, l := 4, Ln := 25, Ld := 1, op := false, Hn := 27, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -48, J := 2 }
def rt405 : Nat × Nat × Nat := (2, 46, 0)
def r406 : Rec := { k := 82, l := 4, Ln := 81, Ld := 4, op := false, Hn := 22, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -40, J := 2 }
def rt406 : Nat × Nat × Nat := (1, 39, 0)
def r407 : Rec := { k := 82, l := 4, Ln := 22, Ld := 1, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 46, J := -2 }
def rt407 : Nat × Nat × Nat := (2, 34, 1)
def r408 : Rec := { k := 82, l := 4, Ln := 23, Ld := 1, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 48, J := -2 }
def rt408 : Nat × Nat × Nat := (2, 32, 1)
def r409 : Rec := { k := 82, l := 4, Ln := 24, Ld := 1, op := false, Hn := 49, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 49, J := -2 }
def rt409 : Nat × Nat × Nat := (2, 31, 1)
def r410 : Rec := { k := 82, l := 4, Ln := 49, Ld := 2, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 50, J := -2 }
def rt410 : Nat × Nat × Nat := (2, 30, 1)
def r411 : Rec := { k := 82, l := 4, Ln := 25, Ld := 1, op := false, Hn := 27, Hd := 1, w := 4, x := 2, y := 1, u := 1, v := 0, I := -49, J := 2 }
def rt411 : Nat × Nat × Nat := (2, 47, 0)
def r412 : Rec := { k := 82, l := 4, Ln := 27, Ld := 1, op := false, Hn := 82, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 110, J := -4 }
def rt412 : Nat × Nat × Nat := (4, 50, 0)
def r413 : Rec := { k := 83, l := 4, Ln := 41, Ld := 2, op := false, Hn := 67, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -40, J := 2 }
def rt413 : Nat × Nat × Nat := (1, 39, 0)
def r414 : Rec := { k := 83, l := 4, Ln := 67, Ld := 3, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -44, J := 2 }
def rt414 : Nat × Nat × Nat := (1, 43, 0)
def r415 : Rec := { k := 83, l := 4, Ln := 47, Ld := 2, op := false, Hn := 97, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -46, J := 2 }
def rt415 : Nat × Nat × Nat := (1, 45, 0)
def r416 : Rec := { k := 83, l := 4, Ln := 97, Ld := 4, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -48, J := 2 }
def rt416 : Nat × Nat × Nat := (1, 47, 0)
def r417 : Rec := { k := 83, l := 4, Ln := 25, Ld := 1, op := false, Hn := 51, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 51, J := -2 }
def rt417 : Nat × Nat × Nat := (2, 30, 1)
def r418 : Rec := { k := 83, l := 4, Ln := 51, Ld := 2, op := false, Hn := 103, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 103, J := -4 }
def rt418 : Nat × Nat × Nat := (3, 60, 0)
def r419 : Rec := { k := 83, l := 4, Ln := 103, Ld := 4, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -51, J := 2 }
def rt419 : Nat × Nat × Nat := (1, 50, 0)
def r420 : Rec := { k := 83, l := 4, Ln := 26, Ld := 1, op := false, Hn := 83, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -50, J := 2 }
def rt420 : Nat × Nat × Nat := (2, 48, 0)
def r421 : Rec := { k := 84, l := 4, Ln := 83, Ld := 4, op := false, Hn := 91, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -41, J := 2 }
def rt421 : Nat × Nat × Nat := (1, 40, 0)
def r422 : Rec := { k := 84, l := 4, Ln := 91, Ld := 4, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -45, J := 2 }
def rt422 : Nat × Nat × Nat := (1, 44, 0)
def r423 : Rec := { k := 84, l := 4, Ln := 24, Ld := 1, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 50, J := -2 }
def rt423 : Nat × Nat × Nat := (2, 32, 1)
def r424 : Rec := { k := 84, l := 4, Ln := 25, Ld := 1, op := false, Hn := 51, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 51, J := -2 }
def rt424 : Nat × Nat × Nat := (2, 31, 1)
def r425 : Rec := { k := 84, l := 4, Ln := 51, Ld := 2, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 52, J := -2 }
def rt425 : Nat × Nat × Nat := (2, 30, 1)
def r426 : Rec := { k := 84, l := 4, Ln := 26, Ld := 1, op := false, Hn := 28, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -50, J := 2 }
def rt426 : Nat × Nat × Nat := (2, 48, 0)
def r427 : Rec := { k := 85, l := 4, Ln := 21, Ld := 1, op := false, Hn := 23, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -41, J := 2 }
def rt427 : Nat × Nat × Nat := (1, 40, 0)
def r428 : Rec := { k := 85, l := 4, Ln := 23, Ld := 1, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -45, J := 2 }
def rt428 : Nat × Nat × Nat := (1, 44, 0)
def r429 : Rec := { k := 85, l := 4, Ln := 24, Ld := 1, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 50, J := -2 }
def rt429 : Nat × Nat × Nat := (2, 33, 1)
def r430 : Rec := { k := 85, l := 4, Ln := 25, Ld := 1, op := false, Hn := 51, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 51, J := -2 }
def rt430 : Nat × Nat × Nat := (2, 32, 1)
def r431 : Rec := { k := 85, l := 4, Ln := 51, Ld := 2, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 52, J := -2 }
def rt431 : Nat × Nat × Nat := (2, 31, 1)
def r432 : Rec := { k := 85, l := 4, Ln := 26, Ld := 1, op := false, Hn := 85, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -51, J := 2 }
def rt432 : Nat × Nat × Nat := (2, 49, 0)
def r433 : Rec := { k := 86, l := 4, Ln := 85, Ld := 4, op := false, Hn := 93, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -42, J := 2 }
def rt433 : Nat × Nat × Nat := (1, 41, 0)
def r434 : Rec := { k := 86, l := 4, Ln := 93, Ld := 4, op := false, Hn := 49, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -46, J := 2 }
def rt434 : Nat × Nat × Nat := (1, 45, 0)
def r435 : Rec := { k := 86, l := 4, Ln := 49, Ld := 2, op := false, Hn := 101, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -48, J := 2 }
def rt435 : Nat × Nat × Nat := (1, 47, 0)
def r436 : Rec := { k := 86, l := 4, Ln := 101, Ld := 4, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -50, J := 2 }
def rt436 : Nat × Nat × Nat := (1, 49, 0)
def r437 : Rec := { k := 86, l := 4, Ln := 26, Ld := 1, op := false, Hn := 53, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 53, J := -2 }
def rt437 : Nat × Nat × Nat := (2, 31, 1)
def r438 : Rec := { k := 86, l := 4, Ln := 53, Ld := 2, op := false, Hn := 107, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 107, J := -4 }
def rt438 : Nat × Nat × Nat := (3, 62, 0)
def r439 : Rec := { k := 86, l := 4, Ln := 107, Ld := 4, op := false, Hn := 27, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 54, J := -2 }
def rt439 : Nat × Nat × Nat := (2, 30, 1)
def r440 : Rec := { k := 86, l := 4, Ln := 27, Ld := 1, op := false, Hn := 86, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -52, J := 2 }
def rt440 : Nat × Nat × Nat := (2, 50, 0)
def r441 : Rec := { k := 87, l := 4, Ln := 43, Ld := 2, op := false, Hn := 47, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -42, J := 2 }
def rt441 : Nat × Nat × Nat := (1, 41, 0)
def r442 : Rec := { k := 87, l := 4, Ln := 47, Ld := 2, op := false, Hn := 74, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -46, J := 2 }
def rt442 : Nat × Nat × Nat := (1, 45, 0)
def r443 : Rec := { k := 87, l := 4, Ln := 74, Ld := 3, op := false, Hn := 77, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -49, J := 2 }
def rt443 : Nat × Nat × Nat := (1, 48, 0)
def r444 : Rec := { k := 87, l := 4, Ln := 77, Ld := 3, op := false, Hn := 79, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -51, J := 2 }
def rt444 : Nat × Nat × Nat := (1, 50, 0)
def r445 : Rec := { k := 87, l := 4, Ln := 79, Ld := 3, op := false, Hn := 80, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -105, J := 4 }
def rt445 : Nat × Nat × Nat := (0, 18, 1)
def r446 : Rec := { k := 87, l := 4, Ln := 80, Ld := 3, op := false, Hn := 27, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 2 }
def rt446 : Nat × Nat × Nat := (1, 52, 0)
def r447 : Rec := { k := 87, l := 4, Ln := 27, Ld := 1, op := false, Hn := 29, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -52, J := 2 }
def rt447 : Nat × Nat × Nat := (2, 50, 0)
def r448 : Rec := { k := 88, l := 4, Ln := 87, Ld := 4, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -43, J := 2 }
def rt448 : Nat × Nat × Nat := (1, 42, 0)
def r449 : Rec := { k := 88, l := 4, Ln := 24, Ld := 1, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 50, J := -2 }
def rt449 : Nat × Nat × Nat := (2, 36, 1)
def r450 : Rec := { k := 88, l := 4, Ln := 25, Ld := 1, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 52, J := -2 }
def rt450 : Nat × Nat × Nat := (2, 34, 1)
def r451 : Rec := { k := 88, l := 4, Ln := 26, Ld := 1, op := false, Hn := 53, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 53, J := -2 }
def rt451 : Nat × Nat × Nat := (2, 33, 1)
def r452 : Rec := { k := 88, l := 4, Ln := 53, Ld := 2, op := false, Hn := 27, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 54, J := -2 }
def rt452 : Nat × Nat × Nat := (2, 32, 1)
def r453 : Rec := { k := 88, l := 4, Ln := 27, Ld := 1, op := false, Hn := 88, Hd := 3, w := 4, x := 2, y := 1, u := 1, v := 0, I := -53, J := 2 }
def rt453 : Nat × Nat × Nat := (2, 51, 0)
def r454 : Rec := { k := 89, l := 4, Ln := 22, Ld := 1, op := false, Hn := 24, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -43, J := 2 }
def rt454 : Nat × Nat × Nat := (1, 42, 0)
def r455 : Rec := { k := 89, l := 4, Ln := 24, Ld := 1, op := false, Hn := 101, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -47, J := 2 }
def rt455 : Nat × Nat × Nat := (1, 46, 0)
def r456 : Rec := { k := 89, l := 4, Ln := 101, Ld := 4, op := false, Hn := 105, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -50, J := 2 }
def rt456 : Nat × Nat × Nat := (1, 49, 0)
def r457 : Rec := { k := 89, l := 4, Ln := 105, Ld := 4, op := false, Hn := 27, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -52, J := 2 }
def rt457 : Nat × Nat × Nat := (1, 51, 0)
def r458 : Rec := { k := 89, l := 4, Ln := 27, Ld := 1, op := false, Hn := 55, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 55, J := -2 }
def rt458 : Nat × Nat × Nat := (2, 32, 1)
def r459 : Rec := { k := 89, l := 4, Ln := 55, Ld := 2, op := false, Hn := 111, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 111, J := -4 }
def rt459 : Nat × Nat × Nat := (3, 64, 0)
def r460 : Rec := { k := 89, l := 4, Ln := 111, Ld := 4, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -55, J := 2 }
def rt460 : Nat × Nat × Nat := (1, 54, 0)
def r461 : Rec := { k := 89, l := 4, Ln := 28, Ld := 1, op := false, Hn := 89, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt461 : Nat × Nat × Nat := (2, 52, 0)
def r462 : Rec := { k := 90, l := 4, Ln := 89, Ld := 4, op := false, Hn := 73, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -44, J := 2 }
def rt462 : Nat × Nat × Nat := (1, 43, 0)
def r463 : Rec := { k := 90, l := 4, Ln := 73, Ld := 3, op := false, Hn := 77, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -48, J := 2 }
def rt463 : Nat × Nat × Nat := (1, 47, 0)
def r464 : Rec := { k := 90, l := 4, Ln := 77, Ld := 3, op := false, Hn := 80, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -51, J := 2 }
def rt464 : Nat × Nat × Nat := (1, 50, 0)
def r465 : Rec := { k := 90, l := 4, Ln := 80, Ld := 3, op := false, Hn := 82, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -53, J := 2 }
def rt465 : Nat × Nat × Nat := (1, 52, 0)
def r466 : Rec := { k := 90, l := 4, Ln := 82, Ld := 3, op := false, Hn := 83, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt466 : Nat × Nat × Nat := (1, 53, 0)
def r467 : Rec := { k := 90, l := 4, Ln := 83, Ld := 3, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 56, J := -2 }
def rt467 : Nat × Nat × Nat := (2, 32, 1)
def r468 : Rec := { k := 90, l := 4, Ln := 28, Ld := 1, op := false, Hn := 30, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt468 : Nat × Nat × Nat := (2, 52, 0)
def r469 : Rec := { k := 91, l := 4, Ln := 45, Ld := 2, op := false, Hn := 49, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -44, J := 2 }
def rt469 : Nat × Nat × Nat := (1, 43, 0)
def r470 : Rec := { k := 91, l := 4, Ln := 49, Ld := 2, op := false, Hn := 103, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -48, J := 2 }
def rt470 : Nat × Nat × Nat := (1, 47, 0)
def r471 : Rec := { k := 91, l := 4, Ln := 103, Ld := 4, op := false, Hn := 107, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -51, J := 2 }
def rt471 : Nat × Nat × Nat := (1, 50, 0)
def r472 : Rec := { k := 91, l := 4, Ln := 107, Ld := 4, op := false, Hn := 55, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 2 }
def rt472 : Nat × Nat × Nat := (1, 52, 0)
def r473 : Rec := { k := 91, l := 4, Ln := 55, Ld := 2, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 56, J := -2 }
def rt473 : Nat × Nat × Nat := (2, 33, 1)
def r474 : Rec := { k := 91, l := 4, Ln := 28, Ld := 1, op := false, Hn := 91, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt474 : Nat × Nat × Nat := (2, 52, 0)
def r475 : Rec := { k := 92, l := 4, Ln := 91, Ld := 4, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -45, J := 2 }
def rt475 : Nat × Nat × Nat := (1, 44, 0)
def r476 : Rec := { k := 92, l := 4, Ln := 25, Ld := 1, op := false, Hn := 105, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -49, J := 2 }
def rt476 : Nat × Nat × Nat := (1, 48, 0)
def r477 : Rec := { k := 92, l := 4, Ln := 105, Ld := 4, op := false, Hn := 109, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -52, J := 2 }
def rt477 : Nat × Nat × Nat := (1, 51, 0)
def r478 : Rec := { k := 92, l := 4, Ln := 109, Ld := 4, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt478 : Nat × Nat × Nat := (1, 53, 0)
def r479 : Rec := { k := 92, l := 4, Ln := 28, Ld := 1, op := false, Hn := 57, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 57, J := -2 }
def rt479 : Nat × Nat × Nat := (2, 33, 1)
def r480 : Rec := { k := 92, l := 4, Ln := 57, Ld := 2, op := false, Hn := 115, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 115, J := -4 }
def rt480 : Nat × Nat × Nat := (3, 66, 0)
def r481 : Rec := { k := 92, l := 4, Ln := 115, Ld := 4, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 58, J := -2 }
def rt481 : Nat × Nat × Nat := (2, 32, 1)
def r482 : Rec := { k := 92, l := 4, Ln := 29, Ld := 1, op := false, Hn := 92, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt482 : Nat × Nat × Nat := (2, 54, 0)
def r483 : Rec := { k := 93, l := 4, Ln := 23, Ld := 1, op := false, Hn := 25, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -45, J := 2 }
def rt483 : Nat × Nat × Nat := (1, 44, 0)
def r484 : Rec := { k := 93, l := 4, Ln := 25, Ld := 1, op := false, Hn := 79, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -49, J := 2 }
def rt484 : Nat × Nat × Nat := (1, 48, 0)
def r485 : Rec := { k := 93, l := 4, Ln := 79, Ld := 3, op := false, Hn := 82, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -52, J := 2 }
def rt485 : Nat × Nat × Nat := (1, 51, 0)
def r486 : Rec := { k := 93, l := 4, Ln := 82, Ld := 3, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -109, J := 4 }
def rt486 : Nat × Nat × Nat := (0, 16, 1)
def r487 : Rec := { k := 93, l := 4, Ln := 28, Ld := 1, op := false, Hn := 57, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 57, J := -2 }
def rt487 : Nat × Nat × Nat := (2, 34, 1)
def r488 : Rec := { k := 93, l := 4, Ln := 57, Ld := 2, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 58, J := -2 }
def rt488 : Nat × Nat × Nat := (2, 33, 1)
def r489 : Rec := { k := 93, l := 4, Ln := 29, Ld := 1, op := false, Hn := 31, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt489 : Nat × Nat × Nat := (2, 54, 0)
def r490 : Rec := { k := 94, l := 4, Ln := 93, Ld := 4, op := false, Hn := 51, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -46, J := 2 }
def rt490 : Nat × Nat × Nat := (1, 45, 0)
def r491 : Rec := { k := 94, l := 4, Ln := 51, Ld := 2, op := false, Hn := 107, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -50, J := 2 }
def rt491 : Nat × Nat × Nat := (1, 49, 0)
def r492 : Rec := { k := 94, l := 4, Ln := 107, Ld := 4, op := false, Hn := 111, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -53, J := 2 }
def rt492 : Nat × Nat × Nat := (1, 52, 0)
def r493 : Rec := { k := 94, l := 4, Ln := 111, Ld := 4, op := false, Hn := 57, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -55, J := 2 }
def rt493 : Nat × Nat × Nat := (1, 54, 0)
def r494 : Rec := { k := 94, l := 4, Ln := 57, Ld := 2, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 58, J := -2 }
def rt494 : Nat × Nat × Nat := (2, 34, 1)
def r495 : Rec := { k := 94, l := 4, Ln := 29, Ld := 1, op := false, Hn := 94, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt495 : Nat × Nat × Nat := (2, 54, 0)
def r496 : Rec := { k := 95, l := 4, Ln := 47, Ld := 2, op := false, Hn := 77, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -46, J := 2 }
def rt496 : Nat × Nat × Nat := (1, 45, 0)
def r497 : Rec := { k := 95, l := 4, Ln := 77, Ld := 3, op := false, Hn := 109, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -51, J := 2 }
def rt497 : Nat × Nat × Nat := (1, 50, 0)
def r498 : Rec := { k := 95, l := 4, Ln := 109, Ld := 4, op := false, Hn := 113, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -54, J := 2 }
def rt498 : Nat × Nat × Nat := (1, 53, 0)
def r499 : Rec := { k := 95, l := 4, Ln := 113, Ld := 4, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -56, J := 2 }
def rt499 : Nat × Nat × Nat := (1, 55, 0)
def r500 : Rec := { k := 95, l := 4, Ln := 29, Ld := 1, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 59, J := -2 }
def rt500 : Nat × Nat × Nat := (2, 34, 1)
def r501 : Rec := { k := 95, l := 4, Ln := 59, Ld := 2, op := false, Hn := 119, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 119, J := -4 }
def rt501 : Nat × Nat × Nat := (3, 68, 0)
def r502 : Rec := { k := 95, l := 4, Ln := 119, Ld := 4, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -59, J := 2 }
def rt502 : Nat × Nat × Nat := (1, 58, 0)
def r503 : Rec := { k := 95, l := 4, Ln := 30, Ld := 1, op := false, Hn := 95, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt503 : Nat × Nat × Nat := (2, 56, 0)
def r504 : Rec := { k := 96, l := 4, Ln := 95, Ld := 4, op := false, Hn := 26, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -47, J := 2 }
def rt504 : Nat × Nat × Nat := (1, 46, 0)
def r505 : Rec := { k := 96, l := 4, Ln := 26, Ld := 1, op := false, Hn := 82, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -51, J := 2 }
def rt505 : Nat × Nat × Nat := (1, 50, 0)
def r506 : Rec := { k := 96, l := 4, Ln := 82, Ld := 3, op := false, Hn := 85, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt506 : Nat × Nat × Nat := (1, 53, 0)
def r507 : Rec := { k := 96, l := 4, Ln := 85, Ld := 3, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt507 : Nat × Nat × Nat := (1, 55, 0)
def r508 : Rec := { k := 96, l := 4, Ln := 29, Ld := 1, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 59, J := -2 }
def rt508 : Nat × Nat × Nat := (2, 35, 1)
def r509 : Rec := { k := 96, l := 4, Ln := 59, Ld := 2, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 60, J := -2 }
def rt509 : Nat × Nat × Nat := (2, 34, 1)
def r510 : Rec := { k := 96, l := 4, Ln := 30, Ld := 1, op := false, Hn := 32, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt510 : Nat × Nat × Nat := (2, 56, 0)
def r511 : Rec := { k := 97, l := 4, Ln := 24, Ld := 1, op := false, Hn := 105, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -47, J := 2 }
def rt511 : Nat × Nat × Nat := (1, 46, 0)
def r512 : Rec := { k := 97, l := 4, Ln := 105, Ld := 4, op := false, Hn := 111, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -52, J := 2 }
def rt512 : Nat × Nat × Nat := (1, 51, 0)
def r513 : Rec := { k := 97, l := 4, Ln := 111, Ld := 4, op := false, Hn := 115, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -55, J := 2 }
def rt513 : Nat × Nat × Nat := (1, 54, 0)
def r514 : Rec := { k := 97, l := 4, Ln := 115, Ld := 4, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -57, J := 2 }
def rt514 : Nat × Nat × Nat := (1, 56, 0)
def r515 : Rec := { k := 97, l := 4, Ln := 59, Ld := 2, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 60, J := -2 }
def rt515 : Nat × Nat × Nat := (2, 35, 1)
def r516 : Rec := { k := 97, l := 4, Ln := 30, Ld := 1, op := false, Hn := 97, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt516 : Nat × Nat × Nat := (2, 56, 0)
def r517 : Rec := { k := 98, l := 4, Ln := 97, Ld := 4, op := false, Hn := 53, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -48, J := 2 }
def rt517 : Nat × Nat × Nat := (1, 47, 0)
def r518 : Rec := { k := 98, l := 4, Ln := 53, Ld := 2, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -52, J := 2 }
def rt518 : Nat × Nat × Nat := (1, 51, 0)
def r519 : Rec := { k := 98, l := 4, Ln := 28, Ld := 1, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 58, J := -2 }
def rt519 : Nat × Nat × Nat := (2, 38, 1)
def r520 : Rec := { k := 98, l := 4, Ln := 29, Ld := 1, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 60, J := -2 }
def rt520 : Nat × Nat × Nat := (2, 36, 1)
def r521 : Rec := { k := 98, l := 4, Ln := 59, Ld := 2, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 60, J := -2 }
def rt521 : Nat × Nat × Nat := (2, 36, 1)
def r522 : Rec := { k := 98, l := 4, Ln := 30, Ld := 1, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 61, J := -2 }
def rt522 : Nat × Nat × Nat := (2, 35, 1)
def r523 : Rec := { k := 98, l := 4, Ln := 61, Ld := 2, op := false, Hn := 123, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 123, J := -4 }
def rt523 : Nat × Nat × Nat := (3, 70, 0)
def r524 : Rec := { k := 98, l := 4, Ln := 123, Ld := 4, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 62, J := -2 }
def rt524 : Nat × Nat × Nat := (2, 34, 1)
def r525 : Rec := { k := 98, l := 4, Ln := 31, Ld := 1, op := false, Hn := 98, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt525 : Nat × Nat × Nat := (2, 58, 0)
def r526 : Rec := { k := 99, l := 4, Ln := 49, Ld := 2, op := false, Hn := 107, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -48, J := 2 }
def rt526 : Nat × Nat × Nat := (1, 47, 0)
def r527 : Rec := { k := 99, l := 4, Ln := 107, Ld := 4, op := false, Hn := 85, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 2 }
def rt527 : Nat × Nat × Nat := (1, 52, 0)
def r528 : Rec := { k := 99, l := 4, Ln := 85, Ld := 3, op := false, Hn := 88, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -56, J := 2 }
def rt528 : Nat × Nat × Nat := (1, 55, 0)
def r529 : Rec := { k := 99, l := 4, Ln := 88, Ld := 3, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -117, J := 4 }
def rt529 : Nat × Nat × Nat := (0, 18, 1)
def r530 : Rec := { k := 99, l := 4, Ln := 30, Ld := 1, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 61, J := -2 }
def rt530 : Nat × Nat × Nat := (2, 36, 1)
def r531 : Rec := { k := 99, l := 4, Ln := 61, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 62, J := -2 }
def rt531 : Nat × Nat × Nat := (2, 35, 1)
def r532 : Rec := { k := 99, l := 4, Ln := 31, Ld := 1, op := false, Hn := 33, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt532 : Nat × Nat × Nat := (2, 58, 0)
def r533 : Rec := { k := 100, l := 4, Ln := 99, Ld := 4, op := false, Hn := 109, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -49, J := 2 }
def rt533 : Nat × Nat × Nat := (1, 48, 0)
def r534 : Rec := { k := 100, l := 4, Ln := 109, Ld := 4, op := false, Hn := 115, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt534 : Nat × Nat × Nat := (1, 53, 0)
def r535 : Rec := { k := 100, l := 4, Ln := 115, Ld := 4, op := false, Hn := 119, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -57, J := 2 }
def rt535 : Nat × Nat × Nat := (1, 56, 0)
def r536 : Rec := { k := 100, l := 4, Ln := 119, Ld := 4, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -59, J := 2 }
def rt536 : Nat × Nat × Nat := (1, 58, 0)
def r537 : Rec := { k := 100, l := 4, Ln := 61, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 62, J := -2 }
def rt537 : Nat × Nat × Nat := (2, 36, 1)
def r538 : Rec := { k := 100, l := 4, Ln := 31, Ld := 1, op := false, Hn := 100, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt538 : Nat × Nat × Nat := (2, 58, 0)
def r539 : Rec := { k := 101, l := 4, Ln := 25, Ld := 1, op := false, Hn := 82, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -49, J := 2 }
def rt539 : Nat × Nat × Nat := (1, 48, 0)
def r540 : Rec := { k := 101, l := 4, Ln := 82, Ld := 3, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -54, J := 2 }
def rt540 : Nat × Nat × Nat := (1, 53, 0)
def r541 : Rec := { k := 101, l := 4, Ln := 29, Ld := 1, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -57, J := 2 }
def rt541 : Nat × Nat × Nat := (1, 56, 0)
def r542 : Rec := { k := 101, l := 4, Ln := 30, Ld := 1, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 61, J := -2 }
def rt542 : Nat × Nat × Nat := (2, 38, 1)
def r543 : Rec := { k := 101, l := 4, Ln := 61, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 62, J := -2 }
def rt543 : Nat × Nat × Nat := (2, 37, 1)
def r544 : Rec := { k := 101, l := 4, Ln := 31, Ld := 1, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 63, J := -2 }
def rt544 : Nat × Nat × Nat := (2, 36, 1)
def r545 : Rec := { k := 101, l := 4, Ln := 63, Ld := 2, op := false, Hn := 127, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 127, J := -4 }
def rt545 : Nat × Nat × Nat := (3, 72, 0)
def r546 : Rec := { k := 101, l := 4, Ln := 127, Ld := 4, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -63, J := 2 }
def rt546 : Nat × Nat × Nat := (1, 62, 0)
def r547 : Rec := { k := 101, l := 4, Ln := 32, Ld := 1, op := false, Hn := 101, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -62, J := 2 }
def rt547 : Nat × Nat × Nat := (2, 60, 0)
def r548 : Rec := { k := 102, l := 4, Ln := 101, Ld := 4, op := false, Hn := 83, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -50, J := 2 }
def rt548 : Nat × Nat × Nat := (1, 49, 0)
def r549 : Rec := { k := 102, l := 4, Ln := 83, Ld := 3, op := false, Hn := 88, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -55, J := 2 }
def rt549 : Nat × Nat × Nat := (1, 54, 0)
def r550 : Rec := { k := 102, l := 4, Ln := 88, Ld := 3, op := false, Hn := 91, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt550 : Nat × Nat × Nat := (1, 57, 0)
def r551 : Rec := { k := 102, l := 4, Ln := 91, Ld := 3, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt551 : Nat × Nat × Nat := (1, 59, 0)
def r552 : Rec := { k := 102, l := 4, Ln := 31, Ld := 1, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 63, J := -2 }
def rt552 : Nat × Nat × Nat := (2, 37, 1)
def r553 : Rec := { k := 102, l := 4, Ln := 63, Ld := 2, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 64, J := -2 }
def rt553 : Nat × Nat × Nat := (2, 36, 1)
def r554 : Rec := { k := 102, l := 4, Ln := 32, Ld := 1, op := false, Hn := 34, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -62, J := 2 }
def rt554 : Nat × Nat × Nat := (2, 60, 0)
def r555 : Rec := { k := 103, l := 4, Ln := 51, Ld := 2, op := false, Hn := 28, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -50, J := 2 }
def rt555 : Nat × Nat × Nat := (1, 49, 0)
def r556 : Rec := { k := 103, l := 4, Ln := 28, Ld := 1, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -55, J := 2 }
def rt556 : Nat × Nat × Nat := (1, 54, 0)
def r557 : Rec := { k := 103, l := 4, Ln := 59, Ld := 2, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -58, J := 2 }
def rt557 : Nat × Nat × Nat := (1, 57, 0)
def r558 : Rec := { k := 103, l := 4, Ln := 61, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -121, J := 4 }
def rt558 : Nat × Nat × Nat := (0, 18, 1)
def r559 : Rec := { k := 103, l := 4, Ln := 31, Ld := 1, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 63, J := -2 }
def rt559 : Nat × Nat × Nat := (2, 38, 1)
def r560 : Rec := { k := 103, l := 4, Ln := 63, Ld := 2, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 64, J := -2 }
def rt560 : Nat × Nat × Nat := (2, 37, 1)
def r561 : Rec := { k := 103, l := 4, Ln := 32, Ld := 1, op := false, Hn := 103, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -62, J := 2 }
def rt561 : Nat × Nat × Nat := (2, 60, 0)
def r562 : Rec := { k := 104, l := 4, Ln := 103, Ld := 4, op := false, Hn := 85, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -51, J := 2 }
def rt562 : Nat × Nat × Nat := (1, 50, 0)
def r563 : Rec := { k := 104, l := 4, Ln := 85, Ld := 3, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt563 : Nat × Nat × Nat := (1, 55, 0)
def r564 : Rec := { k := 104, l := 4, Ln := 30, Ld := 1, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 62, J := -2 }
def rt564 : Nat × Nat × Nat := (2, 40, 1)
def r565 : Rec := { k := 104, l := 4, Ln := 31, Ld := 1, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 64, J := -2 }
def rt565 : Nat × Nat × Nat := (2, 38, 1)
def r566 : Rec := { k := 104, l := 4, Ln := 63, Ld := 2, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 64, J := -2 }
def rt566 : Nat × Nat × Nat := (2, 38, 1)
def r567 : Rec := { k := 104, l := 4, Ln := 32, Ld := 1, op := false, Hn := 65, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 65, J := -2 }
def rt567 : Nat × Nat × Nat := (2, 37, 1)
def r568 : Rec := { k := 104, l := 4, Ln := 65, Ld := 2, op := false, Hn := 131, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 131, J := -4 }
def rt568 : Nat × Nat × Nat := (3, 74, 0)
def r569 : Rec := { k := 104, l := 4, Ln := 131, Ld := 4, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 66, J := -2 }
def rt569 : Nat × Nat × Nat := (2, 36, 1)
def r570 : Rec := { k := 104, l := 4, Ln := 33, Ld := 1, op := false, Hn := 104, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -64, J := 2 }
def rt570 : Nat × Nat × Nat := (2, 62, 0)
def r571 : Rec := { k := 105, l := 4, Ln := 26, Ld := 1, op := false, Hn := 57, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -51, J := 2 }
def rt571 : Nat × Nat × Nat := (1, 50, 0)
def r572 : Rec := { k := 105, l := 4, Ln := 57, Ld := 2, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -56, J := 2 }
def rt572 : Nat × Nat × Nat := (1, 55, 0)
def r573 : Rec := { k := 105, l := 4, Ln := 30, Ld := 1, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -59, J := 2 }
def rt573 : Nat × Nat × Nat := (1, 58, 0)
def r574 : Rec := { k := 105, l := 4, Ln := 31, Ld := 1, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 64, J := -2 }
def rt574 : Nat × Nat × Nat := (2, 39, 1)
def r575 : Rec := { k := 105, l := 4, Ln := 32, Ld := 1, op := false, Hn := 65, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 65, J := -2 }
def rt575 : Nat × Nat × Nat := (2, 38, 1)
def r576 : Rec := { k := 105, l := 4, Ln := 65, Ld := 2, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 66, J := -2 }
def rt576 : Nat × Nat × Nat := (2, 37, 1)
def r577 : Rec := { k := 105, l := 4, Ln := 33, Ld := 1, op := false, Hn := 35, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -64, J := 2 }
def rt577 : Nat × Nat × Nat := (2, 62, 0)
def r578 : Rec := { k := 106, l := 4, Ln := 105, Ld := 4, op := false, Hn := 115, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -52, J := 2 }
def rt578 : Nat × Nat × Nat := (1, 51, 0)
def r579 : Rec := { k := 106, l := 4, Ln := 115, Ld := 4, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -57, J := 2 }
def rt579 : Nat × Nat × Nat := (1, 56, 0)
def r580 : Rec := { k := 106, l := 4, Ln := 61, Ld := 2, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt580 : Nat × Nat × Nat := (1, 59, 0)
def r581 : Rec := { k := 106, l := 4, Ln := 63, Ld := 2, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 64, J := -2 }
def rt581 : Nat × Nat × Nat := (2, 40, 1)
def r582 : Rec := { k := 106, l := 4, Ln := 32, Ld := 1, op := false, Hn := 65, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 65, J := -2 }
def rt582 : Nat × Nat × Nat := (2, 39, 1)
def r583 : Rec := { k := 106, l := 4, Ln := 65, Ld := 2, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 66, J := -2 }
def rt583 : Nat × Nat × Nat := (2, 38, 1)
def r584 : Rec := { k := 106, l := 4, Ln := 33, Ld := 1, op := false, Hn := 106, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -64, J := 2 }
def rt584 : Nat × Nat × Nat := (2, 62, 0)
def r585 : Rec := { k := 107, l := 4, Ln := 53, Ld := 2, op := false, Hn := 29, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -52, J := 2 }
def rt585 : Nat × Nat × Nat := (1, 51, 0)
def r586 : Rec := { k := 107, l := 4, Ln := 29, Ld := 1, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -57, J := 2 }
def rt586 : Nat × Nat × Nat := (1, 56, 0)
def r587 : Rec := { k := 107, l := 4, Ln := 61, Ld := 2, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -60, J := 2 }
def rt587 : Nat × Nat × Nat := (1, 59, 0)
def r588 : Rec := { k := 107, l := 4, Ln := 63, Ld := 2, op := false, Hn := 129, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -62, J := 2 }
def rt588 : Nat × Nat × Nat := (1, 61, 0)
def r589 : Rec := { k := 107, l := 4, Ln := 129, Ld := 4, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -64, J := 2 }
def rt589 : Nat × Nat × Nat := (1, 63, 0)
def r590 : Rec := { k := 107, l := 4, Ln := 33, Ld := 1, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 67, J := -2 }
def rt590 : Nat × Nat × Nat := (2, 38, 1)
def r591 : Rec := { k := 107, l := 4, Ln := 67, Ld := 2, op := false, Hn := 135, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 135, J := -4 }
def rt591 : Nat × Nat × Nat := (3, 76, 0)
def r592 : Rec := { k := 107, l := 4, Ln := 135, Ld := 4, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -67, J := 2 }
def rt592 : Nat × Nat × Nat := (1, 66, 0)
def r593 : Rec := { k := 107, l := 4, Ln := 34, Ld := 1, op := false, Hn := 107, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt593 : Nat × Nat × Nat := (2, 64, 0)
def r594 : Rec := { k := 108, l := 4, Ln := 107, Ld := 4, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -53, J := 2 }
def rt594 : Nat × Nat × Nat := (1, 52, 0)
def r595 : Rec := { k := 108, l := 4, Ln := 59, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt595 : Nat × Nat × Nat := (1, 57, 0)
def r596 : Rec := { k := 108, l := 4, Ln := 31, Ld := 1, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 64, J := -2 }
def rt596 : Nat × Nat × Nat := (2, 42, 1)
def r597 : Rec := { k := 108, l := 4, Ln := 32, Ld := 1, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 66, J := -2 }
def rt597 : Nat × Nat × Nat := (2, 40, 1)
def r598 : Rec := { k := 108, l := 4, Ln := 33, Ld := 1, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 67, J := -2 }
def rt598 : Nat × Nat × Nat := (2, 39, 1)
def r599 : Rec := { k := 108, l := 4, Ln := 67, Ld := 2, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 68, J := -2 }
def rt599 : Nat × Nat × Nat := (2, 38, 1)
def r600 : Rec := { k := 108, l := 4, Ln := 34, Ld := 1, op := false, Hn := 36, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt600 : Nat × Nat × Nat := (2, 64, 0)
def r601 : Rec := { k := 109, l := 4, Ln := 27, Ld := 1, op := false, Hn := 59, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 2 }
def rt601 : Nat × Nat × Nat := (1, 52, 0)
def r602 : Rec := { k := 109, l := 4, Ln := 59, Ld := 2, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -58, J := 2 }
def rt602 : Nat × Nat × Nat := (1, 57, 0)
def r603 : Rec := { k := 109, l := 4, Ln := 31, Ld := 1, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -61, J := 2 }
def rt603 : Nat × Nat × Nat := (1, 60, 0)
def r604 : Rec := { k := 109, l := 4, Ln := 32, Ld := 1, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 66, J := -2 }
def rt604 : Nat × Nat × Nat := (2, 41, 1)
def r605 : Rec := { k := 109, l := 4, Ln := 33, Ld := 1, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 67, J := -2 }
def rt605 : Nat × Nat × Nat := (2, 40, 1)
def r606 : Rec := { k := 109, l := 4, Ln := 67, Ld := 2, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 68, J := -2 }
def rt606 : Nat × Nat × Nat := (2, 39, 1)
def r607 : Rec := { k := 109, l := 4, Ln := 34, Ld := 1, op := false, Hn := 109, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt607 : Nat × Nat × Nat := (2, 64, 0)
def r608 : Rec := { k := 110, l := 4, Ln := 109, Ld := 4, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -54, J := 2 }
def rt608 : Nat × Nat × Nat := (1, 53, 0)
def r609 : Rec := { k := 110, l := 4, Ln := 30, Ld := 1, op := false, Hn := 63, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -59, J := 2 }
def rt609 : Nat × Nat × Nat := (1, 58, 0)
def r610 : Rec := { k := 110, l := 4, Ln := 63, Ld := 2, op := false, Hn := 65, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -62, J := 2 }
def rt610 : Nat × Nat × Nat := (1, 61, 0)
def r611 : Rec := { k := 110, l := 4, Ln := 65, Ld := 2, op := false, Hn := 133, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -64, J := 2 }
def rt611 : Nat × Nat × Nat := (1, 63, 0)
def r612 : Rec := { k := 110, l := 4, Ln := 133, Ld := 4, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt612 : Nat × Nat × Nat := (1, 65, 0)
def r613 : Rec := { k := 110, l := 4, Ln := 34, Ld := 1, op := false, Hn := 69, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 69, J := -2 }
def rt613 : Nat × Nat × Nat := (2, 39, 1)
def r614 : Rec := { k := 110, l := 4, Ln := 69, Ld := 2, op := false, Hn := 139, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 139, J := -4 }
def rt614 : Nat × Nat × Nat := (3, 78, 0)
def r615 : Rec := { k := 110, l := 4, Ln := 139, Ld := 4, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 70, J := -2 }
def rt615 : Nat × Nat × Nat := (2, 38, 1)
def r616 : Rec := { k := 110, l := 4, Ln := 35, Ld := 1, op := false, Hn := 110, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -68, J := 2 }
def rt616 : Nat × Nat × Nat := (2, 66, 0)
def r617 : Rec := { k := 111, l := 4, Ln := 55, Ld := 2, op := false, Hn := 30, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -54, J := 2 }
def rt617 : Nat × Nat × Nat := (1, 53, 0)
def r618 : Rec := { k := 111, l := 4, Ln := 30, Ld := 1, op := false, Hn := 95, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -59, J := 2 }
def rt618 : Nat × Nat × Nat := (1, 58, 0)
def r619 : Rec := { k := 111, l := 4, Ln := 95, Ld := 3, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -63, J := 2 }
def rt619 : Nat × Nat × Nat := (1, 62, 0)
def r620 : Rec := { k := 111, l := 4, Ln := 33, Ld := 1, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 68, J := -2 }
def rt620 : Nat × Nat × Nat := (2, 41, 1)
def r621 : Rec := { k := 111, l := 4, Ln := 34, Ld := 1, op := false, Hn := 69, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 69, J := -2 }
def rt621 : Nat × Nat × Nat := (2, 40, 1)
def r622 : Rec := { k := 111, l := 4, Ln := 69, Ld := 2, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 70, J := -2 }
def rt622 : Nat × Nat × Nat := (2, 39, 1)
def r623 : Rec := { k := 111, l := 4, Ln := 35, Ld := 1, op := false, Hn := 37, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -68, J := 2 }
def rt623 : Nat × Nat × Nat := (2, 66, 0)
def r624 : Rec := { k := 112, l := 4, Ln := 111, Ld := 4, op := false, Hn := 61, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -55, J := 2 }
def rt624 : Nat × Nat × Nat := (1, 54, 0)
def r625 : Rec := { k := 112, l := 4, Ln := 61, Ld := 2, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt625 : Nat × Nat × Nat := (1, 59, 0)
def r626 : Rec := { k := 112, l := 4, Ln := 32, Ld := 1, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 66, J := -2 }
def rt626 : Nat × Nat × Nat := (2, 44, 1)
def r627 : Rec := { k := 112, l := 4, Ln := 33, Ld := 1, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 68, J := -2 }
def rt627 : Nat × Nat × Nat := (2, 42, 1)
def r628 : Rec := { k := 112, l := 4, Ln := 34, Ld := 1, op := false, Hn := 69, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 69, J := -2 }
def rt628 : Nat × Nat × Nat := (2, 41, 1)
def r629 : Rec := { k := 112, l := 4, Ln := 69, Ld := 2, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 70, J := -2 }
def rt629 : Nat × Nat × Nat := (2, 40, 1)
def r630 : Rec := { k := 112, l := 4, Ln := 35, Ld := 1, op := false, Hn := 112, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -68, J := 2 }
def rt630 : Nat × Nat × Nat := (2, 66, 0)
def r631 : Rec := { k := 113, l := 4, Ln := 28, Ld := 1, op := false, Hn := 92, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -55, J := 2 }
def rt631 : Nat × Nat × Nat := (1, 54, 0)
def r632 : Rec := { k := 113, l := 4, Ln := 92, Ld := 3, op := false, Hn := 65, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -61, J := 2 }
def rt632 : Nat × Nat × Nat := (1, 60, 0)
def r633 : Rec := { k := 113, l := 4, Ln := 65, Ld := 2, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -64, J := 2 }
def rt633 : Nat × Nat × Nat := (1, 63, 0)
def r634 : Rec := { k := 113, l := 4, Ln := 67, Ld := 2, op := false, Hn := 137, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -66, J := 2 }
def rt634 : Nat × Nat × Nat := (1, 65, 0)
def r635 : Rec := { k := 113, l := 4, Ln := 137, Ld := 4, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -68, J := 2 }
def rt635 : Nat × Nat × Nat := (1, 67, 0)
def r636 : Rec := { k := 113, l := 4, Ln := 35, Ld := 1, op := false, Hn := 71, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 71, J := -2 }
def rt636 : Nat × Nat × Nat := (2, 40, 1)
def r637 : Rec := { k := 113, l := 4, Ln := 71, Ld := 2, op := false, Hn := 143, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 143, J := -4 }
def rt637 : Nat × Nat × Nat := (3, 80, 0)
def r638 : Rec := { k := 113, l := 4, Ln := 143, Ld := 4, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -71, J := 2 }
def rt638 : Nat × Nat × Nat := (1, 70, 0)
def r639 : Rec := { k := 113, l := 4, Ln := 36, Ld := 1, op := false, Hn := 113, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -70, J := 2 }
def rt639 : Nat × Nat × Nat := (2, 68, 0)
def r640 : Rec := { k := 114, l := 4, Ln := 113, Ld := 4, op := false, Hn := 31, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -56, J := 2 }
def rt640 : Nat × Nat × Nat := (1, 55, 0)
def r641 : Rec := { k := 114, l := 4, Ln := 31, Ld := 1, op := false, Hn := 98, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -61, J := 2 }
def rt641 : Nat × Nat × Nat := (1, 60, 0)
def r642 : Rec := { k := 114, l := 4, Ln := 98, Ld := 3, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -65, J := 2 }
def rt642 : Nat × Nat × Nat := (1, 64, 0)
def r643 : Rec := { k := 114, l := 4, Ln := 34, Ld := 1, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 70, J := -2 }
def rt643 : Nat × Nat × Nat := (2, 42, 1)
def r644 : Rec := { k := 114, l := 4, Ln := 35, Ld := 1, op := false, Hn := 71, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 71, J := -2 }
def rt644 : Nat × Nat × Nat := (2, 41, 1)
def r645 : Rec := { k := 114, l := 4, Ln := 71, Ld := 2, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 72, J := -2 }
def rt645 : Nat × Nat × Nat := (2, 40, 1)
def r646 : Rec := { k := 114, l := 4, Ln := 36, Ld := 1, op := false, Hn := 38, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -70, J := 2 }
def rt646 : Nat × Nat × Nat := (2, 68, 0)
def r647 : Rec := { k := 115, l := 4, Ln := 57, Ld := 2, op := false, Hn := 125, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -56, J := 2 }
def rt647 : Nat × Nat × Nat := (1, 55, 0)
def r648 : Rec := { k := 115, l := 4, Ln := 125, Ld := 4, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -62, J := 2 }
def rt648 : Nat × Nat × Nat := (1, 61, 0)
def r649 : Rec := { k := 115, l := 4, Ln := 33, Ld := 1, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -65, J := 2 }
def rt649 : Nat × Nat × Nat := (1, 64, 0)
def r650 : Rec := { k := 115, l := 4, Ln := 34, Ld := 1, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 70, J := -2 }
def rt650 : Nat × Nat × Nat := (2, 43, 1)
def r651 : Rec := { k := 115, l := 4, Ln := 35, Ld := 1, op := false, Hn := 71, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 71, J := -2 }
def rt651 : Nat × Nat × Nat := (2, 42, 1)
def r652 : Rec := { k := 115, l := 4, Ln := 71, Ld := 2, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 72, J := -2 }
def rt652 : Nat × Nat × Nat := (2, 41, 1)
def r653 : Rec := { k := 115, l := 4, Ln := 36, Ld := 1, op := false, Hn := 115, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -70, J := 2 }
def rt653 : Nat × Nat × Nat := (2, 68, 0)
def r654 : Rec := { k := 116, l := 4, Ln := 115, Ld := 4, op := false, Hn := 95, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -57, J := 2 }
def rt654 : Nat × Nat × Nat := (1, 56, 0)
def r655 : Rec := { k := 116, l := 4, Ln := 95, Ld := 3, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -63, J := 2 }
def rt655 : Nat × Nat × Nat := (1, 62, 0)
def r656 : Rec := { k := 116, l := 4, Ln := 67, Ld := 2, op := false, Hn := 69, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt656 : Nat × Nat × Nat := (1, 65, 0)
def r657 : Rec := { k := 116, l := 4, Ln := 69, Ld := 2, op := false, Hn := 141, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -68, J := 2 }
def rt657 : Nat × Nat × Nat := (1, 67, 0)
def r658 : Rec := { k := 116, l := 4, Ln := 141, Ld := 4, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -70, J := 2 }
def rt658 : Nat × Nat × Nat := (1, 69, 0)
def r659 : Rec := { k := 116, l := 4, Ln := 36, Ld := 1, op := false, Hn := 73, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 73, J := -2 }
def rt659 : Nat × Nat × Nat := (2, 41, 1)
def r660 : Rec := { k := 116, l := 4, Ln := 73, Ld := 2, op := false, Hn := 147, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 147, J := -4 }
def rt660 : Nat × Nat × Nat := (3, 82, 0)
def r661 : Rec := { k := 116, l := 4, Ln := 147, Ld := 4, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 74, J := -2 }
def rt661 : Nat × Nat × Nat := (2, 40, 1)
def r662 : Rec := { k := 116, l := 4, Ln := 37, Ld := 1, op := false, Hn := 116, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -72, J := 2 }
def rt662 : Nat × Nat × Nat := (2, 70, 0)
def r663 : Rec := { k := 117, l := 4, Ln := 29, Ld := 1, op := false, Hn := 127, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -57, J := 2 }
def rt663 : Nat × Nat × Nat := (1, 56, 0)
def r664 : Rec := { k := 117, l := 4, Ln := 127, Ld := 4, op := false, Hn := 101, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -63, J := 2 }
def rt664 : Nat × Nat × Nat := (1, 62, 0)
def r665 : Rec := { k := 117, l := 4, Ln := 101, Ld := 3, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -67, J := 2 }
def rt665 : Nat × Nat × Nat := (1, 66, 0)
def r666 : Rec := { k := 117, l := 4, Ln := 35, Ld := 1, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 72, J := -2 }
def rt666 : Nat × Nat × Nat := (2, 43, 1)
def r667 : Rec := { k := 117, l := 4, Ln := 36, Ld := 1, op := false, Hn := 73, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 73, J := -2 }
def rt667 : Nat × Nat × Nat := (2, 42, 1)
def r668 : Rec := { k := 117, l := 4, Ln := 73, Ld := 2, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 74, J := -2 }
def rt668 : Nat × Nat × Nat := (2, 41, 1)
def r669 : Rec := { k := 117, l := 4, Ln := 37, Ld := 1, op := false, Hn := 39, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -72, J := 2 }
def rt669 : Nat × Nat × Nat := (2, 70, 0)
def r670 : Rec := { k := 118, l := 4, Ln := 117, Ld := 4, op := false, Hn := 32, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -58, J := 2 }
def rt670 : Nat × Nat × Nat := (1, 57, 0)
def r671 : Rec := { k := 118, l := 4, Ln := 32, Ld := 1, op := false, Hn := 135, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -63, J := 2 }
def rt671 : Nat × Nat × Nat := (1, 62, 0)
def r672 : Rec := { k := 118, l := 4, Ln := 135, Ld := 4, op := false, Hn := 35, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -67, J := 2 }
def rt672 : Nat × Nat × Nat := (1, 66, 0)
def r673 : Rec := { k := 118, l := 4, Ln := 35, Ld := 1, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 72, J := -2 }
def rt673 : Nat × Nat × Nat := (2, 44, 1)
def r674 : Rec := { k := 118, l := 4, Ln := 36, Ld := 1, op := false, Hn := 73, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 73, J := -2 }
def rt674 : Nat × Nat × Nat := (2, 43, 1)
def r675 : Rec := { k := 118, l := 4, Ln := 73, Ld := 2, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 74, J := -2 }
def rt675 : Nat × Nat × Nat := (2, 42, 1)
def r676 : Rec := { k := 118, l := 4, Ln := 37, Ld := 1, op := false, Hn := 118, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -72, J := 2 }
def rt676 : Nat × Nat × Nat := (2, 70, 0)
def r677 : Rec := { k := 119, l := 4, Ln := 59, Ld := 2, op := false, Hn := 97, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -58, J := 2 }
def rt677 : Nat × Nat × Nat := (1, 57, 0)
def r678 : Rec := { k := 119, l := 4, Ln := 97, Ld := 3, op := false, Hn := 137, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -64, J := 2 }
def rt678 : Nat × Nat × Nat := (1, 63, 0)
def r679 : Rec := { k := 119, l := 4, Ln := 137, Ld := 4, op := false, Hn := 71, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -68, J := 2 }
def rt679 : Nat × Nat × Nat := (1, 67, 0)
def r680 : Rec := { k := 119, l := 4, Ln := 71, Ld := 2, op := false, Hn := 145, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -70, J := 2 }
def rt680 : Nat × Nat × Nat := (1, 69, 0)
def r681 : Rec := { k := 119, l := 4, Ln := 145, Ld := 4, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -72, J := 2 }
def rt681 : Nat × Nat × Nat := (1, 71, 0)
def r682 : Rec := { k := 119, l := 4, Ln := 37, Ld := 1, op := false, Hn := 75, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 75, J := -2 }
def rt682 : Nat × Nat × Nat := (2, 42, 1)
def r683 : Rec := { k := 119, l := 4, Ln := 75, Ld := 2, op := false, Hn := 151, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 151, J := -4 }
def rt683 : Nat × Nat × Nat := (3, 84, 0)
def r684 : Rec := { k := 119, l := 4, Ln := 151, Ld := 4, op := false, Hn := 38, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -75, J := 2 }
def rt684 : Nat × Nat × Nat := (1, 74, 0)
def r685 : Rec := { k := 119, l := 4, Ln := 38, Ld := 1, op := false, Hn := 119, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -74, J := 2 }
def rt685 : Nat × Nat × Nat := (2, 72, 0)
def r686 : Rec := { k := 120, l := 4, Ln := 119, Ld := 4, op := false, Hn := 131, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -59, J := 2 }
def rt686 : Nat × Nat × Nat := (1, 58, 0)
def r687 : Rec := { k := 120, l := 4, Ln := 131, Ld := 4, op := false, Hn := 104, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -65, J := 2 }
def rt687 : Nat × Nat × Nat := (1, 64, 0)
def r688 : Rec := { k := 120, l := 4, Ln := 104, Ld := 3, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -69, J := 2 }
def rt688 : Nat × Nat × Nat := (1, 68, 0)
def r689 : Rec := { k := 120, l := 4, Ln := 36, Ld := 1, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 74, J := -2 }
def rt689 : Nat × Nat × Nat := (2, 44, 1)
def r690 : Rec := { k := 120, l := 4, Ln := 37, Ld := 1, op := false, Hn := 75, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 75, J := -2 }
def rt690 : Nat × Nat × Nat := (2, 43, 1)
def r691 : Rec := { k := 120, l := 4, Ln := 75, Ld := 2, op := false, Hn := 38, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 76, J := -2 }
def rt691 : Nat × Nat × Nat := (2, 42, 1)
def r692 : Rec := { k := 120, l := 4, Ln := 38, Ld := 1, op := false, Hn := 40, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -74, J := 2 }
def rt692 : Nat × Nat × Nat := (2, 72, 0)
def r693 : Rec := { k := 121, l := 4, Ln := 30, Ld := 1, op := false, Hn := 33, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -59, J := 2 }
def rt693 : Nat × Nat × Nat := (1, 58, 0)
def r694 : Rec := { k := 121, l := 4, Ln := 33, Ld := 1, op := false, Hn := 139, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -65, J := 2 }
def rt694 : Nat × Nat × Nat := (1, 64, 0)
def r695 : Rec := { k := 121, l := 4, Ln := 139, Ld := 4, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -69, J := 2 }
def rt695 : Nat × Nat × Nat := (1, 68, 0)
def r696 : Rec := { k := 121, l := 4, Ln := 36, Ld := 1, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 74, J := -2 }
def rt696 : Nat × Nat × Nat := (2, 45, 1)
def r697 : Rec := { k := 121, l := 4, Ln := 37, Ld := 1, op := false, Hn := 75, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 75, J := -2 }
def rt697 : Nat × Nat × Nat := (2, 44, 1)
def r698 : Rec := { k := 121, l := 4, Ln := 75, Ld := 2, op := false, Hn := 38, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 76, J := -2 }
def rt698 : Nat × Nat × Nat := (2, 43, 1)
def r699 : Rec := { k := 121, l := 4, Ln := 38, Ld := 1, op := false, Hn := 121, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -74, J := 2 }
def rt699 : Nat × Nat × Nat := (2, 72, 0)
def r700 : Rec := { k := 122, l := 4, Ln := 121, Ld := 4, op := false, Hn := 133, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -60, J := 2 }
def rt700 : Nat × Nat × Nat := (1, 59, 0)
def r701 : Rec := { k := 122, l := 4, Ln := 133, Ld := 4, op := false, Hn := 141, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -66, J := 2 }
def rt701 : Nat × Nat × Nat := (1, 65, 0)
def r702 : Rec := { k := 122, l := 4, Ln := 141, Ld := 4, op := false, Hn := 73, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -70, J := 2 }
def rt702 : Nat × Nat × Nat := (1, 69, 0)
def r703 : Rec := { k := 122, l := 4, Ln := 73, Ld := 2, op := false, Hn := 149, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -72, J := 2 }
def rt703 : Nat × Nat × Nat := (1, 71, 0)
def r704 : Rec := { k := 122, l := 4, Ln := 149, Ld := 4, op := false, Hn := 38, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -74, J := 2 }
def rt704 : Nat × Nat × Nat := (1, 73, 0)
def r705 : Rec := { k := 122, l := 4, Ln := 38, Ld := 1, op := false, Hn := 77, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 77, J := -2 }
def rt705 : Nat × Nat × Nat := (2, 43, 1)
def r706 : Rec := { k := 122, l := 4, Ln := 77, Ld := 2, op := false, Hn := 155, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 155, J := -4 }
def rt706 : Nat × Nat × Nat := (3, 86, 0)
def r707 : Rec := { k := 122, l := 4, Ln := 155, Ld := 4, op := false, Hn := 39, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 78, J := -2 }
def rt707 : Nat × Nat × Nat := (2, 42, 1)
def r708 : Rec := { k := 122, l := 4, Ln := 39, Ld := 1, op := false, Hn := 122, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -76, J := 2 }
def rt708 : Nat × Nat × Nat := (2, 74, 0)
def r709 : Rec := { k := 123, l := 4, Ln := 61, Ld := 2, op := false, Hn := 67, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -60, J := 2 }
def rt709 : Nat × Nat × Nat := (1, 59, 0)
def r710 : Rec := { k := 123, l := 4, Ln := 67, Ld := 2, op := false, Hn := 106, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -66, J := 2 }
def rt710 : Nat × Nat × Nat := (1, 65, 0)
def r711 : Rec := { k := 123, l := 4, Ln := 106, Ld := 3, op := false, Hn := 110, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -70, J := 2 }
def rt711 : Nat × Nat × Nat := (1, 69, 0)
def r712 : Rec := { k := 123, l := 4, Ln := 110, Ld := 3, op := false, Hn := 113, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -73, J := 2 }
def rt712 : Nat × Nat × Nat := (1, 72, 0)
def r713 : Rec := { k := 123, l := 4, Ln := 113, Ld := 3, op := false, Hn := 115, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -75, J := 2 }
def rt713 : Nat × Nat × Nat := (1, 74, 0)
def r714 : Rec := { k := 123, l := 4, Ln := 115, Ld := 3, op := false, Hn := 116, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -153, J := 4 }
def rt714 : Nat × Nat × Nat := (0, 30, 1)
def r715 : Rec := { k := 123, l := 4, Ln := 116, Ld := 3, op := false, Hn := 39, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -77, J := 2 }
def rt715 : Nat × Nat × Nat := (1, 76, 0)
def r716 : Rec := { k := 123, l := 4, Ln := 39, Ld := 1, op := false, Hn := 41, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -76, J := 2 }
def rt716 : Nat × Nat × Nat := (2, 74, 0)
def r717 : Rec := { k := 124, l := 4, Ln := 123, Ld := 4, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -61, J := 2 }
def rt717 : Nat × Nat × Nat := (1, 60, 0)
def r718 : Rec := { k := 124, l := 4, Ln := 34, Ld := 1, op := false, Hn := 143, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -67, J := 2 }
def rt718 : Nat × Nat × Nat := (1, 66, 0)
def r719 : Rec := { k := 124, l := 4, Ln := 143, Ld := 4, op := false, Hn := 37, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -71, J := 2 }
def rt719 : Nat × Nat × Nat := (1, 70, 0)
def r720 : Rec := { k := 124, l := 4, Ln := 37, Ld := 1, op := false, Hn := 38, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 76, J := -2 }
def rt720 : Nat × Nat × Nat := (2, 46, 1)
def r721 : Rec := { k := 124, l := 4, Ln := 38, Ld := 1, op := false, Hn := 77, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 77, J := -2 }
def rt721 : Nat × Nat × Nat := (2, 45, 1)
def r722 : Rec := { k := 124, l := 4, Ln := 77, Ld := 2, op := false, Hn := 39, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 78, J := -2 }
def rt722 : Nat × Nat × Nat := (2, 44, 1)
def r723 : Rec := { k := 124, l := 4, Ln := 39, Ld := 1, op := false, Hn := 124, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -76, J := 2 }
def rt723 : Nat × Nat × Nat := (2, 74, 0)
def r724 : Rec := { k := 125, l := 4, Ln := 31, Ld := 1, op := false, Hn := 34, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -61, J := 2 }
def rt724 : Nat × Nat × Nat := (1, 60, 0)
def r725 : Rec := { k := 125, l := 4, Ln := 34, Ld := 1, op := false, Hn := 36, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -67, J := 2 }
def rt725 : Nat × Nat × Nat := (1, 66, 0)
def r726 : Rec := { k := 125, l := 4, Ln := 36, Ld := 1, op := false, Hn := 149, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -71, J := 2 }
def rt726 : Nat × Nat × Nat := (1, 70, 0)
def r727 : Rec := { k := 125, l := 4, Ln := 149, Ld := 4, op := false, Hn := 153, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -74, J := 2 }
def rt727 : Nat × Nat × Nat := (1, 73, 0)
def r728 : Rec := { k := 125, l := 4, Ln := 153, Ld := 4, op := false, Hn := 39, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -76, J := 2 }
def rt728 : Nat × Nat × Nat := (1, 75, 0)
def r729 : Rec := { k := 125, l := 4, Ln := 39, Ld := 1, op := false, Hn := 79, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 79, J := -2 }
def rt729 : Nat × Nat × Nat := (2, 44, 1)
def r730 : Rec := { k := 125, l := 4, Ln := 79, Ld := 2, op := false, Hn := 159, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 159, J := -4 }
def rt730 : Nat × Nat × Nat := (3, 88, 0)
def r731 : Rec := { k := 125, l := 4, Ln := 159, Ld := 4, op := false, Hn := 40, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -79, J := 2 }
def rt731 : Nat × Nat × Nat := (1, 78, 0)
def r732 : Rec := { k := 125, l := 4, Ln := 40, Ld := 1, op := false, Hn := 125, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -78, J := 2 }
def rt732 : Nat × Nat × Nat := (2, 76, 0)
def r733 : Rec := { k := 126, l := 4, Ln := 125, Ld := 4, op := false, Hn := 103, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -62, J := 2 }
def rt733 : Nat × Nat × Nat := (1, 61, 0)
def r734 : Rec := { k := 126, l := 4, Ln := 103, Ld := 3, op := false, Hn := 109, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -68, J := 2 }
def rt734 : Nat × Nat × Nat := (1, 67, 0)
def r735 : Rec := { k := 126, l := 4, Ln := 109, Ld := 3, op := false, Hn := 113, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -72, J := 2 }
def rt735 : Nat × Nat × Nat := (1, 71, 0)
def r736 : Rec := { k := 126, l := 4, Ln := 113, Ld := 3, op := false, Hn := 116, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -75, J := 2 }
def rt736 : Nat × Nat × Nat := (1, 74, 0)
def r737 : Rec := { k := 126, l := 4, Ln := 116, Ld := 3, op := false, Hn := 118, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -77, J := 2 }
def rt737 : Nat × Nat × Nat := (1, 76, 0)
def r738 : Rec := { k := 126, l := 4, Ln := 118, Ld := 3, op := false, Hn := 119, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -78, J := 2 }
def rt738 : Nat × Nat × Nat := (1, 77, 0)
def r739 : Rec := { k := 126, l := 4, Ln := 119, Ld := 3, op := false, Hn := 40, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 80, J := -2 }
def rt739 : Nat × Nat × Nat := (2, 44, 1)
def r740 : Rec := { k := 126, l := 4, Ln := 40, Ld := 1, op := false, Hn := 42, Hd := 1, w := 4, x := 2, y := 1, u := 0, v := 0, I := -78, J := 2 }
def rt740 : Nat × Nat × Nat := (2, 76, 0)
def r741 : Rec := { k := 127, l := 4, Ln := 63, Ld := 2, op := false, Hn := 69, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -62, J := 2 }
def rt741 : Nat × Nat × Nat := (1, 61, 0)
def r742 : Rec := { k := 127, l := 4, Ln := 69, Ld := 2, op := false, Hn := 73, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -68, J := 2 }
def rt742 : Nat × Nat × Nat := (1, 67, 0)
def r743 : Rec := { k := 127, l := 4, Ln := 73, Ld := 2, op := false, Hn := 151, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -72, J := 2 }
def rt743 : Nat × Nat × Nat := (1, 71, 0)
def r744 : Rec := { k := 127, l := 4, Ln := 151, Ld := 4, op := false, Hn := 155, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -75, J := 2 }
def rt744 : Nat × Nat × Nat := (1, 74, 0)
def r745 : Rec := { k := 127, l := 4, Ln := 155, Ld := 4, op := false, Hn := 79, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -77, J := 2 }
def rt745 : Nat × Nat × Nat := (1, 76, 0)
def r746 : Rec := { k := 127, l := 4, Ln := 79, Ld := 2, op := false, Hn := 40, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 80, J := -2 }
def rt746 : Nat × Nat × Nat := (2, 45, 1)
def r747 : Rec := { k := 127, l := 4, Ln := 40, Ld := 1, op := false, Hn := 127, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := -78, J := 2 }
def rt747 : Nat × Nat × Nat := (2, 76, 0)
def r748 : Rec := { k := 6, l := 5, Ln := 1, Ld := 1, op := true, Hn := 9, Hd := 8, w := 5, x := 1, y := 2, u := 0, v := 0, I := -2, J := 2 }
def rt748 : Nat × Nat × Nat := (1, 1, 4)
def r749 : Rec := { k := 6, l := 5, Ln := 9, Ld := 8, op := false, Hn := 5, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 0, I := -1, J := 1 }
def rt749 : Nat × Nat × Nat := (3, 4, 10)
def r750 : Rec := { k := 6, l := 5, Ln := 5, Ld := 4, op := false, Hn := 3, Hd := 2, w := 7, x := 2, y := 1, u := 1, v := 0, I := -1, J := 1 }
def rt750 : Nat × Nat × Nat := (3, 4, 10)
def r751 : Rec := { k := 7, l := 5, Ln := 6, Ld := 5, op := false, Hn := 4, Hd := 3, w := 5, x := 1, y := 2, u := 0, v := 1, I := -1, J := 1 }
def rt751 : Nat × Nat × Nat := (1, 0, 5)
def r752 : Rec := { k := 7, l := 5, Ln := 4, Ld := 3, op := false, Hn := 7, Hd := 5, w := 5, x := 1, y := 2, u := 0, v := 0, I := 3, J := -2 }
def rt752 : Nat × Nat × Nat := (2, 2, 4)
def r753 : Rec := { k := 7, l := 5, Ln := 7, Ld := 5, op := false, Hn := 10, Hd := 7, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -7 }
def rt753 : Nat × Nat × Nat := (4, 0, 6)
def r754 : Rec := { k := 7, l := 5, Ln := 10, Ld := 7, op := false, Hn := 3, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -4, J := 3 }
def rt754 : Nat × Nat × Nat := (2, 2, 4)
def r755 : Rec := { k := 7, l := 5, Ln := 3, Ld := 2, op := false, Hn := 7, Hd := 4, w := 7, x := 2, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt755 : Nat × Nat × Nat := (3, 2, 12)
def r756 : Rec := { k := 8, l := 5, Ln := 7, Ld := 5, op := false, Hn := 13, Hd := 9, w := 5, x := 2, y := 1, u := 1, v := 0, I := 13, J := -9 }
def rt756 : Nat × Nat × Nat := (5, 6, 4)
def r757 : Rec := { k := 8, l := 5, Ln := 13, Ld := 9, op := false, Hn := 3, Hd := 2, w := 4, x := 1, y := 2, u := 0, v := 0, I := 6, J := -4 }
def rt757 : Nat × Nat × Nat := (2, 0, 2)
def r758 : Rec := { k := 8, l := 5, Ln := 3, Ld := 2, op := false, Hn := 8, Hd := 5, w := 6, x := 2, y := 2, u := 1, v := 0, I := 7, J := -4 }
def rt758 : Nat × Nat × Nat := (4, 5, 2)
def r759 : Rec := { k := 8, l := 5, Ln := 8, Ld := 5, op := false, Hn := 5, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt759 : Nat × Nat × Nat := (3, 3, 4)
def r760 : Rec := { k := 8, l := 5, Ln := 5, Ld := 3, op := false, Hn := 2, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt760 : Nat × Nat × Nat := (3, 3, 4)
def r761 : Rec := { k := 9, l := 5, Ln := 8, Ld := 5, op := false, Hn := 5, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 5, J := -3 }
def rt761 : Nat × Nat × Nat := (2, 2, 2)
def r762 : Rec := { k := 9, l := 5, Ln := 5, Ld := 3, op := false, Hn := 2, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt762 : Nat × Nat × Nat := (3, 4, 4)
def r763 : Rec := { k := 9, l := 5, Ln := 2, Ld := 1, op := false, Hn := 9, Hd := 4, w := 7, x := 2, y := 1, u := 0, v := 0, I := 16, J := -7 }
def rt763 : Nat × Nat × Nat := (5, 6, 10)
def r764 : Rec := { k := 10, l := 5, Ln := 9, Ld := 5, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt764 : Nat × Nat × Nat := (2, 6, 0)
def r765 : Rec := { k := 10, l := 5, Ln := 2, Ld := 1, op := false, Hn := 9, Hd := 4, w := 6, x := 2, y := 2, u := 1, v := 0, I := 5, J := -2 }
def rt765 : Nat × Nat × Nat := (3, 2, 4)
def r766 : Rec := { k := 10, l := 5, Ln := 9, Ld := 4, op := false, Hn := 5, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -2, J := 1 }
def rt766 : Nat × Nat × Nat := (2, 0, 6)
def r767 : Rec := { k := 11, l := 5, Ln := 2, Ld := 1, op := false, Hn := 16, Hd := 7, w := 5, x := 1, y := 2, u := 0, v := 0, I := 5, J := -2 }
def rt767 : Nat × Nat × Nat := (2, 4, 4)
def r768 : Rec := { k := 11, l := 5, Ln := 16, Ld := 7, op := false, Hn := 7, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -3 }
def rt768 : Nat × Nat × Nat := (2, 2, 2)
def r769 : Rec := { k := 11, l := 5, Ln := 7, Ld := 3, op := false, Hn := 11, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -2, J := 1 }
def rt769 : Nat × Nat × Nat := (2, 0, 6)
def r770 : Rec := { k := 12, l := 5, Ln := 11, Ld := 5, op := false, Hn := 7, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -2, J := 1 }
def rt770 : Nat × Nat × Nat := (1, 1, 2)
def r771 : Rec := { k := 12, l := 5, Ln := 7, Ld := 3, op := false, Hn := 3, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -2, J := 1 }
def rt771 : Nat × Nat × Nat := (2, 0, 6)
def r772 : Rec := { k := 13, l := 5, Ln := 12, Ld := 5, op := false, Hn := 5, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -7, J := 3 }
def rt772 : Nat × Nat × Nat := (1, 6, 0)
def r773 : Rec := { k := 13, l := 5, Ln := 5, Ld := 2, op := false, Hn := 3, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -2, J := 1 }
def rt773 : Nat × Nat × Nat := (2, 0, 6)
def r774 : Rec := { k := 13, l := 5, Ln := 3, Ld := 1, op := false, Hn := 13, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -3 }
def rt774 : Nat × Nat × Nat := (3, 0, 6)
def r775 : Rec := { k := 14, l := 5, Ln := 13, Ld := 5, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 3, J := -1 }
def rt775 : Nat × Nat × Nat := (2, 9, 0)
def r776 : Rec := { k := 14, l := 5, Ln := 3, Ld := 1, op := false, Hn := 7, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 4, J := -1 }
def rt776 : Nat × Nat × Nat := (3, 7, 4)
def r777 : Rec := { k := 15, l := 5, Ln := 14, Ld := 5, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 3, J := -1 }
def rt777 : Nat × Nat × Nat := (2, 10, 0)
def r778 : Rec := { k := 15, l := 5, Ln := 3, Ld := 1, op := false, Hn := 15, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := 4, J := -1 }
def rt778 : Nat × Nat × Nat := (3, 8, 4)
def r779 : Rec := { k := 16, l := 5, Ln := 3, Ld := 1, op := false, Hn := 4, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 4, J := -1 }
def rt779 : Nat × Nat × Nat := (3, 9, 4)
def r780 : Rec := { k := 17, l := 5, Ln := 16, Ld := 5, op := false, Hn := 11, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -3, J := 1 }
def rt780 : Nat × Nat × Nat := (1, 2, 2)
def r781 : Rec := { k := 17, l := 5, Ln := 11, Ld := 3, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -3, J := 1 }
def rt781 : Nat × Nat × Nat := (1, 2, 2)
def r782 : Rec := { k := 17, l := 5, Ln := 4, Ld := 1, op := false, Hn := 17, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := 30, J := -7 }
def rt782 : Nat × Nat × Nat := (4, 0, 6)
def r783 : Rec := { k := 18, l := 5, Ln := 17, Ld := 5, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -3, J := 1 }
def rt783 : Nat × Nat × Nat := (1, 2, 2)
def r784 : Rec := { k := 18, l := 5, Ln := 4, Ld := 1, op := false, Hn := 9, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -3 }
def rt784 : Nat × Nat × Nat := (3, 1, 6)
def r785 : Rec := { k := 19, l := 5, Ln := 18, Ld := 5, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 4, J := -1 }
def rt785 : Nat × Nat × Nat := (2, 13, 0)
def r786 : Rec := { k := 19, l := 5, Ln := 4, Ld := 1, op := false, Hn := 19, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt786 : Nat × Nat × Nat := (3, 10, 4)
def r787 : Rec := { k := 20, l := 5, Ln := 19, Ld := 5, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 4, J := -1 }
def rt787 : Nat × Nat × Nat := (2, 14, 0)
def r788 : Rec := { k := 20, l := 5, Ln := 4, Ld := 1, op := false, Hn := 5, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt788 : Nat × Nat × Nat := (3, 11, 4)
def r789 : Rec := { k := 21, l := 5, Ln := 4, Ld := 1, op := false, Hn := 13, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 5, J := -1 }
def rt789 : Nat × Nat × Nat := (2, 14, 0)
def r790 : Rec := { k := 21, l := 5, Ln := 13, Ld := 3, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 5, J := -1 }
def rt790 : Nat × Nat × Nat := (2, 14, 0)
def r791 : Rec := { k := 21, l := 5, Ln := 5, Ld := 1, op := false, Hn := 21, Hd := 4, w := 4, x := 2, y := 1, u := 0, v := 0, I := 16, J := -3 }
def rt791 : Nat × Nat × Nat := (3, 2, 2)
def r792 : Rec := { k := 22, l := 5, Ln := 21, Ld := 5, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -4, J := 1 }
def rt792 : Nat × Nat × Nat := (1, 3, 2)
def r793 : Rec := { k := 22, l := 5, Ln := 5, Ld := 1, op := false, Hn := 16, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 16, J := -3 }
def rt793 : Nat × Nat × Nat := (3, 3, 2)
def r794 : Rec := { k := 22, l := 5, Ln := 16, Ld := 3, op := false, Hn := 11, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt794 : Nat × Nat × Nat := (2, 14, 0)
def r795 : Rec := { k := 23, l := 5, Ln := 22, Ld := 5, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -13, J := 3 }
def rt795 : Nat × Nat × Nat := (1, 12, 0)
def r796 : Rec := { k := 23, l := 5, Ln := 5, Ld := 1, op := false, Hn := 16, Hd := 3, w := 4, x := 2, y := 1, u := 0, v := 0, I := 16, J := -3 }
def rt796 : Nat × Nat × Nat := (3, 4, 2)
def r797 : Rec := { k := 23, l := 5, Ln := 16, Ld := 3, op := false, Hn := 23, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -5, J := 1 }
def rt797 : Nat × Nat × Nat := (1, 4, 2)
def r798 : Rec := { k := 24, l := 5, Ln := 23, Ld := 5, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 5, J := -1 }
def rt798 : Nat × Nat × Nat := (2, 17, 0)
def r799 : Rec := { k := 24, l := 5, Ln := 5, Ld := 1, op := false, Hn := 16, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt799 : Nat × Nat × Nat := (2, 16, 0)
def r800 : Rec := { k := 24, l := 5, Ln := 16, Ld := 3, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt800 : Nat × Nat × Nat := (2, 16, 0)
def r801 : Rec := { k := 25, l := 5, Ln := 24, Ld := 5, op := false, Hn := 21, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -14, J := 3 }
def rt801 : Nat × Nat × Nat := (1, 13, 0)
def r802 : Rec := { k := 25, l := 5, Ln := 21, Ld := 4, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -5, J := 1 }
def rt802 : Nat × Nat × Nat := (1, 4, 2)
def r803 : Rec := { k := 25, l := 5, Ln := 6, Ld := 1, op := false, Hn := 25, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 19, J := -3 }
def rt803 : Nat × Nat × Nat := (2, 4, 2)
def r804 : Rec := { k := 26, l := 5, Ln := 5, Ld := 1, op := false, Hn := 17, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt804 : Nat × Nat × Nat := (2, 18, 0)
def r805 : Rec := { k := 26, l := 5, Ln := 17, Ld := 3, op := false, Hn := 25, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -5, J := 1 }
def rt805 : Nat × Nat × Nat := (1, 4, 2)
def r806 : Rec := { k := 26, l := 5, Ln := 25, Ld := 4, op := false, Hn := 13, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt806 : Nat × Nat × Nat := (1, 5, 2)
def r807 : Rec := { k := 27, l := 5, Ln := 26, Ld := 5, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -5, J := 1 }
def rt807 : Nat × Nat × Nat := (1, 4, 2)
def r808 : Rec := { k := 27, l := 5, Ln := 6, Ld := 1, op := false, Hn := 20, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -1 }
def rt808 : Nat × Nat × Nat := (2, 18, 0)
def r809 : Rec := { k := 27, l := 5, Ln := 20, Ld := 3, op := false, Hn := 27, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -1 }
def rt809 : Nat × Nat × Nat := (2, 18, 0)
def r810 : Rec := { k := 28, l := 5, Ln := 27, Ld := 5, op := false, Hn := 19, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -5, J := 1 }
def rt810 : Nat × Nat × Nat := (1, 4, 2)
def r811 : Rec := { k := 28, l := 5, Ln := 19, Ld := 3, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt811 : Nat × Nat × Nat := (1, 5, 2)
def r812 : Rec := { k := 29, l := 5, Ln := 28, Ld := 5, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -39, J := 7 }
def rt812 : Nat × Nat × Nat := (0, 10, 0)
def r813 : Rec := { k := 29, l := 5, Ln := 6, Ld := 1, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -1 }
def rt813 : Nat × Nat × Nat := (2, 20, 0)
def r814 : Rec := { k := 29, l := 5, Ln := 7, Ld := 1, op := false, Hn := 29, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 22, J := -3 }
def rt814 : Nat × Nat × Nat := (2, 5, 2)
def r815 : Rec := { k := 30, l := 5, Ln := 29, Ld := 5, op := false, Hn := 13, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -17, J := 3 }
def rt815 : Nat × Nat × Nat := (1, 16, 0)
def r816 : Rec := { k := 30, l := 5, Ln := 13, Ld := 2, op := false, Hn := 22, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt816 : Nat × Nat × Nat := (1, 5, 2)
def r817 : Rec := { k := 30, l := 5, Ln := 22, Ld := 3, op := false, Hn := 15, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt817 : Nat × Nat × Nat := (2, 20, 0)
def r818 : Rec := { k := 31, l := 5, Ln := 6, Ld := 1, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -1 }
def rt818 : Nat × Nat × Nat := (2, 22, 0)
def r819 : Rec := { k := 31, l := 5, Ln := 7, Ld := 1, op := false, Hn := 31, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 8, J := -1 }
def rt819 : Nat × Nat × Nat := (2, 21, 0)
def r820 : Rec := { k := 32, l := 5, Ln := 31, Ld := 5, op := false, Hn := 22, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt820 : Nat × Nat × Nat := (1, 5, 2)
def r821 : Rec := { k := 32, l := 5, Ln := 22, Ld := 3, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt821 : Nat × Nat × Nat := (2, 22, 0)
def r822 : Rec := { k := 33, l := 5, Ln := 32, Ld := 5, op := false, Hn := 15, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -6, J := 1 }
def rt822 : Nat × Nat × Nat := (1, 5, 2)
def r823 : Rec := { k := 33, l := 5, Ln := 15, Ld := 2, op := false, Hn := 33, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -7, J := 1 }
def rt823 : Nat × Nat × Nat := (1, 6, 2)
def r824 : Rec := { k := 34, l := 5, Ln := 33, Ld := 5, op := false, Hn := 7, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -46, J := 7 }
def rt824 : Nat × Nat × Nat := (0, 12, 0)
def r825 : Rec := { k := 34, l := 5, Ln := 7, Ld := 1, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt825 : Nat × Nat × Nat := (2, 24, 0)
def r826 : Rec := { k := 34, l := 5, Ln := 8, Ld := 1, op := false, Hn := 17, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 26, J := -3 }
def rt826 : Nat × Nat × Nat := (2, 6, 2)
def r827 : Rec := { k := 35, l := 5, Ln := 34, Ld := 5, op := false, Hn := 38, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -20, J := 3 }
def rt827 : Nat × Nat × Nat := (1, 19, 0)
def r828 : Rec := { k := 35, l := 5, Ln := 38, Ld := 5, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -53, J := 7 }
def rt828 : Nat × Nat × Nat := (0, 18, 0)
def r829 : Rec := { k := 35, l := 5, Ln := 8, Ld := 1, op := false, Hn := 35, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 9, J := -1 }
def rt829 : Nat × Nat × Nat := (2, 24, 0)
def r830 : Rec := { k := 36, l := 5, Ln := 7, Ld := 1, op := false, Hn := 8, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt830 : Nat × Nat × Nat := (2, 26, 0)
def r831 : Rec := { k := 36, l := 5, Ln := 8, Ld := 1, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 9, J := -1 }
def rt831 : Nat × Nat × Nat := (2, 25, 0)
def r832 : Rec := { k := 37, l := 5, Ln := 36, Ld := 5, op := false, Hn := 26, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -7, J := 1 }
def rt832 : Nat × Nat × Nat := (1, 6, 2)
def r833 : Rec := { k := 37, l := 5, Ln := 26, Ld := 3, op := false, Hn := 37, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -43, J := 5 }
def rt833 : Nat × Nat × Nat := (0, 6, 2)
def r834 : Rec := { k := 38, l := 5, Ln := 37, Ld := 5, op := false, Hn := 9, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -7, J := 1 }
def rt834 : Nat × Nat × Nat := (1, 6, 2)
def r835 : Rec := { k := 38, l := 5, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt835 : Nat × Nat × Nat := (2, 26, 0)
def r836 : Rec := { k := 39, l := 5, Ln := 38, Ld := 5, op := false, Hn := 33, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 1, I := -15, J := 2 }
def rt836 : Nat × Nat × Nat := (1, 14, 1)
def r837 : Rec := { k := 39, l := 5, Ln := 33, Ld := 4, op := false, Hn := 29, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -8, J := 1 }
def rt837 : Nat × Nat × Nat := (1, 7, 2)
def r838 : Rec := { k := 39, l := 5, Ln := 29, Ld := 3, op := false, Hn := 39, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 49, J := -5 }
def rt838 : Nat × Nat × Nat := (3, 26, 0)
def r839 : Rec := { k := 40, l := 5, Ln := 39, Ld := 5, op := false, Hn := 44, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -23, J := 3 }
def rt839 : Nat × Nat × Nat := (1, 22, 0)
def r840 : Rec := { k := 40, l := 5, Ln := 44, Ld := 5, op := false, Hn := 39, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -26, J := 3 }
def rt840 : Nat × Nat × Nat := (1, 25, 0)
def r841 : Rec := { k := 40, l := 5, Ln := 39, Ld := 4, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt841 : Nat × Nat × Nat := (2, 28, 0)
def r842 : Rec := { k := 41, l := 5, Ln := 8, Ld := 1, op := false, Hn := 28, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := 10, J := -1 }
def rt842 : Nat × Nat × Nat := (2, 29, 0)
def r843 : Rec := { k := 41, l := 5, Ln := 28, Ld := 3, op := false, Hn := 41, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -9, J := 1 }
def rt843 : Nat × Nat × Nat := (1, 8, 2)
def r844 : Rec := { k := 42, l := 5, Ln := 41, Ld := 5, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt844 : Nat × Nat × Nat := (1, 7, 2)
def r845 : Rec := { k := 42, l := 5, Ln := 10, Ld := 1, op := false, Hn := 21, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 32, J := -3 }
def rt845 : Nat × Nat × Nat := (2, 8, 2)
def r846 : Rec := { k := 43, l := 5, Ln := 42, Ld := 5, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -8, J := 1 }
def rt846 : Nat × Nat × Nat := (1, 7, 2)
def r847 : Rec := { k := 43, l := 5, Ln := 10, Ld := 1, op := false, Hn := 43, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 11, J := -1 }
def rt847 : Nat × Nat × Nat := (2, 30, 0)
def r848 : Rec := { k := 44, l := 5, Ln := 43, Ld := 5, op := false, Hn := 28, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 1, I := -17, J := 2 }
def rt848 : Nat × Nat × Nat := (1, 16, 1)
def r849 : Rec := { k := 44, l := 5, Ln := 28, Ld := 3, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt849 : Nat × Nat × Nat := (1, 8, 2)
def r850 : Rec := { k := 45, l := 5, Ln := 44, Ld := 5, op := false, Hn := 10, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -26, J := 3 }
def rt850 : Nat × Nat × Nat := (1, 25, 0)
def r851 : Rec := { k := 45, l := 5, Ln := 10, Ld := 1, op := false, Hn := 45, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -9, J := 1 }
def rt851 : Nat × Nat × Nat := (1, 8, 2)
def r852 : Rec := { k := 46, l := 5, Ln := 9, Ld := 1, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 11, J := -1 }
def rt852 : Nat × Nat × Nat := (2, 33, 0)
def r853 : Rec := { k := 46, l := 5, Ln := 11, Ld := 1, op := false, Hn := 23, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt853 : Nat × Nat × Nat := (2, 32, 0)
def r854 : Rec := { k := 47, l := 5, Ln := 46, Ld := 5, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -9, J := 1 }
def rt854 : Nat × Nat × Nat := (1, 8, 2)
def r855 : Rec := { k := 47, l := 5, Ln := 11, Ld := 1, op := false, Hn := 47, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 13, J := -1 }
def rt855 : Nat × Nat × Nat := (2, 32, 0)
def r856 : Rec := { k := 48, l := 5, Ln := 47, Ld := 5, op := false, Hn := 34, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt856 : Nat × Nat × Nat := (1, 8, 2)
def r857 : Rec := { k := 48, l := 5, Ln := 34, Ld := 3, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt857 : Nat × Nat × Nat := (2, 34, 0)
def r858 : Rec := { k := 49, l := 5, Ln := 48, Ld := 5, op := false, Hn := 21, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 1, I := -19, J := 2 }
def rt858 : Nat × Nat × Nat := (1, 18, 1)
def r859 : Rec := { k := 49, l := 5, Ln := 21, Ld := 2, op := false, Hn := 49, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -10, J := 1 }
def rt859 : Nat × Nat × Nat := (1, 9, 2)
def r860 : Rec := { k := 50, l := 5, Ln := 49, Ld := 5, op := false, Hn := 11, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -29, J := 3 }
def rt860 : Nat × Nat × Nat := (1, 28, 0)
def r861 : Rec := { k := 50, l := 5, Ln := 11, Ld := 1, op := false, Hn := 25, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt861 : Nat × Nat × Nat := (1, 9, 2)
def r862 : Rec := { k := 51, l := 5, Ln := 10, Ld := 1, op := false, Hn := 12, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 12, J := -1 }
def rt862 : Nat × Nat × Nat := (2, 37, 0)
def r863 : Rec := { k := 51, l := 5, Ln := 12, Ld := 1, op := false, Hn := 51, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 13, J := -1 }
def rt863 : Nat × Nat × Nat := (2, 36, 0)
def r864 : Rec := { k := 52, l := 5, Ln := 51, Ld := 5, op := false, Hn := 37, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt864 : Nat × Nat × Nat := (1, 9, 2)
def r865 : Rec := { k := 52, l := 5, Ln := 37, Ld := 3, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt865 : Nat × Nat × Nat := (1, 11, 2)
def r866 : Rec := { k := 53, l := 5, Ln := 52, Ld := 5, op := false, Hn := 25, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -10, J := 1 }
def rt866 : Nat × Nat × Nat := (1, 9, 2)
def r867 : Rec := { k := 53, l := 5, Ln := 25, Ld := 2, op := false, Hn := 53, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := -37, J := 3 }
def rt867 : Nat × Nat × Nat := (1, 36, 0)
def r868 : Rec := { k := 54, l := 5, Ln := 53, Ld := 5, op := false, Hn := 23, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 1, I := -21, J := 2 }
def rt868 : Nat × Nat × Nat := (1, 20, 1)
def r869 : Rec := { k := 54, l := 5, Ln := 23, Ld := 2, op := false, Hn := 27, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt869 : Nat × Nat × Nat := (1, 10, 2)
def r870 : Rec := { k := 55, l := 5, Ln := 54, Ld := 5, op := false, Hn := 49, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -32, J := 3 }
def rt870 : Nat × Nat × Nat := (1, 31, 0)
def r871 : Rec := { k := 55, l := 5, Ln := 49, Ld := 4, op := false, Hn := 55, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -12, J := 1 }
def rt871 : Nat × Nat × Nat := (1, 11, 2)
def r872 : Rec := { k := 56, l := 5, Ln := 11, Ld := 1, op := false, Hn := 13, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt872 : Nat × Nat × Nat := (1, 9, 2)
def r873 : Rec := { k := 56, l := 5, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt873 : Nat × Nat × Nat := (2, 40, 0)
def r874 : Rec := { k := 60, l := 5, Ln := 59, Ld := 5, op := false, Hn := 27, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -35, J := 3 }
def rt874 : Nat × Nat × Nat := (1, 34, 0)
def r875 : Rec := { k := 60, l := 5, Ln := 27, Ld := 2, op := false, Hn := 15, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -40, J := 3 }
def rt875 : Nat × Nat × Nat := (1, 39, 0)
def r876 : Rec := { k := 7, l := 6, Ln := 1, Ld := 1, op := true, Hn := 5, Hd := 4, w := 5, x := 1, y := 2, u := 0, v := 1, I := -1, J := 1 }
def rt876 : Nat × Nat × Nat := (1, 0, 7)
def r877 : Rec := { k := 7, l := 6, Ln := 5, Ld := 4, op := false, Hn := 7, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 0, I := -2, J := 2 }
def rt877 : Nat × Nat × Nat := (2, 0, 7)
def r878 : Rec := { k := 8, l := 6, Ln := 7, Ld := 6, op := false, Hn := 6, Hd := 5, w := 4, x := 1, y := 2, u := 0, v := 0, I := 12, J := -10 }
def rt878 : Nat × Nat × Nat := (3, 1, 3)
def r879 : Rec := { k := 8, l := 6, Ln := 6, Ld := 5, op := false, Hn := 5, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 5, J := -4 }
def rt879 : Nat × Nat × Nat := (2, 1, 3)
def r880 : Rec := { k := 8, l := 6, Ln := 5, Ld := 4, op := false, Hn := 7, Hd := 5, w := 5, x := 2, y := 1, u := 1, v := 1, I := -1, J := 1 }
def rt880 : Nat × Nat × Nat := (3, 6, 3)
def r881 : Rec := { k := 8, l := 6, Ln := 7, Ld := 5, op := false, Hn := 8, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 1, I := -4, J := 3 }
def rt881 : Nat × Nat × Nat := (2, 2, 6)
def r882 : Rec := { k := 9, l := 6, Ln := 4, Ld := 3, op := false, Hn := 7, Hd := 5, w := 4, x := 1, y := 2, u := 0, v := 0, I := 3, J := -2 }
def rt882 : Nat × Nat × Nat := (2, 4, 0)
def r883 : Rec := { k := 9, l := 6, Ln := 7, Ld := 5, op := false, Hn := 3, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 3, J := -2 }
def rt883 : Nat × Nat × Nat := (2, 4, 1)
def r884 : Rec := { k := 9, l := 6, Ln := 3, Ld := 2, op := false, Hn := 9, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 1, I := 2, J := -1 }
def rt884 : Nat × Nat × Nat := (3, 4, 5)
def r885 : Rec := { k := 10, l := 6, Ln := 3, Ld := 2, op := false, Hn := 7, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 1, I := 2, J := -1 }
def rt885 : Nat × Nat × Nat := (3, 5, 5)
def r886 : Rec := { k := 10, l := 6, Ln := 7, Ld := 4, op := false, Hn := 9, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 1, I := -5, J := 3 }
def rt886 : Nat × Nat × Nat := (1, 4, 1)
def r887 : Rec := { k := 10, l := 6, Ln := 9, Ld := 5, op := false, Hn := 2, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 4, J := -2 }
def rt887 : Nat × Nat × Nat := (3, 3, 6)
def r888 : Rec := { k := 11, l := 6, Ln := 5, Ld := 3, op := false, Hn := 7, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -4 }
def rt888 : Nat × Nat × Nat := (2, 2, 3)
def r889 : Rec := { k := 11, l := 6, Ln := 7, Ld := 4, op := false, Hn := 11, Hd := 6, w := 3, x := 1, y := 1, u := 0, v := 0, I := 11, J := -6 }
def rt889 : Nat × Nat × Nat := (3, 8, 0)
def r890 : Rec := { k := 11, l := 6, Ln := 11, Ld := 6, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 4, J := -2 }
def rt890 : Nat × Nat × Nat := (2, 5, 1)
def r891 : Rec := { k := 11, l := 6, Ln := 2, Ld := 1, op := false, Hn := 11, Hd := 5, w := 5, x := 2, y := 1, u := 1, v := 0, I := 9, J := -4 }
def rt891 : Nat × Nat × Nat := (4, 9, 3)
def r892 : Rec := { k := 12, l := 6, Ln := 11, Ld := 6, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 4, J := -2 }
def rt892 : Nat × Nat × Nat := (2, 6, 1)
def r893 : Rec := { k := 12, l := 6, Ln := 2, Ld := 1, op := false, Hn := 12, Hd := 5, w := 5, x := 2, y := 1, u := 1, v := 0, I := 5, J := -2 }
def rt893 : Nat × Nat × Nat := (3, 4, 6)
def r894 : Rec := { k := 13, l := 6, Ln := 2, Ld := 1, op := false, Hn := 5, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := 5, J := -2 }
def rt894 : Nat × Nat × Nat := (3, 5, 6)
def r895 : Rec := { k := 13, l := 6, Ln := 5, Ld := 2, op := false, Hn := 13, Hd := 5, w := 5, x := 3, y := 1, u := 0, v := 1, I := 3, J := -1 }
def rt895 : Nat × Nat × Nat := (4, 6, 0)
def r896 : Rec := { k := 14, l := 6, Ln := 13, Ld := 6, op := false, Hn := 12, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 1, I := -2, J := 1 }
def rt896 : Nat × Nat × Nat := (1, 1, 3)
def r897 : Rec := { k := 14, l := 6, Ln := 12, Ld := 5, op := false, Hn := 5, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 10, J := -4 }
def rt897 : Nat × Nat × Nat := (2, 2, 3)
def r898 : Rec := { k := 14, l := 6, Ln := 5, Ld := 2, op := false, Hn := 14, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt898 : Nat × Nat × Nat := (3, 5, 6)
def r899 : Rec := { k := 15, l := 6, Ln := 7, Ld := 3, op := false, Hn := 5, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 5, J := -2 }
def rt899 : Nat × Nat × Nat := (2, 8, 1)
def r900 : Rec := { k := 15, l := 6, Ln := 5, Ld := 2, op := false, Hn := 8, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 1, I := 3, J := -1 }
def rt900 : Nat × Nat × Nat := (2, 10, 0)
def r901 : Rec := { k := 15, l := 6, Ln := 8, Ld := 3, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 1, I := 3, J := -1 }
def rt901 : Nat × Nat × Nat := (2, 10, 0)
def r902 : Rec := { k := 16, l := 6, Ln := 5, Ld := 2, op := false, Hn := 11, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := 11, J := -4 }
def rt902 : Nat × Nat × Nat := (2, 3, 3)
def r903 : Rec := { k := 16, l := 6, Ln := 11, Ld := 4, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt903 : Nat × Nat × Nat := (2, 8, 1)
def r904 : Rec := { k := 16, l := 6, Ln := 3, Ld := 1, op := false, Hn := 16, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 0, I := 32, J := -10 }
def rt904 : Nat × Nat × Nat := (5, 11, 4)
def r905 : Rec := { k := 17, l := 6, Ln := 8, Ld := 3, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -5, J := 2 }
def rt905 : Nat × Nat × Nat := (1, 4, 2)
def r906 : Rec := { k := 17, l := 6, Ln := 3, Ld := 1, op := false, Hn := 17, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -4 }
def rt906 : Nat × Nat × Nat := (3, 0, 8)
def r907 : Rec := { k := 18, l := 6, Ln := 17, Ld := 6, op := false, Hn := 3, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -2 }
def rt907 : Nat × Nat × Nat := (2, 10, 1)
def r908 : Rec := { k := 18, l := 6, Ln := 3, Ld := 1, op := false, Hn := 18, Hd := 5, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -2 }
def rt908 : Nat × Nat × Nat := (3, 7, 6)
def r909 : Rec := { k := 19, l := 6, Ln := 3, Ld := 1, op := false, Hn := 10, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -2 }
def rt909 : Nat × Nat × Nat := (2, 10, 1)
def r910 : Rec := { k := 19, l := 6, Ln := 10, Ld := 3, op := false, Hn := 15, Hd := 4, w := 3, x := 1, y := 1, u := 0, v := 1, I := -3, J := 1 }
def rt910 : Nat × Nat × Nat := (1, 2, 3)
def r911 : Rec := { k := 19, l := 6, Ln := 15, Ld := 4, op := false, Hn := 19, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 23, J := -6 }
def rt911 : Nat × Nat × Nat := (3, 12, 0)
def r912 : Rec := { k := 20, l := 6, Ln := 19, Ld := 6, op := false, Hn := 18, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 1, I := -3, J := 1 }
def rt912 : Nat × Nat × Nat := (1, 2, 3)
def r913 : Rec := { k := 20, l := 6, Ln := 18, Ld := 5, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := -7, J := 2 }
def rt913 : Nat × Nat × Nat := (1, 6, 2)
def r914 : Rec := { k := 21, l := 6, Ln := 10, Ld := 3, op := false, Hn := 19, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 1, I := -3, J := 1 }
def rt914 : Nat × Nat × Nat := (1, 2, 3)
def r915 : Rec := { k := 21, l := 6, Ln := 19, Ld := 5, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -15, J := 4 }
def rt915 : Nat × Nat × Nat := (1, 14, 0)
def r916 : Rec := { k := 21, l := 6, Ln := 4, Ld := 1, op := false, Hn := 21, Hd := 5, w := 4, x := 2, y := 1, u := 1, v := 0, I := 17, J := -4 }
def rt916 : Nat × Nat × Nat := (3, 1, 3)
def r917 : Rec := { k := 22, l := 6, Ln := 7, Ld := 2, op := false, Hn := 4, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 8, J := -2 }
def rt917 : Nat × Nat × Nat := (2, 12, 1)
def r918 : Rec := { k := 22, l := 6, Ln := 4, Ld := 1, op := false, Hn := 22, Hd := 5, w := 4, x := 2, y := 1, u := 1, v := 0, I := 9, J := -2 }
def rt918 : Nat × Nat × Nat := (3, 10, 1)
def r919 : Rec := { k := 23, l := 6, Ln := 11, Ld := 3, op := false, Hn := 25, Hd := 6, w := 3, x := 1, y := 1, u := 0, v := 0, I := -7, J := 2 }
def rt919 : Nat × Nat × Nat := (1, 6, 2)
def r920 : Rec := { k := 23, l := 6, Ln := 25, Ld := 6, op := false, Hn := 23, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -8, J := 2 }
def rt920 : Nat × Nat × Nat := (1, 7, 2)
def r921 : Rec := { k := 24, l := 6, Ln := 23, Ld := 6, op := false, Hn := 17, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -15, J := 4 }
def rt921 : Nat × Nat × Nat := (1, 14, 0)
def r922 : Rec := { k := 24, l := 6, Ln := 17, Ld := 4, op := false, Hn := 24, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 1, I := -4, J := 1 }
def rt922 : Nat × Nat × Nat := (1, 3, 3)
def r923 : Rec := { k := 25, l := 6, Ln := 4, Ld := 1, op := false, Hn := 9, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := 9, J := -2 }
def rt923 : Nat × Nat × Nat := (2, 14, 1)
def r924 : Rec := { k := 25, l := 6, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 1, v := 0, I := 10, J := -2 }
def rt924 : Nat × Nat × Nat := (2, 13, 1)
def r925 : Rec := { k := 26, l := 6, Ln := 25, Ld := 6, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 1, I := -4, J := 1 }
def rt925 : Nat × Nat × Nat := (1, 3, 3)
def r926 : Rec := { k := 26, l := 6, Ln := 5, Ld := 1, op := false, Hn := 26, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := 21, J := -4 }
def rt926 : Nat × Nat × Nat := (2, 3, 3)
def r927 : Rec := { k := 27, l := 6, Ln := 13, Ld := 3, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 1, I := 5, J := -1 }
def rt927 : Nat × Nat × Nat := (2, 20, 0)
def r928 : Rec := { k := 27, l := 6, Ln := 5, Ld := 1, op := false, Hn := 27, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 11, J := -2 }
def rt928 : Nat × Nat × Nat := (2, 14, 1)
def r929 : Rec := { k := 28, l := 6, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 10, J := -2 }
def rt929 : Nat × Nat × Nat := (2, 16, 1)
def r930 : Rec := { k := 28, l := 6, Ln := 5, Ld := 1, op := false, Hn := 11, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := 11, J := -2 }
def rt930 : Nat × Nat × Nat := (2, 15, 1)
def r931 : Rec := { k := 28, l := 6, Ln := 11, Ld := 2, op := false, Hn := 28, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 34, J := -6 }
def rt931 : Nat × Nat × Nat := (3, 19, 0)
def r932 : Rec := { k := 29, l := 6, Ln := 14, Ld := 3, op := false, Hn := 16, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -9, J := 2 }
def rt932 : Nat × Nat × Nat := (1, 8, 2)
def r933 : Rec := { k := 29, l := 6, Ln := 16, Ld := 3, op := false, Hn := 29, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := -21, J := 4 }
def rt933 : Nat × Nat × Nat := (1, 20, 0)
def r934 : Rec := { k := 30, l := 6, Ln := 29, Ld := 6, op := false, Hn := 27, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -19, J := 4 }
def rt934 : Nat × Nat × Nat := (1, 18, 0)
def r935 : Rec := { k := 30, l := 6, Ln := 27, Ld := 5, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 1, I := -16, J := 3 }
def rt935 : Nat × Nat × Nat := (1, 15, 1)
def r936 : Rec := { k := 31, l := 6, Ln := 5, Ld := 1, op := false, Hn := 17, Hd := 3, w := 3, x := 1, y := 1, u := 1, v := 0, I := 12, J := -2 }
def rt936 : Nat × Nat × Nat := (2, 17, 1)
def r937 : Rec := { k := 31, l := 6, Ln := 17, Ld := 3, op := false, Hn := 31, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := -11, J := 2 }
def rt937 : Nat × Nat × Nat := (1, 10, 2)
def r938 : Rec := { k := 32, l := 6, Ln := 31, Ld := 6, op := false, Hn := 6, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -10, J := 2 }
def rt938 : Nat × Nat × Nat := (1, 9, 2)
def r939 : Rec := { k := 32, l := 6, Ln := 6, Ld := 1, op := false, Hn := 32, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 26, J := -4 }
def rt939 : Nat × Nat × Nat := (2, 4, 3)
def r940 : Rec := { k := 34, l := 6, Ln := 11, Ld := 2, op := false, Hn := 32, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 1, I := -5, J := 1 }
def rt940 : Nat × Nat × Nat := (1, 4, 3)
def r941 : Rec := { k := 34, l := 6, Ln := 32, Ld := 5, op := false, Hn := 34, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := -38, J := 6 }
def rt941 : Nat × Nat × Nat := (0, 4, 3)
def r942 : Rec := { k := 8, l := 7, Ln := 1, Ld := 1, op := true, Hn := 6, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 0, I := -1, J := 1 }
def rt942 : Nat × Nat × Nat := (1, 0, 4)
def r943 : Rec := { k := 8, l := 7, Ln := 6, Ld := 5, op := false, Hn := 4, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 4, J := -3 }
def rt943 : Nat × Nat × Nat := (3, 1, 8)
def r944 : Rec := { k := 9, l := 7, Ln := 8, Ld := 7, op := false, Hn := 4, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -1, J := 1 }
def rt944 : Nat × Nat × Nat := (1, 0, 4)
def r945 : Rec := { k := 9, l := 7, Ln := 4, Ld := 3, op := false, Hn := 7, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 7, J := -5 }
def rt945 : Nat × Nat × Nat := (2, 0, 4)
def r946 : Rec := { k := 9, l := 7, Ln := 7, Ld := 5, op := false, Hn := 3, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -1, J := 1 }
def rt946 : Nat × Nat × Nat := (1, 0, 4)
def r947 : Rec := { k := 10, l := 7, Ln := 9, Ld := 7, op := false, Hn := 3, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -1, J := 1 }
def rt947 : Nat × Nat × Nat := (1, 0, 4)
def r948 : Rec := { k := 10, l := 7, Ln := 3, Ld := 2, op := false, Hn := 5, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt948 : Nat × Nat × Nat := (3, 5, 6)
def r949 : Rec := { k := 11, l := 7, Ln := 10, Ld := 7, op := false, Hn := 11, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 0, I := -7, J := 5 }
def rt949 : Nat × Nat × Nat := (1, 6, 0)
def r950 : Rec := { k := 11, l := 7, Ln := 11, Ld := 7, op := false, Hn := 5, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := 5, J := -3 }
def rt950 : Nat × Nat × Nat := (2, 4, 2)
def r951 : Rec := { k := 11, l := 7, Ln := 5, Ld := 3, op := false, Hn := 9, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 0, I := 9, J := -5 }
def rt951 : Nat × Nat × Nat := (2, 0, 4)
def r952 : Rec := { k := 11, l := 7, Ln := 9, Ld := 5, op := false, Hn := 11, Hd := 6, w := 3, x := 1, y := 1, u := 0, v := 0, I := 13, J := -7 }
def rt952 : Nat × Nat × Nat := (3, 6, 0)
def r953 : Rec := { k := 12, l := 7, Ln := 11, Ld := 7, op := false, Hn := 5, Hd := 3, w := 3, x := 1, y := 1, u := 0, v := 0, I := -14, J := 9 }
def rt953 : Nat × Nat × Nat := (0, 2, 2)
def r954 : Rec := { k := 12, l := 7, Ln := 5, Ld := 3, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt954 : Nat × Nat × Nat := (2, 8, 0)
def r955 : Rec := { k := 13, l := 7, Ln := 12, Ld := 7, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -5, J := 3 }
def rt955 : Nat × Nat × Nat := (1, 4, 2)
def r956 : Rec := { k := 13, l := 7, Ln := 2, Ld := 1, op := false, Hn := 13, Hd := 6, w := 5, x := 2, y := 1, u := 0, v := 0, I := 24, J := -11 }
def rt956 : Nat × Nat × Nat := (5, 10, 4)
def r957 : Rec := { k := 14, l := 7, Ln := 13, Ld := 7, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 2, J := -1 }
def rt957 : Nat × Nat × Nat := (2, 10, 0)
def r958 : Rec := { k := 14, l := 7, Ln := 2, Ld := 1, op := false, Hn := 7, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -5 }
def rt958 : Nat × Nat × Nat := (4, 12, 4)
def r959 : Rec := { k := 15, l := 7, Ln := 2, Ld := 1, op := false, Hn := 15, Hd := 7, w := 4, x := 1, y := 2, u := 0, v := 0, I := 5, J := -2 }
def rt959 : Nat × Nat × Nat := (2, 8, 0)
def r960 : Rec := { k := 15, l := 7, Ln := 15, Ld := 7, op := false, Hn := 5, Hd := 2, w := 3, x := 1, y := 1, u := 1, v := 0, I := -2, J := 1 }
def rt960 : Nat × Nat × Nat := (1, 1, 4)
def r961 : Rec := { k := 9, l := 8, Ln := 1, Ld := 1, op := true, Hn := 9, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 1, I := -1, J := 1 }
def rt961 : Nat × Nat × Nat := (1, 0, 5)
def r962 : Rec := { k := 10, l := 8, Ln := 9, Ld := 8, op := false, Hn := 9, Hd := 7, w := 3, x := 1, y := 1, u := 1, v := 1, I := -1, J := 1 }
def rt962 : Nat × Nat × Nat := (1, 0, 5)
def r963 : Rec := { k := 10, l := 8, Ln := 9, Ld := 7, op := false, Hn := 7, Hd := 5, w := 3, x := 1, y := 1, u := 1, v := 1, I := -1, J := 1 }
def rt963 : Nat × Nat × Nat := (1, 0, 5)
def r964 : Rec := { k := 10, l := 8, Ln := 7, Ld := 5, op := false, Hn := 10, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 0, I := 6, J := -4 }
def rt964 : Nat × Nat × Nat := (2, 2, 3)
def r965 : Rec := { k := 11, l := 8, Ln := 5, Ld := 4, op := false, Hn := 10, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 1, I := -1, J := 1 }
def rt965 : Nat × Nat × Nat := (1, 0, 5)
def r966 : Rec := { k := 11, l := 8, Ln := 10, Ld := 7, op := false, Hn := 11, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 1, I := -7, J := 5 }
def rt966 : Nat × Nat × Nat := (1, 6, 1)
def r967 : Rec := { k := 12, l := 8, Ln := 11, Ld := 8, op := false, Hn := 3, Hd := 2, w := 3, x := 1, y := 1, u := 0, v := 0, I := -8, J := 6 }
def rt967 : Nat × Nat × Nat := (1, 7, 0)
def r968 : Rec := { k := 12, l := 8, Ln := 3, Ld := 2, op := false, Hn := 8, Hd := 5, w := 3, x := 1, y := 1, u := 0, v := 1, I := 8, J := -5 }
def rt968 : Nat × Nat × Nat := (2, 2, 4)
def r969 : Rec := { k := 12, l := 8, Ln := 8, Ld := 5, op := false, Hn := 12, Hd := 7, w := 3, x := 1, y := 1, u := 0, v := 0, I := -6, J := 4 }
def rt969 : Nat × Nat × Nat := (1, 5, 2)
def r970 : Rec := { k := 15, l := 8, Ln := 7, Ld := 4, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := -3, J := 2 }
def rt970 : Nat × Nat × Nat := (1, 2, 4)
def r971 : Rec := { k := 15, l := 8, Ln := 2, Ld := 1, op := false, Hn := 15, Hd := 7, w := 5, x := 2, y := 1, u := 0, v := 0, I := 30, J := -14 }
def rt971 : Nat × Nat × Nat := (5, 10, 6)
def r972 : Rec := { k := 16, l := 8, Ln := 15, Ld := 8, op := false, Hn := 2, Hd := 1, w := 3, x := 1, y := 1, u := 0, v := 0, I := 4, J := -2 }
def rt972 : Nat × Nat × Nat := (2, 10, 1)
def r973 : Rec := { k := 16, l := 8, Ln := 2, Ld := 1, op := false, Hn := 16, Hd := 7, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -6 }
def rt973 : Nat × Nat × Nat := (4, 14, 5)
def r974 : Rec := { k := 10, l := 9, Ln := 1, Ld := 1, op := true, Hn := 5, Hd := 4, w := 3, x := 1, y := 1, u := 1, v := 0, I := -1, J := 1 }
def rt974 : Nat × Nat × Nat := (1, 0, 6)
def r975 : Rec := { k := 8, l := 3, Ln := 7, Ld := 3, op := true, Hn := 12, Hd := 5, w := 6, x := 2, y := 2, u := 0, v := 0, I := 24, J := -10 }
def rt975 : Nat × Nat × Nat := (6, 2, 4)
def r976 : Rec := { k := 9, l := 3, Ln := 8, Ld := 3, op := false, Hn := 11, Hd := 4, w := 6, x := 2, y := 2, u := 0, v := 0, I := 6, J := -2 }
def rt976 : Nat × Nat × Nat := (3, 0, 2)
def r977 : Rec := { k := 9, l := 3, Ln := 11, Ld := 4, op := false, Hn := 3, Hd := 1, w := 6, x := 2, y := 2, u := 0, v := 0, I := 6, J := -2 }
def rt977 : Nat × Nat × Nat := (3, 0, 2)
def r978 : Rec := { k := 10, l := 3, Ln := 3, Ld := 1, op := true, Hn := 13, Hd := 4, w := 6, x := 2, y := 2, u := 0, v := 0, I := -6, J := 2 }
def rt978 : Nat × Nat × Nat := (2, 4, 0)
def r979 : Rec := { k := 10, l := 3, Ln := 13, Ld := 4, op := true, Hn := 23, Hd := 7, w := 6, x := 2, y := 2, u := 1, v := 0, I := -13, J := 4 }
def rt979 : Nat × Nat × Nat := (1, 2, 0)
def r980 : Rec := { k := 10, l := 3, Ln := 23, Ld := 7, op := true, Hn := 33, Hd := 10, w := 6, x := 2, y := 2, u := 1, v := 0, I := 33, J := -10 }
def rt980 : Nat × Nat × Nat := (6, 1, 4)
def r981 : Rec := { k := 11, l := 3, Ln := 10, Ld := 3, op := false, Hn := 7, Hd := 2, w := 5, x := 1, y := 2, u := 0, v := 0, I := 7, J := -2 }
def rt981 : Nat × Nat × Nat := (2, 2, 2)
def r982 : Rec := { k := 11, l := 3, Ln := 7, Ld := 2, op := true, Hn := 11, Hd := 3, w := 6, x := 2, y := 2, u := 0, v := 0, I := -14, J := 4 }
def rt982 : Nat × Nat × Nat := (1, 2, 0)
def r983 : Rec := { k := 11, l := 3, Ln := 11, Ld := 3, op := true, Hn := 15, Hd := 4, w := 6, x := 2, y := 2, u := 0, v := 0, I := 30, J := -8 }
def rt983 : Nat × Nat × Nat := (6, 8, 2)
def r984 : Rec := { k := 11, l := 3, Ln := 15, Ld := 4, op := true, Hn := 19, Hd := 5, w := 6, x := 2, y := 2, u := 0, v := 0, I := 38, J := -10 }
def rt984 : Nat × Nat × Nat := (6, 0, 4)
def r985 : Rec := { k := 11, l := 3, Ln := 19, Ld := 5, op := true, Hn := 23, Hd := 6, w := 7, x := 2, y := 1, u := 0, v := 1, I := -38, J := 10 }
def rt985 : Nat × Nat × Nat := (0, 16, 1)
def r986 : Rec := { k := 11, l := 3, Ln := 23, Ld := 6, op := false, Hn := 4, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 0, I := 4, J := -1 }
def rt986 : Nat × Nat × Nat := (3, 4, 6)
def r987 : Rec := { k := 11, l := 3, Ln := 4, Ld := 1, op := true, Hn := 21, Hd := 5, w := 7, x := 2, y := 1, u := 0, v := 1, I := -8, J := 2 }
def rt987 : Nat × Nat × Nat := (2, 6, 5)
def r988 : Rec := { k := 11, l := 3, Ln := 21, Ld := 5, op := false, Hn := 17, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 1, I := 17, J := -4 }
def rt988 : Nat × Nat × Nat := (4, 1, 7)
def r989 : Rec := { k := 11, l := 3, Ln := 17, Ld := 4, op := true, Hn := 13, Hd := 3, w := 7, x := 2, y := 1, u := 1, v := 1, I := -17, J := 4 }
def rt989 : Nat × Nat × Nat := (1, 5, 5)
def r990 : Rec := { k := 11, l := 3, Ln := 13, Ld := 3, op := true, Hn := 22, Hd := 5, w := 7, x := 2, y := 1, u := 0, v := 1, I := 44, J := -10 }
def rt990 : Nat × Nat × Nat := (7, 4, 7)
def r991 : Rec := { k := 11, l := 3, Ln := 22, Ld := 5, op := true, Hn := 31, Hd := 7, w := 7, x := 2, y := 1, u := 0, v := 1, I := -44, J := 10 }
def rt991 : Nat × Nat × Nat := (0, 22, 1)
def r992 : Rec := { k := 12, l := 3, Ln := 11, Ld := 3, op := false, Hn := 4, Hd := 1, w := 6, x := 2, y := 2, u := 0, v := 0, I := 8, J := -2 }
def rt992 : Nat × Nat × Nat := (3, 1, 2)
def r993 : Rec := { k := 12, l := 3, Ln := 4, Ld := 1, op := true, Hn := 13, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 1, I := -8, J := 2 }
def rt993 : Nat × Nat × Nat := (2, 6, 5)
def r994 : Rec := { k := 12, l := 3, Ln := 13, Ld := 3, op := false, Hn := 9, Hd := 2, w := 7, x := 2, y := 1, u := 1, v := 1, I := 9, J := -2 }
def rt994 : Nat × Nat × Nat := (3, 0, 7)
def r995 : Rec := { k := 12, l := 3, Ln := 9, Ld := 2, op := true, Hn := 19, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 1, I := -9, J := 2 }
def rt995 : Nat × Nat × Nat := (2, 7, 5)
def r996 : Rec := { k := 12, l := 3, Ln := 19, Ld := 4, op := false, Hn := 5, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 10, J := -2 }
def rt996 : Nat × Nat × Nat := (4, 10, 5)
def r997 : Rec := { k := 13, l := 3, Ln := 4, Ld := 1, op := false, Hn := 17, Hd := 4, w := 6, x := 2, y := 2, u := 1, v := 0, I := 9, J := -2 }
def rt997 : Nat × Nat × Nat := (3, 1, 2)
def r998 : Rec := { k := 13, l := 3, Ln := 17, Ld := 4, op := false, Hn := 9, Hd := 2, w := 6, x := 2, y := 2, u := 0, v := 0, I := -8, J := 2 }
def rt998 : Nat × Nat × Nat := (2, 6, 0)
def r999 : Rec := { k := 13, l := 3, Ln := 9, Ld := 2, op := true, Hn := 5, Hd := 1, w := 7, x := 2, y := 1, u := 1, v := 1, I := -9, J := 2 }
def rt999 : Nat × Nat × Nat := (2, 7, 5)
def r1000 : Rec := { k := 13, l := 3, Ln := 5, Ld := 1, op := true, Hn := 16, Hd := 3, w := 7, x := 2, y := 1, u := 0, v := 1, I := -10, J := 2 }
def rt1000 : Nat × Nat × Nat := (2, 8, 5)
def r1001 : Rec := { k := 13, l := 3, Ln := 16, Ld := 3, op := true, Hn := 43, Hd := 8, w := 7, x := 2, y := 1, u := 0, v := 1, I := -32, J := 6 }
def rt1001 : Nat × Nat × Nat := (0, 6, 5)
def r1002 : Rec := { k := 14, l := 3, Ln := 13, Ld := 3, op := false, Hn := 9, Hd := 2, w := 5, x := 1, y := 2, u := 0, v := 0, I := 18, J := -4 }
def rt1002 : Nat × Nat × Nat := (3, 7, 2)
def r1003 : Rec := { k := 14, l := 3, Ln := 9, Ld := 2, op := false, Hn := 5, Hd := 1, w := 6, x := 2, y := 2, u := 0, v := 0, I := 10, J := -2 }
def rt1003 : Nat × Nat × Nat := (3, 1, 2)
def r1004 : Rec := { k := 14, l := 3, Ln := 5, Ld := 1, op := true, Hn := 11, Hd := 2, w := 7, x := 2, y := 1, u := 0, v := 1, I := -10, J := 2 }
def rt1004 : Nat × Nat × Nat := (2, 8, 5)
def r1005 : Rec := { k := 14, l := 3, Ln := 11, Ld := 2, op := true, Hn := 23, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 1, I := -11, J := 2 }
def rt1005 : Nat × Nat × Nat := (2, 9, 5)
def r1006 : Rec := { k := 14, l := 3, Ln := 23, Ld := 4, op := true, Hn := 6, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt1006 : Nat × Nat × Nat := (3, 5, 2)
def r1007 : Rec := { k := 14, l := 3, Ln := 6, Ld := 1, op := true, Hn := 13, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt1007 : Nat × Nat × Nat := (2, 4, 2)
def r1008 : Rec := { k := 14, l := 3, Ln := 13, Ld := 2, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 7, J := -1 }
def rt1008 : Nat × Nat × Nat := (3, 4, 2)
def r1009 : Rec := { k := 15, l := 3, Ln := 14, Ld := 3, op := false, Hn := 5, Hd := 1, w := 5, x := 1, y := 2, u := 0, v := 0, I := -9, J := 2 }
def rt1009 : Nat × Nat × Nat := (1, 8, 0)
def r1010 : Rec := { k := 15, l := 3, Ln := 5, Ld := 1, op := true, Hn := 28, Hd := 5, w := 7, x := 2, y := 1, u := 0, v := 1, I := -10, J := 2 }
def rt1010 : Nat × Nat × Nat := (2, 8, 5)
def r1011 : Rec := { k := 15, l := 3, Ln := 28, Ld := 5, op := false, Hn := 6, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := -22, J := 4 }
def rt1011 : Nat × Nat × Nat := (1, 6, 5)
def r1012 : Rec := { k := 15, l := 3, Ln := 6, Ld := 1, op := true, Hn := 13, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt1012 : Nat × Nat × Nat := (2, 4, 2)
def r1013 : Rec := { k := 15, l := 3, Ln := 13, Ld := 2, op := false, Hn := 7, Hd := 1, w := 6, x := 3, y := 1, u := 0, v := 0, I := 7, J := -1 }
def rt1013 : Nat × Nat × Nat := (4, 4, 2)
def r1014 : Rec := { k := 15, l := 3, Ln := 7, Ld := 1, op := true, Hn := 15, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -7, J := 1 }
def rt1014 : Nat × Nat × Nat := (2, 5, 2)
def r1015 : Rec := { k := 16, l := 3, Ln := 5, Ld := 1, op := false, Hn := 11, Hd := 2, w := 6, x := 2, y := 2, u := 0, v := 0, I := 12, J := -2 }
def rt1015 : Nat × Nat × Nat := (3, 1, 2)
def r1016 : Rec := { k := 16, l := 3, Ln := 11, Ld := 2, op := false, Hn := 6, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt1016 : Nat × Nat × Nat := (3, 7, 6)
def r1017 : Rec := { k := 16, l := 3, Ln := 6, Ld := 1, op := false, Hn := 19, Hd := 3, w := 7, x := 2, y := 1, u := 1, v := 1, I := 13, J := -2 }
def rt1017 : Nat × Nat × Nat := (3, 0, 7)
def r1018 : Rec := { k := 16, l := 3, Ln := 19, Ld := 3, op := false, Hn := 33, Hd := 5, w := 7, x := 2, y := 1, u := 0, v := 1, I := -12, J := 2 }
def rt1018 : Nat × Nat × Nat := (2, 10, 5)
def r1019 : Rec := { k := 16, l := 3, Ln := 33, Ld := 5, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 7, J := -1 }
def rt1019 : Nat × Nat × Nat := (3, 6, 2)
def r1020 : Rec := { k := 16, l := 3, Ln := 7, Ld := 1, op := true, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -7, J := 1 }
def rt1020 : Nat × Nat × Nat := (2, 5, 2)
def r1021 : Rec := { k := 17, l := 3, Ln := 16, Ld := 3, op := false, Hn := 6, Hd := 1, w := 6, x := 2, y := 2, u := 0, v := 0, I := -10, J := 2 }
def rt1021 : Nat × Nat × Nat := (2, 8, 0)
def r1022 : Rec := { k := 17, l := 3, Ln := 6, Ld := 1, op := false, Hn := 13, Hd := 2, w := 7, x := 2, y := 1, u := 1, v := 1, I := 13, J := -2 }
def rt1022 : Nat × Nat × Nat := (3, 1, 7)
def r1023 : Rec := { k := 17, l := 3, Ln := 13, Ld := 2, op := false, Hn := 7, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 14, J := -2 }
def rt1023 : Nat × Nat × Nat := (3, 0, 7)
def r1024 : Rec := { k := 17, l := 3, Ln := 7, Ld := 1, op := true, Hn := 23, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -7, J := 1 }
def rt1024 : Nat × Nat × Nat := (2, 5, 2)
def r1025 : Rec := { k := 17, l := 3, Ln := 23, Ld := 3, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1025 : Nat × Nat × Nat := (3, 6, 2)
def r1026 : Rec := { k := 17, l := 3, Ln := 8, Ld := 1, op := false, Hn := 17, Hd := 2, w := 6, x := 3, y := 1, u := 0, v := 0, I := 9, J := -1 }
def rt1026 : Nat × Nat × Nat := (4, 4, 2)
def r1027 : Rec := { k := 18, l := 3, Ln := 17, Ld := 3, op := false, Hn := 6, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 6, J := -1 }
def rt1027 : Nat × Nat × Nat := (3, 9, 2)
def r1028 : Rec := { k := 18, l := 3, Ln := 6, Ld := 1, op := false, Hn := 13, Hd := 2, w := 6, x := 2, y := 2, u := 1, v := 0, I := 13, J := -2 }
def rt1028 : Nat × Nat × Nat := (3, 2, 2)
def r1029 : Rec := { k := 18, l := 3, Ln := 13, Ld := 2, op := false, Hn := 7, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 14, J := -2 }
def rt1029 : Nat × Nat × Nat := (3, 1, 7)
def r1030 : Rec := { k := 18, l := 3, Ln := 7, Ld := 1, op := false, Hn := 15, Hd := 2, w := 7, x := 2, y := 1, u := 1, v := 1, I := 15, J := -2 }
def rt1030 : Nat × Nat × Nat := (3, 0, 7)
def r1031 : Rec := { k := 18, l := 3, Ln := 15, Ld := 2, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1031 : Nat × Nat × Nat := (3, 7, 2)
def r1032 : Rec := { k := 18, l := 3, Ln := 8, Ld := 1, op := true, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1032 : Nat × Nat × Nat := (2, 6, 2)
def r1033 : Rec := { k := 19, l := 3, Ln := 6, Ld := 1, op := false, Hn := 19, Hd := 3, w := 5, x := 1, y := 2, u := 0, v := 0, I := 13, J := -2 }
def rt1033 : Nat × Nat × Nat := (2, 4, 2)
def r1034 : Rec := { k := 19, l := 3, Ln := 19, Ld := 3, op := false, Hn := 7, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt1034 : Nat × Nat × Nat := (2, 4, 6)
def r1035 : Rec := { k := 19, l := 3, Ln := 7, Ld := 1, op := false, Hn := 31, Hd := 4, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1035 : Nat × Nat × Nat := (3, 15, 5)
def r1036 : Rec := { k := 19, l := 3, Ln := 31, Ld := 4, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1036 : Nat × Nat × Nat := (3, 8, 2)
def r1037 : Rec := { k := 19, l := 3, Ln := 8, Ld := 1, op := true, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1037 : Nat × Nat × Nat := (2, 6, 2)
def r1038 : Rec := { k := 19, l := 3, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1038 : Nat × Nat × Nat := (3, 6, 2)
def r1039 : Rec := { k := 20, l := 3, Ln := 19, Ld := 3, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 7, J := -1 }
def rt1039 : Nat × Nat × Nat := (3, 10, 2)
def r1040 : Rec := { k := 20, l := 3, Ln := 7, Ld := 1, op := false, Hn := 8, Hd := 1, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1040 : Nat × Nat × Nat := (3, 16, 5)
def r1041 : Rec := { k := 20, l := 3, Ln := 8, Ld := 1, op := false, Hn := 17, Hd := 2, w := 7, x := 2, y := 1, u := 0, v := 1, I := 18, J := -2 }
def rt1041 : Nat × Nat × Nat := (4, 18, 5)
def r1042 : Rec := { k := 20, l := 3, Ln := 17, Ld := 2, op := false, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1042 : Nat × Nat × Nat := (2, 6, 2)
def r1043 : Rec := { k := 20, l := 3, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1043 : Nat × Nat × Nat := (3, 7, 2)
def r1044 : Rec := { k := 20, l := 3, Ln := 19, Ld := 2, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1044 : Nat × Nat × Nat := (3, 7, 2)
def r1045 : Rec := { k := 21, l := 3, Ln := 20, Ld := 3, op := false, Hn := 7, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -6, J := 1 }
def rt1045 : Nat × Nat × Nat := (2, 4, 2)
def r1046 : Rec := { k := 21, l := 3, Ln := 7, Ld := 1, op := false, Hn := 8, Hd := 1, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1046 : Nat × Nat × Nat := (3, 17, 5)
def r1047 : Rec := { k := 21, l := 3, Ln := 8, Ld := 1, op := false, Hn := 9, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 18, J := -2 }
def rt1047 : Nat × Nat × Nat := (3, 0, 7)
def r1048 : Rec := { k := 21, l := 3, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 6, x := 3, y := 1, u := 1, v := 0, I := 10, J := -1 }
def rt1048 : Nat × Nat × Nat := (4, 7, 2)
def r1049 : Rec := { k := 21, l := 3, Ln := 19, Ld := 2, op := false, Hn := 21, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt1049 : Nat × Nat × Nat := (2, 7, 2)
def r1050 : Rec := { k := 22, l := 3, Ln := 7, Ld := 1, op := false, Hn := 15, Hd := 2, w := 5, x := 1, y := 2, u := 1, v := 0, I := 15, J := -2 }
def rt1050 : Nat × Nat × Nat := (2, 5, 2)
def r1051 : Rec := { k := 22, l := 3, Ln := 15, Ld := 2, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1051 : Nat × Nat × Nat := (3, 11, 2)
def r1052 : Rec := { k := 22, l := 3, Ln := 8, Ld := 1, op := false, Hn := 9, Hd := 1, w := 7, x := 2, y := 1, u := 0, v := 1, I := 18, J := -2 }
def rt1052 : Nat × Nat × Nat := (3, 1, 7)
def r1053 : Rec := { k := 22, l := 3, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 7, x := 2, y := 1, u := 1, v := 1, I := 19, J := -2 }
def rt1053 : Nat × Nat × Nat := (3, 0, 7)
def r1054 : Rec := { k := 22, l := 3, Ln := 19, Ld := 2, op := false, Hn := 31, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt1054 : Nat × Nat × Nat := (2, 7, 2)
def r1055 : Rec := { k := 22, l := 3, Ln := 31, Ld := 3, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1055 : Nat × Nat × Nat := (2, 8, 2)
def r1056 : Rec := { k := 23, l := 3, Ln := 22, Ld := 3, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1056 : Nat × Nat × Nat := (3, 12, 2)
def r1057 : Rec := { k := 23, l := 3, Ln := 8, Ld := 1, op := false, Hn := 28, Hd := 3, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1057 : Nat × Nat × Nat := (3, 19, 5)
def r1058 : Rec := { k := 23, l := 3, Ln := 28, Ld := 3, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1058 : Nat × Nat × Nat := (3, 10, 2)
def r1059 : Rec := { k := 23, l := 3, Ln := 10, Ld := 1, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 11, J := -1 }
def rt1059 : Nat × Nat × Nat := (3, 9, 2)
def r1060 : Rec := { k := 23, l := 3, Ln := 11, Ld := 1, op := false, Hn := 23, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1060 : Nat × Nat × Nat := (3, 8, 2)
def r1061 : Rec := { k := 24, l := 3, Ln := 23, Ld := 3, op := false, Hn := 8, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 8, J := -1 }
def rt1061 : Nat × Nat × Nat := (3, 13, 2)
def r1062 : Rec := { k := 24, l := 3, Ln := 8, Ld := 1, op := false, Hn := 25, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 9, J := -1 }
def rt1062 : Nat × Nat × Nat := (3, 12, 2)
def r1063 : Rec := { k := 24, l := 3, Ln := 25, Ld := 3, op := false, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1063 : Nat × Nat × Nat := (2, 6, 2)
def r1064 : Rec := { k := 24, l := 3, Ln := 9, Ld := 1, op := false, Hn := 31, Hd := 3, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1064 : Nat × Nat × Nat := (3, 20, 5)
def r1065 : Rec := { k := 24, l := 3, Ln := 31, Ld := 3, op := false, Hn := 23, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1065 : Nat × Nat × Nat := (2, 8, 2)
def r1066 : Rec := { k := 24, l := 3, Ln := 23, Ld := 2, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1066 : Nat × Nat × Nat := (3, 9, 2)
def r1067 : Rec := { k := 25, l := 3, Ln := 8, Ld := 1, op := false, Hn := 17, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := 9, J := -1 }
def rt1067 : Nat × Nat × Nat := (3, 13, 2)
def r1068 : Rec := { k := 25, l := 3, Ln := 17, Ld := 2, op := false, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1068 : Nat × Nat × Nat := (2, 6, 2)
def r1069 : Rec := { k := 25, l := 3, Ln := 9, Ld := 1, op := false, Hn := 53, Hd := 5, w := 7, x := 2, y := 1, u := 1, v := 1, I := 1, J := 0 }
def rt1069 : Nat × Nat × Nat := (3, 21, 5)
def r1070 : Rec := { k := 25, l := 3, Ln := 53, Ld := 5, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -74, J := 7 }
def rt1070 : Nat × Nat × Nat := (0, 24, 0)
def r1071 : Rec := { k := 25, l := 3, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1071 : Nat × Nat × Nat := (3, 10, 2)
def r1072 : Rec := { k := 25, l := 3, Ln := 12, Ld := 1, op := false, Hn := 25, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 38, J := -3 }
def rt1072 : Nat × Nat × Nat := (4, 8, 2)
def r1073 : Rec := { k := 26, l := 3, Ln := 25, Ld := 3, op := false, Hn := 9, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1073 : Nat × Nat × Nat := (2, 6, 2)
def r1074 : Rec := { k := 26, l := 3, Ln := 9, Ld := 1, op := false, Hn := 19, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1074 : Nat × Nat × Nat := (3, 13, 2)
def r1075 : Rec := { k := 26, l := 3, Ln := 19, Ld := 2, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1075 : Nat × Nat × Nat := (3, 13, 2)
def r1076 : Rec := { k := 26, l := 3, Ln := 10, Ld := 1, op := false, Hn := 31, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 11, J := -1 }
def rt1076 : Nat × Nat × Nat := (3, 12, 2)
def r1077 : Rec := { k := 26, l := 3, Ln := 31, Ld := 3, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1077 : Nat × Nat × Nat := (2, 8, 2)
def r1078 : Rec := { k := 26, l := 3, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1078 : Nat × Nat × Nat := (3, 11, 2)
def r1079 : Rec := { k := 26, l := 3, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1079 : Nat × Nat × Nat := (3, 9, 2)
def r1080 : Rec := { k := 27, l := 3, Ln := 26, Ld := 3, op := false, Hn := 19, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -8, J := 1 }
def rt1080 : Nat × Nat × Nat := (2, 6, 2)
def r1081 : Rec := { k := 27, l := 3, Ln := 19, Ld := 2, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1081 : Nat × Nat × Nat := (3, 14, 2)
def r1082 : Rec := { k := 27, l := 3, Ln := 10, Ld := 1, op := false, Hn := 31, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 11, J := -1 }
def rt1082 : Nat × Nat × Nat := (3, 13, 2)
def r1083 : Rec := { k := 27, l := 3, Ln := 31, Ld := 3, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1083 : Nat × Nat × Nat := (2, 8, 2)
def r1084 : Rec := { k := 27, l := 3, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1084 : Nat × Nat × Nat := (3, 12, 2)
def r1085 : Rec := { k := 27, l := 3, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1085 : Nat × Nat × Nat := (3, 10, 2)
def r1086 : Rec := { k := 27, l := 3, Ln := 13, Ld := 1, op := false, Hn := 27, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1086 : Nat × Nat × Nat := (3, 10, 2)
def r1087 : Rec := { k := 28, l := 3, Ln := 9, Ld := 1, op := false, Hn := 10, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 10, J := -1 }
def rt1087 : Nat × Nat × Nat := (3, 15, 2)
def r1088 : Rec := { k := 28, l := 3, Ln := 10, Ld := 1, op := false, Hn := 32, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := 11, J := -1 }
def rt1088 : Nat × Nat × Nat := (3, 14, 2)
def r1089 : Rec := { k := 28, l := 3, Ln := 32, Ld := 3, op := false, Hn := 34, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1089 : Nat × Nat × Nat := (2, 8, 2)
def r1090 : Rec := { k := 28, l := 3, Ln := 34, Ld := 3, op := false, Hn := 25, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1090 : Nat × Nat × Nat := (2, 9, 2)
def r1091 : Rec := { k := 28, l := 3, Ln := 25, Ld := 2, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1091 : Nat × Nat × Nat := (2, 10, 2)
def r1092 : Rec := { k := 29, l := 3, Ln := 28, Ld := 3, op := false, Hn := 31, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt1092 : Nat × Nat × Nat := (2, 7, 2)
def r1093 : Rec := { k := 29, l := 3, Ln := 31, Ld := 3, op := false, Hn := 45, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1093 : Nat × Nat × Nat := (2, 8, 2)
def r1094 : Rec := { k := 29, l := 3, Ln := 45, Ld := 4, op := false, Hn := 25, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1094 : Nat × Nat × Nat := (2, 9, 2)
def r1095 : Rec := { k := 29, l := 3, Ln := 25, Ld := 2, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1095 : Nat × Nat × Nat := (2, 10, 2)
def r1096 : Rec := { k := 29, l := 3, Ln := 14, Ld := 1, op := false, Hn := 29, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 44, J := -3 }
def rt1096 : Nat × Nat × Nat := (4, 10, 2)
def r1097 : Rec := { k := 30, l := 3, Ln := 29, Ld := 3, op := false, Hn := 32, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -9, J := 1 }
def rt1097 : Nat × Nat × Nat := (2, 7, 2)
def r1098 : Rec := { k := 30, l := 3, Ln := 32, Ld := 3, op := false, Hn := 23, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1098 : Nat × Nat × Nat := (2, 8, 2)
def r1099 : Rec := { k := 30, l := 3, Ln := 23, Ld := 2, op := false, Hn := 25, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1099 : Nat × Nat × Nat := (2, 9, 2)
def r1100 : Rec := { k := 30, l := 3, Ln := 25, Ld := 2, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1100 : Nat × Nat × Nat := (2, 10, 2)
def r1101 : Rec := { k := 30, l := 3, Ln := 14, Ld := 1, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1101 : Nat × Nat × Nat := (3, 11, 2)
def r1102 : Rec := { k := 31, l := 3, Ln := 10, Ld := 1, op := false, Hn := 11, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1102 : Nat × Nat × Nat := (3, 16, 2)
def r1103 : Rec := { k := 31, l := 3, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1103 : Nat × Nat × Nat := (3, 16, 2)
def r1104 : Rec := { k := 31, l := 3, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 13, J := -1 }
def rt1104 : Nat × Nat × Nat := (3, 15, 2)
def r1105 : Rec := { k := 31, l := 3, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1105 : Nat × Nat × Nat := (3, 14, 2)
def r1106 : Rec := { k := 31, l := 3, Ln := 14, Ld := 1, op := false, Hn := 31, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1106 : Nat × Nat × Nat := (3, 12, 2)
def r1107 : Rec := { k := 32, l := 3, Ln := 31, Ld := 3, op := false, Hn := 23, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1107 : Nat × Nat × Nat := (2, 8, 2)
def r1108 : Rec := { k := 32, l := 3, Ln := 23, Ld := 2, op := false, Hn := 25, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1108 : Nat × Nat × Nat := (2, 9, 2)
def r1109 : Rec := { k := 32, l := 3, Ln := 25, Ld := 2, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1109 : Nat × Nat × Nat := (2, 10, 2)
def r1110 : Rec := { k := 32, l := 3, Ln := 14, Ld := 1, op := false, Hn := 16, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1110 : Nat × Nat × Nat := (3, 13, 2)
def r1111 : Rec := { k := 33, l := 3, Ln := 32, Ld := 3, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -10, J := 1 }
def rt1111 : Nat × Nat × Nat := (2, 8, 2)
def r1112 : Rec := { k := 33, l := 3, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 13, J := -1 }
def rt1112 : Nat × Nat × Nat := (3, 17, 2)
def r1113 : Rec := { k := 33, l := 3, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1113 : Nat × Nat × Nat := (3, 16, 2)
def r1114 : Rec := { k := 33, l := 3, Ln := 14, Ld := 1, op := false, Hn := 16, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1114 : Nat × Nat × Nat := (3, 14, 2)
def r1115 : Rec := { k := 33, l := 3, Ln := 16, Ld := 1, op := false, Hn := 33, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 50, J := -3 }
def rt1115 : Nat × Nat × Nat := (4, 12, 2)
def r1116 : Rec := { k := 34, l := 3, Ln := 11, Ld := 1, op := false, Hn := 12, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 12, J := -1 }
def rt1116 : Nat × Nat × Nat := (3, 19, 2)
def r1117 : Rec := { k := 34, l := 3, Ln := 12, Ld := 1, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 13, J := -1 }
def rt1117 : Nat × Nat × Nat := (3, 18, 2)
def r1118 : Rec := { k := 34, l := 3, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1118 : Nat × Nat × Nat := (3, 17, 2)
def r1119 : Rec := { k := 34, l := 3, Ln := 14, Ld := 1, op := false, Hn := 46, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -13, J := 1 }
def rt1119 : Nat × Nat × Nat := (2, 11, 2)
def r1120 : Rec := { k := 34, l := 3, Ln := 46, Ld := 3, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -15, J := 1 }
def rt1120 : Nat × Nat × Nat := (2, 13, 2)
def r1121 : Rec := { k := 35, l := 3, Ln := 34, Ld := 3, op := false, Hn := 51, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1121 : Nat × Nat × Nat := (2, 9, 2)
def r1122 : Rec := { k := 35, l := 3, Ln := 51, Ld := 4, op := false, Hn := 41, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 3 }
def rt1122 : Nat × Nat × Nat := (1, 2, 2)
def r1123 : Rec := { k := 35, l := 3, Ln := 41, Ld := 3, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -13, J := 1 }
def rt1123 : Nat × Nat × Nat := (2, 11, 2)
def r1124 : Rec := { k := 35, l := 3, Ln := 15, Ld := 1, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1124 : Nat × Nat × Nat := (2, 12, 2)
def r1125 : Rec := { k := 35, l := 3, Ln := 17, Ld := 1, op := false, Hn := 35, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 18, J := -1 }
def rt1125 : Nat × Nat × Nat := (3, 14, 2)
def r1126 : Rec := { k := 36, l := 3, Ln := 35, Ld := 3, op := false, Hn := 13, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -11, J := 1 }
def rt1126 : Nat × Nat × Nat := (2, 9, 2)
def r1127 : Rec := { k := 36, l := 3, Ln := 13, Ld := 1, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1127 : Nat × Nat × Nat := (3, 19, 2)
def r1128 : Rec := { k := 36, l := 3, Ln := 14, Ld := 1, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1128 : Nat × Nat × Nat := (3, 17, 2)
def r1129 : Rec := { k := 36, l := 3, Ln := 15, Ld := 1, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 17, J := -1 }
def rt1129 : Nat × Nat × Nat := (3, 16, 2)
def r1130 : Rec := { k := 36, l := 3, Ln := 17, Ld := 1, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 18, J := -1 }
def rt1130 : Nat × Nat × Nat := (3, 15, 2)
def r1131 : Rec := { k := 37, l := 3, Ln := 12, Ld := 1, op := false, Hn := 27, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 14, J := -1 }
def rt1131 : Nat × Nat × Nat := (3, 20, 2)
def r1132 : Rec := { k := 37, l := 3, Ln := 27, Ld := 2, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -13, J := 1 }
def rt1132 : Nat × Nat × Nat := (2, 11, 2)
def r1133 : Rec := { k := 37, l := 3, Ln := 15, Ld := 1, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 17, J := -1 }
def rt1133 : Nat × Nat × Nat := (3, 17, 2)
def r1134 : Rec := { k := 37, l := 3, Ln := 17, Ld := 1, op := false, Hn := 37, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1134 : Nat × Nat × Nat := (2, 14, 2)
def r1135 : Rec := { k := 38, l := 3, Ln := 37, Ld := 3, op := false, Hn := 14, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1135 : Nat × Nat × Nat := (2, 10, 2)
def r1136 : Rec := { k := 38, l := 3, Ln := 14, Ld := 1, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1136 : Nat × Nat × Nat := (3, 19, 2)
def r1137 : Rec := { k := 38, l := 3, Ln := 15, Ld := 1, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 17, J := -1 }
def rt1137 : Nat × Nat × Nat := (3, 18, 2)
def r1138 : Rec := { k := 38, l := 3, Ln := 17, Ld := 1, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1138 : Nat × Nat × Nat := (2, 14, 2)
def r1139 : Rec := { k := 39, l := 3, Ln := 38, Ld := 3, op := false, Hn := 43, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -12, J := 1 }
def rt1139 : Nat × Nat × Nat := (2, 10, 2)
def r1140 : Rec := { k := 39, l := 3, Ln := 43, Ld := 3, op := false, Hn := 16, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1140 : Nat × Nat × Nat := (2, 12, 2)
def r1141 : Rec := { k := 39, l := 3, Ln := 16, Ld := 1, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 18, J := -1 }
def rt1141 : Nat × Nat × Nat := (3, 18, 2)
def r1142 : Rec := { k := 39, l := 3, Ln := 18, Ld := 1, op := false, Hn := 39, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 20, J := -1 }
def rt1142 : Nat × Nat × Nat := (3, 16, 2)
def r1143 : Rec := { k := 40, l := 3, Ln := 13, Ld := 1, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := 15, J := -1 }
def rt1143 : Nat × Nat × Nat := (3, 22, 2)
def r1144 : Rec := { k := 40, l := 3, Ln := 15, Ld := 1, op := false, Hn := 33, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := 17, J := -1 }
def rt1144 : Nat × Nat × Nat := (3, 20, 2)
def r1145 : Rec := { k := 40, l := 3, Ln := 33, Ld := 2, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1145 : Nat × Nat × Nat := (2, 14, 2)
def r1146 : Rec := { k := 40, l := 3, Ln := 19, Ld := 1, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 20, J := -1 }
def rt1146 : Nat × Nat × Nat := (3, 17, 2)
def r1147 : Rec := { k := 41, l := 3, Ln := 40, Ld := 3, op := false, Hn := 15, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -13, J := 1 }
def rt1147 : Nat × Nat × Nat := (2, 11, 2)
def r1148 : Rec := { k := 41, l := 3, Ln := 15, Ld := 1, op := false, Hn := 33, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1148 : Nat × Nat × Nat := (2, 12, 2)
def r1149 : Rec := { k := 41, l := 3, Ln := 33, Ld := 2, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1149 : Nat × Nat × Nat := (2, 14, 2)
def r1150 : Rec := { k := 41, l := 3, Ln := 19, Ld := 1, op := false, Hn := 41, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1150 : Nat × Nat × Nat := (2, 16, 2)
def r1151 : Rec := { k := 42, l := 3, Ln := 41, Ld := 3, op := false, Hn := 31, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -13, J := 1 }
def rt1151 : Nat × Nat × Nat := (2, 11, 2)
def r1152 : Rec := { k := 42, l := 3, Ln := 31, Ld := 2, op := false, Hn := 35, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -15, J := 1 }
def rt1152 : Nat × Nat × Nat := (2, 13, 2)
def r1153 : Rec := { k := 42, l := 3, Ln := 35, Ld := 2, op := false, Hn := 61, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1153 : Nat × Nat × Nat := (2, 15, 2)
def r1154 : Rec := { k := 42, l := 3, Ln := 61, Ld := 3, op := false, Hn := 21, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1154 : Nat × Nat × Nat := (2, 18, 2)
def r1155 : Rec := { k := 43, l := 3, Ln := 14, Ld := 1, op := false, Hn := 16, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 16, J := -1 }
def rt1155 : Nat × Nat × Nat := (3, 24, 2)
def r1156 : Rec := { k := 43, l := 3, Ln := 16, Ld := 1, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 18, J := -1 }
def rt1156 : Nat × Nat × Nat := (3, 22, 2)
def r1157 : Rec := { k := 43, l := 3, Ln := 18, Ld := 1, op := false, Hn := 41, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1157 : Nat × Nat × Nat := (2, 15, 2)
def r1158 : Rec := { k := 43, l := 3, Ln := 41, Ld := 2, op := false, Hn := 43, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1158 : Nat × Nat × Nat := (2, 18, 2)
def r1159 : Rec := { k := 44, l := 3, Ln := 43, Ld := 3, op := false, Hn := 33, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1159 : Nat × Nat × Nat := (2, 12, 2)
def r1160 : Rec := { k := 44, l := 3, Ln := 33, Ld := 2, op := false, Hn := 56, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1160 : Nat × Nat × Nat := (2, 14, 2)
def r1161 : Rec := { k := 44, l := 3, Ln := 56, Ld := 3, op := false, Hn := 22, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1161 : Nat × Nat × Nat := (2, 16, 2)
def r1162 : Rec := { k := 45, l := 3, Ln := 44, Ld := 3, op := false, Hn := 67, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1162 : Nat × Nat × Nat := (2, 12, 2)
def r1163 : Rec := { k := 45, l := 3, Ln := 67, Ld := 4, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 3 }
def rt1163 : Nat × Nat × Nat := (1, 4, 2)
def r1164 : Rec := { k := 45, l := 3, Ln := 18, Ld := 1, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 20, J := -1 }
def rt1164 : Nat × Nat × Nat := (3, 22, 2)
def r1165 : Rec := { k := 45, l := 3, Ln := 20, Ld := 1, op := false, Hn := 45, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1165 : Nat × Nat × Nat := (2, 16, 2)
def r1166 : Rec := { k := 46, l := 3, Ln := 15, Ld := 1, op := false, Hn := 17, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -14, J := 1 }
def rt1166 : Nat × Nat × Nat := (2, 12, 2)
def r1167 : Rec := { k := 46, l := 3, Ln := 17, Ld := 1, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1167 : Nat × Nat × Nat := (2, 14, 2)
def r1168 : Rec := { k := 46, l := 3, Ln := 19, Ld := 1, op := false, Hn := 65, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1168 : Nat × Nat × Nat := (2, 16, 2)
def r1169 : Rec := { k := 46, l := 3, Ln := 65, Ld := 3, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -108, J := 5 }
def rt1169 : Nat × Nat × Nat := (0, 16, 2)
def r1170 : Rec := { k := 47, l := 3, Ln := 46, Ld := 3, op := false, Hn := 53, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -15, J := 1 }
def rt1170 : Nat × Nat × Nat := (2, 13, 2)
def r1171 : Rec := { k := 47, l := 3, Ln := 53, Ld := 3, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1171 : Nat × Nat × Nat := (2, 15, 2)
def r1172 : Rec := { k := 47, l := 3, Ln := 20, Ld := 1, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1172 : Nat × Nat × Nat := (2, 17, 2)
def r1173 : Rec := { k := 47, l := 3, Ln := 23, Ld := 1, op := false, Hn := 47, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 24, J := -1 }
def rt1173 : Nat × Nat × Nat := (3, 20, 2)
def r1174 : Rec := { k := 48, l := 3, Ln := 47, Ld := 3, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -15, J := 1 }
def rt1174 : Nat × Nat × Nat := (2, 13, 2)
def r1175 : Rec := { k := 48, l := 3, Ln := 18, Ld := 1, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 20, J := -1 }
def rt1175 : Nat × Nat × Nat := (3, 25, 2)
def r1176 : Rec := { k := 48, l := 3, Ln := 20, Ld := 1, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1176 : Nat × Nat × Nat := (2, 17, 2)
def r1177 : Rec := { k := 48, l := 3, Ln := 23, Ld := 1, op := false, Hn := 24, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 24, J := -1 }
def rt1177 : Nat × Nat × Nat := (3, 21, 2)
def r1178 : Rec := { k := 49, l := 3, Ln := 16, Ld := 1, op := false, Hn := 18, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 18, J := -1 }
def rt1178 : Nat × Nat × Nat := (3, 28, 2)
def r1179 : Rec := { k := 49, l := 3, Ln := 18, Ld := 1, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 20, J := -1 }
def rt1179 : Nat × Nat × Nat := (3, 26, 2)
def r1180 : Rec := { k := 49, l := 3, Ln := 20, Ld := 1, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1180 : Nat × Nat × Nat := (2, 17, 2)
def r1181 : Rec := { k := 49, l := 3, Ln := 23, Ld := 1, op := false, Hn := 49, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1181 : Nat × Nat × Nat := (2, 20, 2)
def r1182 : Rec := { k := 50, l := 3, Ln := 49, Ld := 3, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1182 : Nat × Nat × Nat := (2, 14, 2)
def r1183 : Rec := { k := 50, l := 3, Ln := 19, Ld := 1, op := false, Hn := 64, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1183 : Nat × Nat × Nat := (2, 16, 2)
def r1184 : Rec := { k := 50, l := 3, Ln := 64, Ld := 3, op := false, Hn := 25, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1184 : Nat × Nat × Nat := (2, 19, 2)
def r1185 : Rec := { k := 51, l := 3, Ln := 50, Ld := 3, op := false, Hn := 19, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1185 : Nat × Nat × Nat := (2, 14, 2)
def r1186 : Rec := { k := 51, l := 3, Ln := 19, Ld := 1, op := false, Hn := 64, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1186 : Nat × Nat × Nat := (2, 16, 2)
def r1187 : Rec := { k := 51, l := 3, Ln := 64, Ld := 3, op := false, Hn := 76, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1187 : Nat × Nat × Nat := (2, 19, 2)
def r1188 : Rec := { k := 51, l := 3, Ln := 76, Ld := 3, op := false, Hn := 51, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 26, J := -1 }
def rt1188 : Nat × Nat × Nat := (3, 22, 2)
def r1189 : Rec := { k := 52, l := 3, Ln := 17, Ld := 1, op := false, Hn := 58, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -16, J := 1 }
def rt1189 : Nat × Nat × Nat := (2, 14, 2)
def r1190 : Rec := { k := 52, l := 3, Ln := 58, Ld := 3, op := false, Hn := 67, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1190 : Nat × Nat × Nat := (2, 17, 2)
def r1191 : Rec := { k := 52, l := 3, Ln := 67, Ld := 3, op := false, Hn := 26, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1191 : Nat × Nat × Nat := (2, 20, 2)
def r1192 : Rec := { k := 53, l := 3, Ln := 52, Ld := 3, op := false, Hn := 20, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1192 : Nat × Nat × Nat := (2, 15, 2)
def r1193 : Rec := { k := 53, l := 3, Ln := 20, Ld := 1, op := false, Hn := 45, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1193 : Nat × Nat × Nat := (2, 17, 2)
def r1194 : Rec := { k := 53, l := 3, Ln := 45, Ld := 2, op := false, Hn := 53, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1194 : Nat × Nat × Nat := (2, 20, 2)
def r1195 : Rec := { k := 54, l := 3, Ln := 53, Ld := 3, op := false, Hn := 41, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1195 : Nat × Nat × Nat := (2, 15, 2)
def r1196 : Rec := { k := 54, l := 3, Ln := 41, Ld := 2, op := false, Hn := 71, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1196 : Nat × Nat × Nat := (2, 18, 2)
def r1197 : Rec := { k := 54, l := 3, Ln := 71, Ld := 3, op := false, Hn := 27, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1197 : Nat × Nat × Nat := (2, 21, 2)
def r1198 : Rec := { k := 55, l := 3, Ln := 18, Ld := 1, op := false, Hn := 41, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -17, J := 1 }
def rt1198 : Nat × Nat × Nat := (2, 15, 2)
def r1199 : Rec := { k := 55, l := 3, Ln := 41, Ld := 2, op := false, Hn := 71, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1199 : Nat × Nat × Nat := (2, 18, 2)
def r1200 : Rec := { k := 55, l := 3, Ln := 71, Ld := 3, op := false, Hn := 55, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1200 : Nat × Nat × Nat := (2, 21, 2)
def r1201 : Rec := { k := 56, l := 3, Ln := 55, Ld := 3, op := false, Hn := 64, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1201 : Nat × Nat × Nat := (2, 16, 2)
def r1202 : Rec := { k := 56, l := 3, Ln := 64, Ld := 3, op := false, Hn := 25, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1202 : Nat × Nat × Nat := (2, 19, 2)
def r1203 : Rec := { k := 56, l := 3, Ln := 25, Ld := 1, op := false, Hn := 28, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1203 : Nat × Nat × Nat := (2, 22, 2)
def r1204 : Rec := { k := 57, l := 3, Ln := 56, Ld := 3, op := false, Hn := 65, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1204 : Nat × Nat × Nat := (2, 16, 2)
def r1205 : Rec := { k := 57, l := 3, Ln := 65, Ld := 3, op := false, Hn := 25, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1205 : Nat × Nat × Nat := (2, 19, 2)
def r1206 : Rec := { k := 57, l := 3, Ln := 25, Ld := 1, op := false, Hn := 57, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1206 : Nat × Nat × Nat := (2, 22, 2)
def r1207 : Rec := { k := 58, l := 3, Ln := 19, Ld := 1, op := false, Hn := 22, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -18, J := 1 }
def rt1207 : Nat × Nat × Nat := (2, 16, 2)
def r1208 : Rec := { k := 58, l := 3, Ln := 22, Ld := 1, op := false, Hn := 25, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1208 : Nat × Nat × Nat := (2, 19, 2)
def r1209 : Rec := { k := 58, l := 3, Ln := 25, Ld := 1, op := false, Hn := 29, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1209 : Nat × Nat × Nat := (2, 22, 2)
def r1210 : Rec := { k := 59, l := 3, Ln := 58, Ld := 3, op := false, Hn := 45, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1210 : Nat × Nat × Nat := (2, 17, 2)
def r1211 : Rec := { k := 59, l := 3, Ln := 45, Ld := 2, op := false, Hn := 26, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1211 : Nat × Nat × Nat := (2, 20, 2)
def r1212 : Rec := { k := 59, l := 3, Ln := 26, Ld := 1, op := false, Hn := 59, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1212 : Nat × Nat × Nat := (2, 22, 2)
def r1213 : Rec := { k := 60, l := 3, Ln := 59, Ld := 3, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1213 : Nat × Nat × Nat := (2, 17, 2)
def r1214 : Rec := { k := 60, l := 3, Ln := 23, Ld := 1, op := false, Hn := 79, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1214 : Nat × Nat × Nat := (2, 20, 2)
def r1215 : Rec := { k := 60, l := 3, Ln := 79, Ld := 3, op := false, Hn := 30, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1215 : Nat × Nat × Nat := (2, 24, 2)
def r1216 : Rec := { k := 61, l := 3, Ln := 20, Ld := 1, op := false, Hn := 23, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -19, J := 1 }
def rt1216 : Nat × Nat × Nat := (2, 17, 2)
def r1217 : Rec := { k := 61, l := 3, Ln := 23, Ld := 1, op := false, Hn := 79, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1217 : Nat × Nat × Nat := (2, 20, 2)
def r1218 : Rec := { k := 61, l := 3, Ln := 79, Ld := 3, op := false, Hn := 61, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1218 : Nat × Nat × Nat := (2, 24, 2)
def r1219 : Rec := { k := 62, l := 3, Ln := 61, Ld := 3, op := false, Hn := 24, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1219 : Nat × Nat × Nat := (2, 18, 2)
def r1220 : Rec := { k := 62, l := 3, Ln := 24, Ld := 1, op := false, Hn := 83, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1220 : Nat × Nat × Nat := (2, 21, 2)
def r1221 : Rec := { k := 62, l := 3, Ln := 83, Ld := 3, op := false, Hn := 31, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1221 : Nat × Nat × Nat := (2, 25, 2)
def r1222 : Rec := { k := 63, l := 3, Ln := 62, Ld := 3, op := false, Hn := 24, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1222 : Nat × Nat × Nat := (2, 18, 2)
def r1223 : Rec := { k := 63, l := 3, Ln := 24, Ld := 1, op := false, Hn := 55, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1223 : Nat × Nat × Nat := (2, 21, 2)
def r1224 : Rec := { k := 63, l := 3, Ln := 55, Ld := 2, op := false, Hn := 63, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1224 : Nat × Nat × Nat := (2, 25, 2)
def r1225 : Rec := { k := 64, l := 3, Ln := 21, Ld := 1, op := false, Hn := 97, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -20, J := 1 }
def rt1225 : Nat × Nat × Nat := (2, 18, 2)
def r1226 : Rec := { k := 64, l := 3, Ln := 97, Ld := 4, op := false, Hn := 57, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1226 : Nat × Nat × Nat := (2, 22, 2)
def r1227 : Rec := { k := 64, l := 3, Ln := 57, Ld := 2, op := false, Hn := 32, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1227 : Nat × Nat × Nat := (2, 26, 2)
def r1228 : Rec := { k := 65, l := 3, Ln := 64, Ld := 3, op := false, Hn := 25, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1228 : Nat × Nat × Nat := (2, 19, 2)
def r1229 : Rec := { k := 65, l := 3, Ln := 25, Ld := 1, op := false, Hn := 29, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1229 : Nat × Nat × Nat := (2, 22, 2)
def r1230 : Rec := { k := 65, l := 3, Ln := 29, Ld := 1, op := false, Hn := 65, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1230 : Nat × Nat × Nat := (2, 26, 2)
def r1231 : Rec := { k := 66, l := 3, Ln := 65, Ld := 3, op := false, Hn := 76, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1231 : Nat × Nat × Nat := (2, 19, 2)
def r1232 : Rec := { k := 66, l := 3, Ln := 76, Ld := 3, op := false, Hn := 30, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -25, J := 1 }
def rt1232 : Nat × Nat × Nat := (2, 23, 2)
def r1233 : Rec := { k := 66, l := 3, Ln := 30, Ld := 1, op := false, Hn := 33, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1233 : Nat × Nat × Nat := (2, 26, 2)
def r1234 : Rec := { k := 67, l := 3, Ln := 22, Ld := 1, op := false, Hn := 51, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -21, J := 1 }
def rt1234 : Nat × Nat × Nat := (2, 19, 2)
def r1235 : Rec := { k := 67, l := 3, Ln := 51, Ld := 2, op := false, Hn := 30, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -25, J := 1 }
def rt1235 : Nat × Nat × Nat := (2, 23, 2)
def r1236 : Rec := { k := 67, l := 3, Ln := 30, Ld := 1, op := false, Hn := 67, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1236 : Nat × Nat × Nat := (2, 26, 2)
def r1237 : Rec := { k := 68, l := 3, Ln := 67, Ld := 3, op := false, Hn := 105, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1237 : Nat × Nat × Nat := (2, 20, 2)
def r1238 : Rec := { k := 68, l := 3, Ln := 105, Ld := 4, op := false, Hn := 31, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1238 : Nat × Nat × Nat := (2, 24, 2)
def r1239 : Rec := { k := 68, l := 3, Ln := 31, Ld := 1, op := false, Hn := 34, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1239 : Nat × Nat × Nat := (2, 28, 2)
def r1240 : Rec := { k := 69, l := 3, Ln := 68, Ld := 3, op := false, Hn := 53, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1240 : Nat × Nat × Nat := (2, 20, 2)
def r1241 : Rec := { k := 69, l := 3, Ln := 53, Ld := 2, op := false, Hn := 31, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1241 : Nat × Nat × Nat := (2, 24, 2)
def r1242 : Rec := { k := 69, l := 3, Ln := 31, Ld := 1, op := false, Hn := 69, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1242 : Nat × Nat × Nat := (2, 28, 2)
def r1243 : Rec := { k := 70, l := 3, Ln := 23, Ld := 1, op := false, Hn := 107, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -22, J := 1 }
def rt1243 : Nat × Nat × Nat := (2, 20, 2)
def r1244 : Rec := { k := 70, l := 3, Ln := 107, Ld := 4, op := false, Hn := 59, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -80, J := 3 }
def rt1244 : Nat × Nat × Nat := (1, 9, 2)
def r1245 : Rec := { k := 70, l := 3, Ln := 59, Ld := 2, op := false, Hn := 35, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -29, J := 1 }
def rt1245 : Nat × Nat × Nat := (2, 27, 2)
def r1246 : Rec := { k := 71, l := 3, Ln := 70, Ld := 3, op := false, Hn := 55, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1246 : Nat × Nat × Nat := (2, 21, 2)
def r1247 : Rec := { k := 71, l := 3, Ln := 55, Ld := 2, op := false, Hn := 65, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1247 : Nat × Nat × Nat := (2, 25, 2)
def r1248 : Rec := { k := 71, l := 3, Ln := 65, Ld := 2, op := false, Hn := 71, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1248 : Nat × Nat × Nat := (2, 30, 2)
def r1249 : Rec := { k := 72, l := 3, Ln := 71, Ld := 3, op := false, Hn := 28, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1249 : Nat × Nat × Nat := (2, 21, 2)
def r1250 : Rec := { k := 72, l := 3, Ln := 28, Ld := 1, op := false, Hn := 98, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1250 : Nat × Nat × Nat := (2, 25, 2)
def r1251 : Rec := { k := 72, l := 3, Ln := 98, Ld := 3, op := false, Hn := 36, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1251 : Nat × Nat × Nat := (2, 30, 2)
def r1252 : Rec := { k := 73, l := 3, Ln := 24, Ld := 1, op := false, Hn := 28, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -23, J := 1 }
def rt1252 : Nat × Nat × Nat := (2, 21, 2)
def r1253 : Rec := { k := 73, l := 3, Ln := 28, Ld := 1, op := false, Hn := 65, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1253 : Nat × Nat × Nat := (2, 25, 2)
def r1254 : Rec := { k := 73, l := 3, Ln := 65, Ld := 2, op := false, Hn := 73, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1254 : Nat × Nat × Nat := (2, 30, 2)
def r1255 : Rec := { k := 74, l := 3, Ln := 73, Ld := 3, op := false, Hn := 115, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1255 : Nat × Nat × Nat := (2, 22, 2)
def r1256 : Rec := { k := 74, l := 3, Ln := 115, Ld := 4, op := false, Hn := 32, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -86, J := 3 }
def rt1256 : Nat × Nat × Nat := (1, 11, 2)
def r1257 : Rec := { k := 74, l := 3, Ln := 32, Ld := 1, op := false, Hn := 37, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1257 : Nat × Nat × Nat := (2, 28, 2)
def r1258 : Rec := { k := 75, l := 3, Ln := 74, Ld := 3, op := false, Hn := 29, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1258 : Nat × Nat × Nat := (2, 22, 2)
def r1259 : Rec := { k := 75, l := 3, Ln := 29, Ld := 1, op := false, Hn := 34, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1259 : Nat × Nat × Nat := (2, 26, 2)
def r1260 : Rec := { k := 75, l := 3, Ln := 34, Ld := 1, op := false, Hn := 75, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1260 : Nat × Nat × Nat := (2, 30, 2)
def r1261 : Rec := { k := 76, l := 3, Ln := 25, Ld := 1, op := false, Hn := 29, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -24, J := 1 }
def rt1261 : Nat × Nat × Nat := (2, 22, 2)
def r1262 : Rec := { k := 76, l := 3, Ln := 29, Ld := 1, op := false, Hn := 34, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1262 : Nat × Nat × Nat := (2, 26, 2)
def r1263 : Rec := { k := 76, l := 3, Ln := 34, Ld := 1, op := false, Hn := 38, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1263 : Nat × Nat × Nat := (2, 30, 2)
def r1264 : Rec := { k := 77, l := 3, Ln := 76, Ld := 3, op := false, Hn := 30, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -25, J := 1 }
def rt1264 : Nat × Nat × Nat := (2, 23, 2)
def r1265 : Rec := { k := 77, l := 3, Ln := 30, Ld := 1, op := false, Hn := 35, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -29, J := 1 }
def rt1265 : Nat × Nat × Nat := (2, 27, 2)
def r1266 : Rec := { k := 77, l := 3, Ln := 35, Ld := 1, op := false, Hn := 77, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1266 : Nat × Nat × Nat := (2, 32, 2)
def r1267 : Rec := { k := 78, l := 3, Ln := 77, Ld := 3, op := false, Hn := 121, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -25, J := 1 }
def rt1267 : Nat × Nat × Nat := (2, 23, 2)
def r1268 : Rec := { k := 78, l := 3, Ln := 121, Ld := 4, op := false, Hn := 36, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1268 : Nat × Nat × Nat := (2, 28, 2)
def r1269 : Rec := { k := 78, l := 3, Ln := 36, Ld := 1, op := false, Hn := 39, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1269 : Nat × Nat × Nat := (2, 32, 2)
def r1270 : Rec := { k := 79, l := 3, Ln := 26, Ld := 1, op := false, Hn := 61, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -25, J := 1 }
def rt1270 : Nat × Nat × Nat := (2, 23, 2)
def r1271 : Rec := { k := 79, l := 3, Ln := 61, Ld := 2, op := false, Hn := 36, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1271 : Nat × Nat × Nat := (2, 28, 2)
def r1272 : Rec := { k := 79, l := 3, Ln := 36, Ld := 1, op := false, Hn := 79, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1272 : Nat × Nat × Nat := (2, 32, 2)
def r1273 : Rec := { k := 80, l := 3, Ln := 79, Ld := 3, op := false, Hn := 31, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1273 : Nat × Nat × Nat := (2, 24, 2)
def r1274 : Rec := { k := 80, l := 3, Ln := 31, Ld := 1, op := false, Hn := 109, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1274 : Nat × Nat × Nat := (2, 28, 2)
def r1275 : Rec := { k := 80, l := 3, Ln := 109, Ld := 3, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1275 : Nat × Nat × Nat := (2, 34, 2)
def r1276 : Rec := { k := 81, l := 3, Ln := 80, Ld := 3, op := false, Hn := 63, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1276 : Nat × Nat × Nat := (2, 24, 2)
def r1277 : Rec := { k := 81, l := 3, Ln := 63, Ld := 2, op := false, Hn := 75, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -31, J := 1 }
def rt1277 : Nat × Nat × Nat := (2, 29, 2)
def r1278 : Rec := { k := 81, l := 3, Ln := 75, Ld := 2, op := false, Hn := 81, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -112, J := 3 }
def rt1278 : Nat × Nat × Nat := (1, 30, 2)
def r1279 : Rec := { k := 82, l := 3, Ln := 27, Ld := 1, op := false, Hn := 95, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -26, J := 1 }
def rt1279 : Nat × Nat × Nat := (2, 24, 2)
def r1280 : Rec := { k := 82, l := 3, Ln := 95, Ld := 3, op := false, Hn := 75, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -31, J := 1 }
def rt1280 : Nat × Nat × Nat := (2, 29, 2)
def r1281 : Rec := { k := 82, l := 3, Ln := 75, Ld := 2, op := false, Hn := 41, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -112, J := 3 }
def rt1281 : Nat × Nat × Nat := (1, 29, 2)
def r1282 : Rec := { k := 83, l := 3, Ln := 82, Ld := 3, op := false, Hn := 65, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1282 : Nat × Nat × Nat := (2, 25, 2)
def r1283 : Rec := { k := 83, l := 3, Ln := 65, Ld := 2, op := false, Hn := 39, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1283 : Nat × Nat × Nat := (2, 30, 2)
def r1284 : Rec := { k := 83, l := 3, Ln := 39, Ld := 1, op := false, Hn := 83, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1284 : Nat × Nat × Nat := (2, 36, 2)
def r1285 : Rec := { k := 84, l := 3, Ln := 83, Ld := 3, op := false, Hn := 131, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1285 : Nat × Nat × Nat := (2, 25, 2)
def r1286 : Rec := { k := 84, l := 3, Ln := 131, Ld := 4, op := false, Hn := 109, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -98, J := 3 }
def rt1286 : Nat × Nat × Nat := (1, 13, 2)
def r1287 : Rec := { k := 84, l := 3, Ln := 109, Ld := 3, op := false, Hn := 42, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1287 : Nat × Nat × Nat := (2, 34, 2)
def r1288 : Rec := { k := 85, l := 3, Ln := 28, Ld := 1, op := false, Hn := 33, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -27, J := 1 }
def rt1288 : Nat × Nat × Nat := (2, 25, 2)
def r1289 : Rec := { k := 85, l := 3, Ln := 33, Ld := 1, op := false, Hn := 39, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1289 : Nat × Nat × Nat := (2, 30, 2)
def r1290 : Rec := { k := 85, l := 3, Ln := 39, Ld := 1, op := false, Hn := 85, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1290 : Nat × Nat × Nat := (2, 36, 2)
def r1291 : Rec := { k := 86, l := 3, Ln := 85, Ld := 3, op := false, Hn := 101, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1291 : Nat × Nat × Nat := (2, 26, 2)
def r1292 : Rec := { k := 86, l := 3, Ln := 101, Ld := 3, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1292 : Nat × Nat × Nat := (2, 31, 2)
def r1293 : Rec := { k := 86, l := 3, Ln := 40, Ld := 1, op := false, Hn := 43, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1293 : Nat × Nat × Nat := (2, 36, 2)
def r1294 : Rec := { k := 87, l := 3, Ln := 86, Ld := 3, op := false, Hn := 34, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1294 : Nat × Nat × Nat := (2, 26, 2)
def r1295 : Rec := { k := 87, l := 3, Ln := 34, Ld := 1, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1295 : Nat × Nat × Nat := (2, 31, 2)
def r1296 : Rec := { k := 87, l := 3, Ln := 40, Ld := 1, op := false, Hn := 87, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1296 : Nat × Nat × Nat := (2, 36, 2)
def r1297 : Rec := { k := 88, l := 3, Ln := 29, Ld := 1, op := false, Hn := 34, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -28, J := 1 }
def rt1297 : Nat × Nat × Nat := (2, 26, 2)
def r1298 : Rec := { k := 88, l := 3, Ln := 34, Ld := 1, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1298 : Nat × Nat × Nat := (2, 31, 2)
def r1299 : Rec := { k := 88, l := 3, Ln := 40, Ld := 1, op := false, Hn := 44, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1299 : Nat × Nat × Nat := (2, 36, 2)
def r1300 : Rec := { k := 89, l := 3, Ln := 88, Ld := 3, op := false, Hn := 35, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -29, J := 1 }
def rt1300 : Nat × Nat × Nat := (2, 27, 2)
def r1301 : Rec := { k := 89, l := 3, Ln := 35, Ld := 1, op := false, Hn := 83, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1301 : Nat × Nat × Nat := (2, 32, 2)
def r1302 : Rec := { k := 89, l := 3, Ln := 83, Ld := 2, op := false, Hn := 89, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -124, J := 3 }
def rt1302 : Nat × Nat × Nat := (1, 34, 2)
def r1303 : Rec := { k := 90, l := 3, Ln := 89, Ld := 3, op := false, Hn := 35, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -29, J := 1 }
def rt1303 : Nat × Nat × Nat := (2, 27, 2)
def r1304 : Rec := { k := 90, l := 3, Ln := 35, Ld := 1, op := false, Hn := 124, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1304 : Nat × Nat × Nat := (2, 32, 2)
def r1305 : Rec := { k := 90, l := 3, Ln := 124, Ld := 3, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -206, J := 5 }
def rt1305 : Nat × Nat × Nat := (0, 26, 2)
def r1306 : Rec := { k := 91, l := 3, Ln := 30, Ld := 1, op := false, Hn := 106, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -29, J := 1 }
def rt1306 : Nat × Nat × Nat := (2, 27, 2)
def r1307 : Rec := { k := 91, l := 3, Ln := 106, Ld := 3, op := false, Hn := 127, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -35, J := 1 }
def rt1307 : Nat × Nat × Nat := (2, 33, 2)
def r1308 : Rec := { k := 91, l := 3, Ln := 127, Ld := 3, op := false, Hn := 91, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1308 : Nat × Nat × Nat := (2, 40, 2)
def r1309 : Rec := { k := 92, l := 3, Ln := 91, Ld := 3, op := false, Hn := 36, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1309 : Nat × Nat × Nat := (2, 28, 2)
def r1310 : Rec := { k := 92, l := 3, Ln := 36, Ld := 1, op := false, Hn := 128, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -35, J := 1 }
def rt1310 : Nat × Nat × Nat := (2, 33, 2)
def r1311 : Rec := { k := 92, l := 3, Ln := 128, Ld := 3, op := false, Hn := 46, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1311 : Nat × Nat × Nat := (2, 40, 2)
def r1312 : Rec := { k := 93, l := 3, Ln := 92, Ld := 3, op := false, Hn := 73, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1312 : Nat × Nat × Nat := (2, 28, 2)
def r1313 : Rec := { k := 93, l := 3, Ln := 73, Ld := 2, op := false, Hn := 44, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1313 : Nat × Nat × Nat := (2, 34, 2)
def r1314 : Rec := { k := 93, l := 3, Ln := 44, Ld := 1, op := false, Hn := 93, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1314 : Nat × Nat × Nat := (2, 40, 2)
def r1315 : Rec := { k := 94, l := 3, Ln := 31, Ld := 1, op := false, Hn := 73, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -30, J := 1 }
def rt1315 : Nat × Nat × Nat := (2, 28, 2)
def r1316 : Rec := { k := 94, l := 3, Ln := 73, Ld := 2, op := false, Hn := 131, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1316 : Nat × Nat × Nat := (2, 34, 2)
def r1317 : Rec := { k := 94, l := 3, Ln := 131, Ld := 3, op := false, Hn := 47, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -218, J := 5 }
def rt1317 : Nat × Nat × Nat := (0, 30, 2)
def r1318 : Rec := { k := 95, l := 3, Ln := 94, Ld := 3, op := false, Hn := 112, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -31, J := 1 }
def rt1318 : Nat × Nat × Nat := (2, 29, 2)
def r1319 : Rec := { k := 95, l := 3, Ln := 112, Ld := 3, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -37, J := 1 }
def rt1319 : Nat × Nat × Nat := (2, 35, 2)
def r1320 : Rec := { k := 95, l := 3, Ln := 45, Ld := 1, op := false, Hn := 95, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1320 : Nat × Nat × Nat := (2, 42, 2)
def r1321 : Rec := { k := 96, l := 3, Ln := 95, Ld := 3, op := false, Hn := 113, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -31, J := 1 }
def rt1321 : Nat × Nat × Nat := (2, 29, 2)
def r1322 : Rec := { k := 96, l := 3, Ln := 113, Ld := 3, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -37, J := 1 }
def rt1322 : Nat × Nat × Nat := (2, 35, 2)
def r1323 : Rec := { k := 96, l := 3, Ln := 45, Ld := 1, op := false, Hn := 48, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1323 : Nat × Nat × Nat := (2, 42, 2)
def r1324 : Rec := { k := 97, l := 3, Ln := 32, Ld := 1, op := false, Hn := 38, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -31, J := 1 }
def rt1324 : Nat × Nat × Nat := (2, 29, 2)
def r1325 : Rec := { k := 97, l := 3, Ln := 38, Ld := 1, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -37, J := 1 }
def rt1325 : Nat × Nat × Nat := (2, 35, 2)
def r1326 : Rec := { k := 97, l := 3, Ln := 45, Ld := 1, op := false, Hn := 97, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1326 : Nat × Nat × Nat := (2, 42, 2)
def r1327 : Rec := { k := 98, l := 3, Ln := 97, Ld := 3, op := false, Hn := 77, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1327 : Nat × Nat × Nat := (2, 30, 2)
def r1328 : Rec := { k := 98, l := 3, Ln := 77, Ld := 2, op := false, Hn := 46, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1328 : Nat × Nat × Nat := (2, 36, 2)
def r1329 : Rec := { k := 98, l := 3, Ln := 46, Ld := 1, op := false, Hn := 49, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1329 : Nat × Nat × Nat := (2, 42, 2)
def r1330 : Rec := { k := 99, l := 3, Ln := 98, Ld := 3, op := false, Hn := 39, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1330 : Nat × Nat × Nat := (2, 30, 2)
def r1331 : Rec := { k := 99, l := 3, Ln := 39, Ld := 1, op := false, Hn := 93, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1331 : Nat × Nat × Nat := (2, 36, 2)
def r1332 : Rec := { k := 99, l := 3, Ln := 93, Ld := 2, op := false, Hn := 99, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1332 : Nat × Nat × Nat := (2, 44, 2)
def r1333 : Rec := { k := 100, l := 3, Ln := 33, Ld := 1, op := false, Hn := 39, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -32, J := 1 }
def rt1333 : Nat × Nat × Nat := (2, 30, 2)
def r1334 : Rec := { k := 100, l := 3, Ln := 39, Ld := 1, op := false, Hn := 139, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1334 : Nat × Nat × Nat := (2, 36, 2)
def r1335 : Rec := { k := 100, l := 3, Ln := 139, Ld := 3, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1335 : Nat × Nat × Nat := (2, 44, 2)
def r1336 : Rec := { k := 101, l := 3, Ln := 100, Ld := 3, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1336 : Nat × Nat × Nat := (2, 31, 2)
def r1337 : Rec := { k := 101, l := 3, Ln := 40, Ld := 1, op := false, Hn := 143, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -39, J := 1 }
def rt1337 : Nat × Nat × Nat := (2, 37, 2)
def r1338 : Rec := { k := 101, l := 3, Ln := 143, Ld := 3, op := false, Hn := 101, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -238, J := 5 }
def rt1338 : Nat × Nat × Nat := (0, 36, 2)
def r1339 : Rec := { k := 102, l := 3, Ln := 101, Ld := 3, op := false, Hn := 40, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1339 : Nat × Nat × Nat := (2, 31, 2)
def r1340 : Rec := { k := 102, l := 3, Ln := 40, Ld := 1, op := false, Hn := 143, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -39, J := 1 }
def rt1340 : Nat × Nat × Nat := (2, 37, 2)
def r1341 : Rec := { k := 102, l := 3, Ln := 143, Ld := 3, op := false, Hn := 51, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -238, J := 5 }
def rt1341 : Nat × Nat × Nat := (0, 34, 2)
def r1342 : Rec := { k := 103, l := 3, Ln := 34, Ld := 1, op := false, Hn := 161, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -33, J := 1 }
def rt1342 : Nat × Nat × Nat := (2, 31, 2)
def r1343 : Rec := { k := 103, l := 3, Ln := 161, Ld := 4, op := false, Hn := 146, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -40, J := 1 }
def rt1343 : Nat × Nat × Nat := (2, 38, 2)
def r1344 : Rec := { k := 103, l := 3, Ln := 146, Ld := 3, op := false, Hn := 103, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1344 : Nat × Nat × Nat := (2, 46, 2)
def r1345 : Rec := { k := 104, l := 3, Ln := 103, Ld := 3, op := false, Hn := 41, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1345 : Nat × Nat × Nat := (2, 32, 2)
def r1346 : Rec := { k := 104, l := 3, Ln := 41, Ld := 1, op := false, Hn := 49, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -40, J := 1 }
def rt1346 : Nat × Nat × Nat := (2, 38, 2)
def r1347 : Rec := { k := 104, l := 3, Ln := 49, Ld := 1, op := false, Hn := 52, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1347 : Nat × Nat × Nat := (2, 46, 2)
def r1348 : Rec := { k := 105, l := 3, Ln := 104, Ld := 3, op := false, Hn := 124, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1348 : Nat × Nat × Nat := (2, 32, 2)
def r1349 : Rec := { k := 105, l := 3, Ln := 124, Ld := 3, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -41, J := 1 }
def rt1349 : Nat × Nat × Nat := (2, 39, 2)
def r1350 : Rec := { k := 105, l := 3, Ln := 50, Ld := 1, op := false, Hn := 105, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1350 : Nat × Nat × Nat := (2, 46, 2)
def r1351 : Rec := { k := 106, l := 3, Ln := 35, Ld := 1, op := false, Hn := 83, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -34, J := 1 }
def rt1351 : Nat × Nat × Nat := (2, 32, 2)
def r1352 : Rec := { k := 106, l := 3, Ln := 83, Ld := 2, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -41, J := 1 }
def rt1352 : Nat × Nat × Nat := (2, 39, 2)
def r1353 : Rec := { k := 106, l := 3, Ln := 50, Ld := 1, op := false, Hn := 53, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1353 : Nat × Nat × Nat := (2, 46, 2)
def r1354 : Rec := { k := 107, l := 3, Ln := 106, Ld := 3, op := false, Hn := 169, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -35, J := 1 }
def rt1354 : Nat × Nat × Nat := (2, 33, 2)
def r1355 : Rec := { k := 107, l := 3, Ln := 169, Ld := 4, op := false, Hn := 51, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1355 : Nat × Nat × Nat := (2, 40, 2)
def r1356 : Rec := { k := 107, l := 3, Ln := 51, Ld := 1, op := false, Hn := 107, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1356 : Nat × Nat × Nat := (2, 48, 2)
def r1357 : Rec := { k := 108, l := 3, Ln := 107, Ld := 3, op := false, Hn := 85, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -35, J := 1 }
def rt1357 : Nat × Nat × Nat := (2, 33, 2)
def r1358 : Rec := { k := 108, l := 3, Ln := 85, Ld := 2, op := false, Hn := 51, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1358 : Nat × Nat × Nat := (2, 40, 2)
def r1359 : Rec := { k := 108, l := 3, Ln := 51, Ld := 1, op := false, Hn := 54, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1359 : Nat × Nat × Nat := (2, 48, 2)
def r1360 : Rec := { k := 109, l := 3, Ln := 36, Ld := 1, op := false, Hn := 171, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -35, J := 1 }
def rt1360 : Nat × Nat × Nat := (2, 33, 2)
def r1361 : Rec := { k := 109, l := 3, Ln := 171, Ld := 4, op := false, Hn := 48, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -128, J := 3 }
def rt1361 : Nat × Nat × Nat := (1, 18, 2)
def r1362 : Rec := { k := 109, l := 3, Ln := 48, Ld := 1, op := false, Hn := 109, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1362 : Nat × Nat × Nat := (2, 44, 2)
def r1363 : Rec := { k := 110, l := 3, Ln := 109, Ld := 3, op := false, Hn := 87, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1363 : Nat × Nat × Nat := (2, 34, 2)
def r1364 : Rec := { k := 110, l := 3, Ln := 87, Ld := 2, op := false, Hn := 105, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1364 : Nat × Nat × Nat := (2, 41, 2)
def r1365 : Rec := { k := 110, l := 3, Ln := 105, Ld := 2, op := false, Hn := 55, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1365 : Nat × Nat × Nat := (2, 50, 2)
def r1366 : Rec := { k := 111, l := 3, Ln := 110, Ld := 3, op := false, Hn := 44, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1366 : Nat × Nat × Nat := (2, 34, 2)
def r1367 : Rec := { k := 111, l := 3, Ln := 44, Ld := 1, op := false, Hn := 158, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1367 : Nat × Nat × Nat := (2, 41, 2)
def r1368 : Rec := { k := 111, l := 3, Ln := 158, Ld := 3, op := false, Hn := 111, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1368 : Nat × Nat × Nat := (2, 50, 2)
def r1369 : Rec := { k := 112, l := 3, Ln := 37, Ld := 1, op := false, Hn := 44, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1369 : Nat × Nat × Nat := (2, 34, 2)
def r1370 : Rec := { k := 112, l := 3, Ln := 44, Ld := 1, op := false, Hn := 158, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1370 : Nat × Nat × Nat := (2, 41, 2)
def r1371 : Rec := { k := 112, l := 3, Ln := 158, Ld := 3, op := false, Hn := 56, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1371 : Nat × Nat × Nat := (2, 50, 2)
def r1372 : Rec := { k := 113, l := 3, Ln := 112, Ld := 3, op := false, Hn := 179, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -37, J := 1 }
def rt1372 : Nat × Nat × Nat := (2, 35, 2)
def r1373 : Rec := { k := 113, l := 3, Ln := 179, Ld := 4, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -134, J := 3 }
def rt1373 : Nat × Nat × Nat := (1, 20, 2)
def r1374 : Rec := { k := 113, l := 3, Ln := 50, Ld := 1, op := false, Hn := 113, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1374 : Nat × Nat × Nat := (2, 46, 2)
def r1375 : Rec := { k := 114, l := 3, Ln := 113, Ld := 3, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -37, J := 1 }
def rt1375 : Nat × Nat × Nat := (2, 35, 2)
def r1376 : Rec := { k := 114, l := 3, Ln := 45, Ld := 1, op := false, Hn := 54, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1376 : Nat × Nat × Nat := (2, 42, 2)
def r1377 : Rec := { k := 114, l := 3, Ln := 54, Ld := 1, op := false, Hn := 57, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1377 : Nat × Nat × Nat := (2, 50, 2)
def r1378 : Rec := { k := 115, l := 3, Ln := 38, Ld := 1, op := false, Hn := 45, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -36, J := 1 }
def rt1378 : Nat × Nat × Nat := (2, 34, 2)
def r1379 : Rec := { k := 115, l := 3, Ln := 45, Ld := 1, op := false, Hn := 54, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1379 : Nat × Nat × Nat := (2, 42, 2)
def r1380 : Rec := { k := 115, l := 3, Ln := 54, Ld := 1, op := false, Hn := 115, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1380 : Nat × Nat × Nat := (2, 50, 2)
def r1381 : Rec := { k := 116, l := 3, Ln := 115, Ld := 3, op := false, Hn := 46, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1381 : Nat × Nat × Nat := (2, 36, 2)
def r1382 : Rec := { k := 116, l := 3, Ln := 46, Ld := 1, op := false, Hn := 55, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -45, J := 1 }
def rt1382 : Nat × Nat × Nat := (2, 43, 2)
def r1383 : Rec := { k := 116, l := 3, Ln := 55, Ld := 1, op := false, Hn := 58, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1383 : Nat × Nat × Nat := (2, 52, 2)
def r1384 : Rec := { k := 117, l := 3, Ln := 116, Ld := 3, op := false, Hn := 185, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1384 : Nat × Nat × Nat := (2, 36, 2)
def r1385 : Rec := { k := 117, l := 3, Ln := 185, Ld := 4, op := false, Hn := 56, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1385 : Nat × Nat × Nat := (2, 44, 2)
def r1386 : Rec := { k := 117, l := 3, Ln := 56, Ld := 1, op := false, Hn := 117, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1386 : Nat × Nat × Nat := (2, 52, 2)
def r1387 : Rec := { k := 118, l := 3, Ln := 39, Ld := 1, op := false, Hn := 93, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -38, J := 1 }
def rt1387 : Nat × Nat × Nat := (2, 36, 2)
def r1388 : Rec := { k := 118, l := 3, Ln := 93, Ld := 2, op := false, Hn := 56, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1388 : Nat × Nat × Nat := (2, 44, 2)
def r1389 : Rec := { k := 118, l := 3, Ln := 56, Ld := 1, op := false, Hn := 59, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1389 : Nat × Nat × Nat := (2, 52, 2)
def r1390 : Rec := { k := 119, l := 3, Ln := 118, Ld := 3, op := false, Hn := 47, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -39, J := 1 }
def rt1390 : Nat × Nat × Nat := (2, 37, 2)
def r1391 : Rec := { k := 119, l := 3, Ln := 47, Ld := 1, op := false, Hn := 113, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1391 : Nat × Nat × Nat := (2, 44, 2)
def r1392 : Rec := { k := 119, l := 3, Ln := 113, Ld := 2, op := false, Hn := 119, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1392 : Nat × Nat × Nat := (2, 54, 2)
def r1393 : Rec := { k := 120, l := 3, Ln := 119, Ld := 3, op := false, Hn := 95, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -39, J := 1 }
def rt1393 : Nat × Nat × Nat := (2, 37, 2)
def r1394 : Rec := { k := 120, l := 3, Ln := 95, Ld := 2, op := false, Hn := 115, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -47, J := 1 }
def rt1394 : Nat × Nat × Nat := (2, 45, 2)
def r1395 : Rec := { k := 120, l := 3, Ln := 115, Ld := 2, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -172, J := 3 }
def rt1395 : Nat × Nat × Nat := (1, 51, 2)
def r1396 : Rec := { k := 121, l := 3, Ln := 40, Ld := 1, op := false, Hn := 143, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -39, J := 1 }
def rt1396 : Nat × Nat × Nat := (2, 37, 2)
def r1397 : Rec := { k := 121, l := 3, Ln := 143, Ld := 3, op := false, Hn := 115, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -47, J := 1 }
def rt1397 : Nat × Nat × Nat := (2, 45, 2)
def r1398 : Rec := { k := 121, l := 3, Ln := 115, Ld := 2, op := false, Hn := 121, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -172, J := 3 }
def rt1398 : Nat × Nat × Nat := (1, 50, 2)
def r1399 : Rec := { k := 122, l := 3, Ln := 121, Ld := 3, op := false, Hn := 97, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -40, J := 1 }
def rt1399 : Nat × Nat × Nat := (2, 38, 2)
def r1400 : Rec := { k := 122, l := 3, Ln := 97, Ld := 2, op := false, Hn := 59, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1400 : Nat × Nat × Nat := (2, 46, 2)
def r1401 : Rec := { k := 122, l := 3, Ln := 59, Ld := 1, op := false, Hn := 61, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1401 : Nat × Nat × Nat := (2, 56, 2)
def r1402 : Rec := { k := 123, l := 3, Ln := 122, Ld := 3, op := false, Hn := 195, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -40, J := 1 }
def rt1402 : Nat × Nat × Nat := (2, 38, 2)
def r1403 : Rec := { k := 123, l := 3, Ln := 195, Ld := 4, op := false, Hn := 164, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -146, J := 3 }
def rt1403 : Nat × Nat × Nat := (1, 22, 2)
def r1404 : Rec := { k := 123, l := 3, Ln := 164, Ld := 3, op := false, Hn := 123, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1404 : Nat × Nat × Nat := (2, 52, 2)
def r1405 : Rec := { k := 124, l := 3, Ln := 41, Ld := 1, op := false, Hn := 49, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -40, J := 1 }
def rt1405 : Nat × Nat × Nat := (2, 38, 2)
def r1406 : Rec := { k := 124, l := 3, Ln := 49, Ld := 1, op := false, Hn := 59, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1406 : Nat × Nat × Nat := (2, 46, 2)
def r1407 : Rec := { k := 124, l := 3, Ln := 59, Ld := 1, op := false, Hn := 62, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1407 : Nat × Nat × Nat := (2, 56, 2)
def r1408 : Rec := { k := 125, l := 3, Ln := 124, Ld := 3, op := false, Hn := 149, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -41, J := 1 }
def rt1408 : Nat × Nat × Nat := (2, 39, 2)
def r1409 : Rec := { k := 125, l := 3, Ln := 149, Ld := 3, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1409 : Nat × Nat × Nat := (2, 47, 2)
def r1410 : Rec := { k := 125, l := 3, Ln := 60, Ld := 1, op := false, Hn := 125, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1410 : Nat × Nat × Nat := (2, 56, 2)
def r1411 : Rec := { k := 126, l := 3, Ln := 125, Ld := 3, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -41, J := 1 }
def rt1411 : Nat × Nat × Nat := (2, 39, 2)
def r1412 : Rec := { k := 126, l := 3, Ln := 50, Ld := 1, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1412 : Nat × Nat × Nat := (2, 47, 2)
def r1413 : Rec := { k := 126, l := 3, Ln := 60, Ld := 1, op := false, Hn := 63, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1413 : Nat × Nat × Nat := (2, 56, 2)
def r1414 : Rec := { k := 127, l := 3, Ln := 42, Ld := 1, op := false, Hn := 50, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -41, J := 1 }
def rt1414 : Nat × Nat × Nat := (2, 39, 2)
def r1415 : Rec := { k := 127, l := 3, Ln := 50, Ld := 1, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1415 : Nat × Nat × Nat := (2, 47, 2)
def r1416 : Rec := { k := 127, l := 3, Ln := 60, Ld := 1, op := false, Hn := 127, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1416 : Nat × Nat × Nat := (2, 56, 2)
def r1417 : Rec := { k := 128, l := 3, Ln := 127, Ld := 3, op := false, Hn := 51, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1417 : Nat × Nat × Nat := (2, 40, 2)
def r1418 : Rec := { k := 128, l := 3, Ln := 51, Ld := 1, op := false, Hn := 123, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1418 : Nat × Nat × Nat := (2, 48, 2)
def r1419 : Rec := { k := 128, l := 3, Ln := 123, Ld := 2, op := false, Hn := 64, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -184, J := 3 }
def rt1419 : Nat × Nat × Nat := (1, 55, 2)
def r1420 : Rec := { k := 129, l := 3, Ln := 128, Ld := 3, op := false, Hn := 51, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1420 : Nat × Nat × Nat := (2, 40, 2)
def r1421 : Rec := { k := 129, l := 3, Ln := 51, Ld := 1, op := false, Hn := 123, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1421 : Nat × Nat × Nat := (2, 48, 2)
def r1422 : Rec := { k := 129, l := 3, Ln := 123, Ld := 2, op := false, Hn := 129, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -184, J := 3 }
def rt1422 : Nat × Nat × Nat := (1, 54, 2)
def r1423 : Rec := { k := 130, l := 3, Ln := 43, Ld := 1, op := false, Hn := 154, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -42, J := 1 }
def rt1423 : Nat × Nat × Nat := (2, 40, 2)
def r1424 : Rec := { k := 130, l := 3, Ln := 154, Ld := 3, op := false, Hn := 125, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -51, J := 1 }
def rt1424 : Nat × Nat × Nat := (2, 49, 2)
def r1425 : Rec := { k := 130, l := 3, Ln := 125, Ld := 2, op := false, Hn := 65, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1425 : Nat × Nat × Nat := (2, 60, 2)
def r1426 : Rec := { k := 131, l := 3, Ln := 130, Ld := 3, op := false, Hn := 52, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1426 : Nat × Nat × Nat := (2, 41, 2)
def r1427 : Rec := { k := 131, l := 3, Ln := 52, Ld := 1, op := false, Hn := 188, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -51, J := 1 }
def rt1427 : Nat × Nat × Nat := (2, 49, 2)
def r1428 : Rec := { k := 131, l := 3, Ln := 188, Ld := 3, op := false, Hn := 131, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1428 : Nat × Nat × Nat := (2, 60, 2)
def r1429 : Rec := { k := 132, l := 3, Ln := 131, Ld := 3, op := false, Hn := 105, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1429 : Nat × Nat × Nat := (2, 41, 2)
def r1430 : Rec := { k := 132, l := 3, Ln := 105, Ld := 2, op := false, Hn := 64, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1430 : Nat × Nat × Nat := (2, 50, 2)
def r1431 : Rec := { k := 132, l := 3, Ln := 64, Ld := 1, op := false, Hn := 66, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 66, J := -1 }
def rt1431 : Nat × Nat × Nat := (3, 63, 2)
def r1432 : Rec := { k := 133, l := 3, Ln := 44, Ld := 1, op := false, Hn := 105, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -43, J := 1 }
def rt1432 : Nat × Nat × Nat := (2, 41, 2)
def r1433 : Rec := { k := 133, l := 3, Ln := 105, Ld := 2, op := false, Hn := 64, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1433 : Nat × Nat × Nat := (2, 50, 2)
def r1434 : Rec := { k := 133, l := 3, Ln := 64, Ld := 1, op := false, Hn := 133, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1434 : Nat × Nat × Nat := (2, 60, 2)
def r1435 : Rec := { k := 134, l := 3, Ln := 133, Ld := 3, op := false, Hn := 160, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1435 : Nat × Nat × Nat := (2, 42, 2)
def r1436 : Rec := { k := 134, l := 3, Ln := 160, Ld := 3, op := false, Hn := 65, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1436 : Nat × Nat × Nat := (2, 51, 2)
def r1437 : Rec := { k := 134, l := 3, Ln := 65, Ld := 1, op := false, Hn := 67, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1437 : Nat × Nat × Nat := (2, 62, 2)
def r1438 : Rec := { k := 135, l := 3, Ln := 134, Ld := 3, op := false, Hn := 161, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1438 : Nat × Nat × Nat := (2, 42, 2)
def r1439 : Rec := { k := 135, l := 3, Ln := 161, Ld := 3, op := false, Hn := 65, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1439 : Nat × Nat × Nat := (2, 51, 2)
def r1440 : Rec := { k := 135, l := 3, Ln := 65, Ld := 1, op := false, Hn := 135, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1440 : Nat × Nat × Nat := (2, 62, 2)
def r1441 : Rec := { k := 136, l := 3, Ln := 45, Ld := 1, op := false, Hn := 54, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -44, J := 1 }
def rt1441 : Nat × Nat × Nat := (2, 42, 2)
def r1442 : Rec := { k := 136, l := 3, Ln := 54, Ld := 1, op := false, Hn := 65, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1442 : Nat × Nat × Nat := (2, 51, 2)
def r1443 : Rec := { k := 136, l := 3, Ln := 65, Ld := 1, op := false, Hn := 68, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1443 : Nat × Nat × Nat := (2, 62, 2)
def r1444 : Rec := { k := 137, l := 3, Ln := 136, Ld := 3, op := false, Hn := 109, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -45, J := 1 }
def rt1444 : Nat × Nat × Nat := (2, 43, 2)
def r1445 : Rec := { k := 137, l := 3, Ln := 109, Ld := 2, op := false, Hn := 199, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1445 : Nat × Nat × Nat := (2, 52, 2)
def r1446 : Rec := { k := 137, l := 3, Ln := 199, Ld := 3, op := false, Hn := 137, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -66, J := 1 }
def rt1446 : Nat × Nat × Nat := (2, 64, 2)
def r1447 : Rec := { k := 138, l := 3, Ln := 137, Ld := 3, op := false, Hn := 55, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -45, J := 1 }
def rt1447 : Nat × Nat × Nat := (2, 43, 2)
def r1448 : Rec := { k := 138, l := 3, Ln := 55, Ld := 1, op := false, Hn := 133, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1448 : Nat × Nat × Nat := (2, 52, 2)
def r1449 : Rec := { k := 138, l := 3, Ln := 133, Ld := 2, op := false, Hn := 69, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -66, J := 1 }
def rt1449 : Nat × Nat × Nat := (2, 64, 2)
def r1450 : Rec := { k := 139, l := 3, Ln := 46, Ld := 1, op := false, Hn := 55, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -45, J := 1 }
def rt1450 : Nat × Nat × Nat := (2, 43, 2)
def r1451 : Rec := { k := 139, l := 3, Ln := 55, Ld := 1, op := false, Hn := 133, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1451 : Nat × Nat × Nat := (2, 52, 2)
def r1452 : Rec := { k := 139, l := 3, Ln := 133, Ld := 2, op := false, Hn := 139, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -66, J := 1 }
def rt1452 : Nat × Nat × Nat := (2, 64, 2)
def r1453 : Rec := { k := 140, l := 3, Ln := 139, Ld := 3, op := false, Hn := 56, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1453 : Nat × Nat × Nat := (2, 44, 2)
def r1454 : Rec := { k := 140, l := 3, Ln := 56, Ld := 1, op := false, Hn := 68, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -55, J := 1 }
def rt1454 : Nat × Nat × Nat := (2, 53, 2)
def r1455 : Rec := { k := 140, l := 3, Ln := 68, Ld := 1, op := false, Hn := 70, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 70, J := -1 }
def rt1455 : Nat × Nat × Nat := (3, 67, 2)
def r1456 : Rec := { k := 141, l := 3, Ln := 140, Ld := 3, op := false, Hn := 56, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1456 : Nat × Nat × Nat := (2, 44, 2)
def r1457 : Rec := { k := 141, l := 3, Ln := 56, Ld := 1, op := false, Hn := 203, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -55, J := 1 }
def rt1457 : Nat × Nat × Nat := (2, 53, 2)
def r1458 : Rec := { k := 141, l := 3, Ln := 203, Ld := 3, op := false, Hn := 141, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -338, J := 5 }
def rt1458 : Nat × Nat × Nat := (0, 56, 2)
def r1459 : Rec := { k := 142, l := 3, Ln := 47, Ld := 1, op := false, Hn := 225, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -46, J := 1 }
def rt1459 : Nat × Nat × Nat := (2, 44, 2)
def r1460 : Rec := { k := 142, l := 3, Ln := 225, Ld := 4, op := false, Hn := 206, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1460 : Nat × Nat × Nat := (2, 54, 2)
def r1461 : Rec := { k := 142, l := 3, Ln := 206, Ld := 3, op := false, Hn := 71, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1461 : Nat × Nat × Nat := (2, 66, 2)
def r1462 : Rec := { k := 143, l := 3, Ln := 142, Ld := 3, op := false, Hn := 57, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -47, J := 1 }
def rt1462 : Nat × Nat × Nat := (2, 45, 2)
def r1463 : Rec := { k := 143, l := 3, Ln := 57, Ld := 1, op := false, Hn := 69, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1463 : Nat × Nat × Nat := (2, 54, 2)
def r1464 : Rec := { k := 143, l := 3, Ln := 69, Ld := 1, op := false, Hn := 143, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1464 : Nat × Nat × Nat := (2, 66, 2)
def r1465 : Rec := { k := 144, l := 3, Ln := 143, Ld := 3, op := false, Hn := 172, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -47, J := 1 }
def rt1465 : Nat × Nat × Nat := (2, 45, 2)
def r1466 : Rec := { k := 144, l := 3, Ln := 172, Ld := 3, op := false, Hn := 70, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -57, J := 1 }
def rt1466 : Nat × Nat × Nat := (2, 55, 2)
def r1467 : Rec := { k := 144, l := 3, Ln := 70, Ld := 1, op := false, Hn := 72, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 72, J := -1 }
def rt1467 : Nat × Nat × Nat := (3, 69, 2)
def r1468 : Rec := { k := 145, l := 3, Ln := 48, Ld := 1, op := false, Hn := 115, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -47, J := 1 }
def rt1468 : Nat × Nat × Nat := (2, 45, 2)
def r1469 : Rec := { k := 145, l := 3, Ln := 115, Ld := 2, op := false, Hn := 70, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -57, J := 1 }
def rt1469 : Nat × Nat × Nat := (2, 55, 2)
def r1470 : Rec := { k := 145, l := 3, Ln := 70, Ld := 1, op := false, Hn := 145, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1470 : Nat × Nat × Nat := (2, 66, 2)
def r1471 : Rec := { k := 146, l := 3, Ln := 145, Ld := 3, op := false, Hn := 233, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1471 : Nat × Nat × Nat := (2, 46, 2)
def r1472 : Rec := { k := 146, l := 3, Ln := 233, Ld := 4, op := false, Hn := 71, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1472 : Nat × Nat × Nat := (2, 56, 2)
def r1473 : Rec := { k := 146, l := 3, Ln := 71, Ld := 1, op := false, Hn := 73, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -70, J := 1 }
def rt1473 : Nat × Nat × Nat := (2, 68, 2)
def r1474 : Rec := { k := 147, l := 3, Ln := 146, Ld := 3, op := false, Hn := 117, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1474 : Nat × Nat × Nat := (2, 46, 2)
def r1475 : Rec := { k := 147, l := 3, Ln := 117, Ld := 2, op := false, Hn := 214, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1475 : Nat × Nat × Nat := (2, 56, 2)
def r1476 : Rec := { k := 147, l := 3, Ln := 214, Ld := 3, op := false, Hn := 147, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -356, J := 5 }
def rt1476 : Nat × Nat × Nat := (0, 62, 2)
def r1477 : Rec := { k := 148, l := 3, Ln := 49, Ld := 1, op := false, Hn := 235, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -48, J := 1 }
def rt1477 : Nat × Nat × Nat := (2, 46, 2)
def r1478 : Rec := { k := 148, l := 3, Ln := 235, Ld := 4, op := false, Hn := 66, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -176, J := 3 }
def rt1478 : Nat × Nat × Nat := (1, 27, 2)
def r1479 : Rec := { k := 148, l := 3, Ln := 66, Ld := 1, op := false, Hn := 74, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1479 : Nat × Nat × Nat := (2, 62, 2)
def r1480 : Rec := { k := 149, l := 3, Ln := 148, Ld := 3, op := false, Hn := 119, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1480 : Nat × Nat × Nat := (2, 47, 2)
def r1481 : Rec := { k := 149, l := 3, Ln := 119, Ld := 2, op := false, Hn := 145, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1481 : Nat × Nat × Nat := (2, 57, 2)
def r1482 : Rec := { k := 149, l := 3, Ln := 145, Ld := 2, op := false, Hn := 149, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1482 : Nat × Nat × Nat := (2, 70, 2)
def r1483 : Rec := { k := 150, l := 3, Ln := 149, Ld := 3, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1483 : Nat × Nat × Nat := (2, 47, 2)
def r1484 : Rec := { k := 150, l := 3, Ln := 60, Ld := 1, op := false, Hn := 73, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1484 : Nat × Nat × Nat := (2, 57, 2)
def r1485 : Rec := { k := 150, l := 3, Ln := 73, Ld := 1, op := false, Hn := 75, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1485 : Nat × Nat × Nat := (2, 70, 2)
def r1486 : Rec := { k := 151, l := 3, Ln := 50, Ld := 1, op := false, Hn := 60, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -49, J := 1 }
def rt1486 : Nat × Nat × Nat := (2, 47, 2)
def r1487 : Rec := { k := 151, l := 3, Ln := 60, Ld := 1, op := false, Hn := 218, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1487 : Nat × Nat × Nat := (2, 57, 2)
def r1488 : Rec := { k := 151, l := 3, Ln := 218, Ld := 3, op := false, Hn := 151, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1488 : Nat × Nat × Nat := (2, 70, 2)
def r1489 : Rec := { k := 152, l := 3, Ln := 151, Ld := 3, op := false, Hn := 243, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1489 : Nat × Nat × Nat := (2, 48, 2)
def r1490 : Rec := { k := 152, l := 3, Ln := 243, Ld := 4, op := false, Hn := 205, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -182, J := 3 }
def rt1490 : Nat × Nat × Nat := (1, 29, 2)
def r1491 : Rec := { k := 152, l := 3, Ln := 205, Ld := 3, op := false, Hn := 76, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1491 : Nat × Nat × Nat := (2, 66, 2)
def r1492 : Rec := { k := 153, l := 3, Ln := 152, Ld := 3, op := false, Hn := 61, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1492 : Nat × Nat × Nat := (2, 48, 2)
def r1493 : Rec := { k := 153, l := 3, Ln := 61, Ld := 1, op := false, Hn := 74, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -60, J := 1 }
def rt1493 : Nat × Nat × Nat := (2, 58, 2)
def r1494 : Rec := { k := 153, l := 3, Ln := 74, Ld := 1, op := false, Hn := 153, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1494 : Nat × Nat × Nat := (2, 70, 2)
def r1495 : Rec := { k := 154, l := 3, Ln := 51, Ld := 1, op := false, Hn := 61, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -50, J := 1 }
def rt1495 : Nat × Nat × Nat := (2, 48, 2)
def r1496 : Rec := { k := 154, l := 3, Ln := 61, Ld := 1, op := false, Hn := 74, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -60, J := 1 }
def rt1496 : Nat × Nat × Nat := (2, 58, 2)
def r1497 : Rec := { k := 154, l := 3, Ln := 74, Ld := 1, op := false, Hn := 77, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1497 : Nat × Nat × Nat := (2, 70, 2)
def r1498 : Rec := { k := 155, l := 3, Ln := 154, Ld := 3, op := false, Hn := 62, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -51, J := 1 }
def rt1498 : Nat × Nat × Nat := (2, 49, 2)
def r1499 : Rec := { k := 155, l := 3, Ln := 62, Ld := 1, op := false, Hn := 75, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -61, J := 1 }
def rt1499 : Nat × Nat × Nat := (2, 59, 2)
def r1500 : Rec := { k := 155, l := 3, Ln := 75, Ld := 1, op := false, Hn := 155, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -74, J := 1 }
def rt1500 : Nat × Nat × Nat := (2, 72, 2)
def r1501 : Rec := { k := 156, l := 3, Ln := 155, Ld := 3, op := false, Hn := 249, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -51, J := 1 }
def rt1501 : Nat × Nat × Nat := (2, 49, 2)
def r1502 : Rec := { k := 156, l := 3, Ln := 249, Ld := 4, op := false, Hn := 76, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1502 : Nat × Nat × Nat := (2, 60, 2)
def r1503 : Rec := { k := 156, l := 3, Ln := 76, Ld := 1, op := false, Hn := 78, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 78, J := -1 }
def rt1503 : Nat × Nat × Nat := (3, 75, 2)
def r1504 : Rec := { k := 157, l := 3, Ln := 52, Ld := 1, op := false, Hn := 125, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -51, J := 1 }
def rt1504 : Nat × Nat × Nat := (2, 49, 2)
def r1505 : Rec := { k := 157, l := 3, Ln := 125, Ld := 2, op := false, Hn := 229, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1505 : Nat × Nat × Nat := (2, 60, 2)
def r1506 : Rec := { k := 157, l := 3, Ln := 229, Ld := 3, op := false, Hn := 157, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -76, J := 1 }
def rt1506 : Nat × Nat × Nat := (2, 74, 2)
def r1507 : Rec := { k := 158, l := 3, Ln := 157, Ld := 3, op := false, Hn := 63, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1507 : Nat × Nat × Nat := (2, 50, 2)
def r1508 : Rec := { k := 158, l := 3, Ln := 63, Ld := 1, op := false, Hn := 153, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1508 : Nat × Nat × Nat := (2, 60, 2)
def r1509 : Rec := { k := 158, l := 3, Ln := 153, Ld := 2, op := false, Hn := 79, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -76, J := 1 }
def rt1509 : Nat × Nat × Nat := (2, 74, 2)
def r1510 : Rec := { k := 159, l := 3, Ln := 158, Ld := 3, op := false, Hn := 127, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1510 : Nat × Nat × Nat := (2, 50, 2)
def r1511 : Rec := { k := 159, l := 3, Ln := 127, Ld := 2, op := false, Hn := 155, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -63, J := 1 }
def rt1511 : Nat × Nat × Nat := (2, 61, 2)
def r1512 : Rec := { k := 159, l := 3, Ln := 155, Ld := 2, op := false, Hn := 159, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -232, J := 3 }
def rt1512 : Nat × Nat × Nat := (1, 72, 2)
def r1513 : Rec := { k := 160, l := 3, Ln := 53, Ld := 1, op := false, Hn := 191, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -52, J := 1 }
def rt1513 : Nat × Nat × Nat := (2, 50, 2)
def r1514 : Rec := { k := 160, l := 3, Ln := 191, Ld := 3, op := false, Hn := 233, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -63, J := 1 }
def rt1514 : Nat × Nat × Nat := (2, 61, 2)
def r1515 : Rec := { k := 160, l := 3, Ln := 233, Ld := 3, op := false, Hn := 80, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -388, J := 5 }
def rt1515 : Nat × Nat × Nat := (0, 68, 2)
def r1516 : Rec := { k := 161, l := 3, Ln := 160, Ld := 3, op := false, Hn := 129, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1516 : Nat × Nat × Nat := (2, 51, 2)
def r1517 : Rec := { k := 161, l := 3, Ln := 129, Ld := 2, op := false, Hn := 79, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1517 : Nat × Nat × Nat := (2, 62, 2)
def r1518 : Rec := { k := 161, l := 3, Ln := 79, Ld := 1, op := false, Hn := 161, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1518 : Nat × Nat × Nat := (2, 76, 2)
def r1519 : Rec := { k := 162, l := 3, Ln := 161, Ld := 3, op := false, Hn := 259, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1519 : Nat × Nat × Nat := (2, 51, 2)
def r1520 : Rec := { k := 162, l := 3, Ln := 259, Ld := 4, op := false, Hn := 73, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -194, J := 3 }
def rt1520 : Nat × Nat × Nat := (1, 31, 2)
def r1521 : Rec := { k := 162, l := 3, Ln := 73, Ld := 1, op := false, Hn := 81, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1521 : Nat × Nat × Nat := (2, 70, 2)
def r1522 : Rec := { k := 163, l := 3, Ln := 54, Ld := 1, op := false, Hn := 65, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -53, J := 1 }
def rt1522 : Nat × Nat × Nat := (2, 51, 2)
def r1523 : Rec := { k := 163, l := 3, Ln := 65, Ld := 1, op := false, Hn := 79, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1523 : Nat × Nat × Nat := (2, 62, 2)
def r1524 : Rec := { k := 163, l := 3, Ln := 79, Ld := 1, op := false, Hn := 163, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1524 : Nat × Nat × Nat := (2, 76, 2)
def r1525 : Rec := { k := 164, l := 3, Ln := 163, Ld := 3, op := false, Hn := 197, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1525 : Nat × Nat × Nat := (2, 52, 2)
def r1526 : Rec := { k := 164, l := 3, Ln := 197, Ld := 3, op := false, Hn := 80, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -65, J := 1 }
def rt1526 : Nat × Nat × Nat := (2, 63, 2)
def r1527 : Rec := { k := 164, l := 3, Ln := 80, Ld := 1, op := false, Hn := 82, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 82, J := -1 }
def rt1527 : Nat × Nat × Nat := (3, 79, 2)
def r1528 : Rec := { k := 165, l := 3, Ln := 164, Ld := 3, op := false, Hn := 66, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1528 : Nat × Nat × Nat := (2, 52, 2)
def r1529 : Rec := { k := 165, l := 3, Ln := 66, Ld := 1, op := false, Hn := 80, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -65, J := 1 }
def rt1529 : Nat × Nat × Nat := (2, 63, 2)
def r1530 : Rec := { k := 165, l := 3, Ln := 80, Ld := 1, op := false, Hn := 165, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1530 : Nat × Nat × Nat := (2, 76, 2)
def r1531 : Rec := { k := 166, l := 3, Ln := 55, Ld := 1, op := false, Hn := 66, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -54, J := 1 }
def rt1531 : Nat × Nat × Nat := (2, 52, 2)
def r1532 : Rec := { k := 166, l := 3, Ln := 66, Ld := 1, op := false, Hn := 80, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -65, J := 1 }
def rt1532 : Nat × Nat × Nat := (2, 63, 2)
def r1533 : Rec := { k := 166, l := 3, Ln := 80, Ld := 1, op := false, Hn := 83, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1533 : Nat × Nat × Nat := (2, 76, 2)
def r1534 : Rec := { k := 167, l := 3, Ln := 166, Ld := 3, op := false, Hn := 67, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -55, J := 1 }
def rt1534 : Nat × Nat × Nat := (2, 53, 2)
def r1535 : Rec := { k := 167, l := 3, Ln := 67, Ld := 1, op := false, Hn := 163, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -66, J := 1 }
def rt1535 : Nat × Nat × Nat := (2, 64, 2)
def r1536 : Rec := { k := 167, l := 3, Ln := 163, Ld := 2, op := false, Hn := 167, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -244, J := 3 }
def rt1536 : Nat × Nat × Nat := (1, 76, 2)
def r1537 : Rec := { k := 168, l := 3, Ln := 167, Ld := 3, op := false, Hn := 67, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -55, J := 1 }
def rt1537 : Nat × Nat × Nat := (2, 53, 2)
def r1538 : Rec := { k := 168, l := 3, Ln := 67, Ld := 1, op := false, Hn := 163, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -66, J := 1 }
def rt1538 : Nat × Nat × Nat := (2, 64, 2)
def r1539 : Rec := { k := 168, l := 3, Ln := 163, Ld := 2, op := false, Hn := 84, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -244, J := 3 }
def rt1539 : Nat × Nat × Nat := (1, 75, 2)
def r1540 : Rec := { k := 169, l := 3, Ln := 56, Ld := 1, op := false, Hn := 202, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -55, J := 1 }
def rt1540 : Nat × Nat × Nat := (2, 53, 2)
def r1541 : Rec := { k := 169, l := 3, Ln := 202, Ld := 3, op := false, Hn := 165, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -67, J := 1 }
def rt1541 : Nat × Nat × Nat := (2, 65, 2)
def r1542 : Rec := { k := 169, l := 3, Ln := 165, Ld := 2, op := false, Hn := 169, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -82, J := 1 }
def rt1542 : Nat × Nat × Nat := (2, 80, 2)
def r1543 : Rec := { k := 170, l := 3, Ln := 169, Ld := 3, op := false, Hn := 68, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1543 : Nat × Nat × Nat := (2, 54, 2)
def r1544 : Rec := { k := 170, l := 3, Ln := 68, Ld := 1, op := false, Hn := 83, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -67, J := 1 }
def rt1544 : Nat × Nat × Nat := (2, 65, 2)
def r1545 : Rec := { k := 170, l := 3, Ln := 83, Ld := 1, op := false, Hn := 85, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -82, J := 1 }
def rt1545 : Nat × Nat × Nat := (2, 80, 2)
def r1546 : Rec := { k := 171, l := 3, Ln := 170, Ld := 3, op := false, Hn := 137, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1546 : Nat × Nat × Nat := (2, 54, 2)
def r1547 : Rec := { k := 171, l := 3, Ln := 137, Ld := 2, op := false, Hn := 84, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1547 : Nat × Nat × Nat := (2, 66, 2)
def r1548 : Rec := { k := 171, l := 3, Ln := 84, Ld := 1, op := false, Hn := 171, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 86, J := -1 }
def rt1548 : Nat × Nat × Nat := (3, 82, 2)
def r1549 : Rec := { k := 172, l := 3, Ln := 57, Ld := 1, op := false, Hn := 137, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -56, J := 1 }
def rt1549 : Nat × Nat × Nat := (2, 54, 2)
def r1550 : Rec := { k := 172, l := 3, Ln := 137, Ld := 2, op := false, Hn := 84, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -68, J := 1 }
def rt1550 : Nat × Nat × Nat := (2, 66, 2)
def r1551 : Rec := { k := 172, l := 3, Ln := 84, Ld := 1, op := false, Hn := 86, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 86, J := -1 }
def rt1551 : Nat × Nat × Nat := (3, 83, 2)
def r1552 : Rec := { k := 173, l := 3, Ln := 172, Ld := 3, op := false, Hn := 208, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -57, J := 1 }
def rt1552 : Nat × Nat × Nat := (2, 55, 2)
def r1553 : Rec := { k := 173, l := 3, Ln := 208, Ld := 3, op := false, Hn := 85, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -69, J := 1 }
def rt1553 : Nat × Nat × Nat := (2, 67, 2)
def r1554 : Rec := { k := 173, l := 3, Ln := 85, Ld := 1, op := false, Hn := 173, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -84, J := 1 }
def rt1554 : Nat × Nat × Nat := (2, 82, 2)
def r1555 : Rec := { k := 174, l := 3, Ln := 173, Ld := 3, op := false, Hn := 209, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -57, J := 1 }
def rt1555 : Nat × Nat × Nat := (2, 55, 2)
def r1556 : Rec := { k := 174, l := 3, Ln := 209, Ld := 3, op := false, Hn := 85, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -69, J := 1 }
def rt1556 : Nat × Nat × Nat := (2, 67, 2)
def r1557 : Rec := { k := 174, l := 3, Ln := 85, Ld := 1, op := false, Hn := 87, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -84, J := 1 }
def rt1557 : Nat × Nat × Nat := (2, 82, 2)
def r1558 : Rec := { k := 175, l := 3, Ln := 58, Ld := 1, op := false, Hn := 70, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -57, J := 1 }
def rt1558 : Nat × Nat × Nat := (2, 55, 2)
def r1559 : Rec := { k := 175, l := 3, Ln := 70, Ld := 1, op := false, Hn := 85, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -69, J := 1 }
def rt1559 : Nat × Nat × Nat := (2, 67, 2)
def r1560 : Rec := { k := 175, l := 3, Ln := 85, Ld := 1, op := false, Hn := 175, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -84, J := 1 }
def rt1560 : Nat × Nat × Nat := (2, 82, 2)
def r1561 : Rec := { k := 176, l := 3, Ln := 175, Ld := 3, op := false, Hn := 141, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1561 : Nat × Nat × Nat := (2, 56, 2)
def r1562 : Rec := { k := 176, l := 3, Ln := 141, Ld := 2, op := false, Hn := 259, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -70, J := 1 }
def rt1562 : Nat × Nat × Nat := (2, 68, 2)
def r1563 : Rec := { k := 176, l := 3, Ln := 259, Ld := 3, op := false, Hn := 88, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -86, J := 1 }
def rt1563 : Nat × Nat × Nat := (2, 84, 2)
def r1564 : Rec := { k := 177, l := 3, Ln := 176, Ld := 3, op := false, Hn := 71, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1564 : Nat × Nat × Nat := (2, 56, 2)
def r1565 : Rec := { k := 177, l := 3, Ln := 71, Ld := 1, op := false, Hn := 173, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -70, J := 1 }
def rt1565 : Nat × Nat × Nat := (2, 68, 2)
def r1566 : Rec := { k := 177, l := 3, Ln := 173, Ld := 2, op := false, Hn := 177, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -86, J := 1 }
def rt1566 : Nat × Nat × Nat := (2, 84, 2)
def r1567 : Rec := { k := 178, l := 3, Ln := 59, Ld := 1, op := false, Hn := 71, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -58, J := 1 }
def rt1567 : Nat × Nat × Nat := (2, 56, 2)
def r1568 : Rec := { k := 178, l := 3, Ln := 71, Ld := 1, op := false, Hn := 173, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -70, J := 1 }
def rt1568 : Nat × Nat × Nat := (2, 68, 2)
def r1569 : Rec := { k := 178, l := 3, Ln := 173, Ld := 2, op := false, Hn := 89, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -86, J := 1 }
def rt1569 : Nat × Nat × Nat := (2, 84, 2)
def r1570 : Rec := { k := 179, l := 3, Ln := 178, Ld := 3, op := false, Hn := 72, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1570 : Nat × Nat × Nat := (2, 57, 2)
def r1571 : Rec := { k := 179, l := 3, Ln := 72, Ld := 1, op := false, Hn := 88, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -71, J := 1 }
def rt1571 : Nat × Nat × Nat := (2, 69, 2)
def r1572 : Rec := { k := 179, l := 3, Ln := 88, Ld := 1, op := false, Hn := 179, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 90, J := -1 }
def rt1572 : Nat × Nat × Nat := (3, 86, 2)
def r1573 : Rec := { k := 180, l := 3, Ln := 179, Ld := 3, op := false, Hn := 72, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1573 : Nat × Nat × Nat := (2, 57, 2)
def r1574 : Rec := { k := 180, l := 3, Ln := 72, Ld := 1, op := false, Hn := 88, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -71, J := 1 }
def rt1574 : Nat × Nat × Nat := (2, 69, 2)
def r1575 : Rec := { k := 180, l := 3, Ln := 88, Ld := 1, op := false, Hn := 90, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 90, J := -1 }
def rt1575 : Nat × Nat × Nat := (3, 87, 2)
def r1576 : Rec := { k := 181, l := 3, Ln := 60, Ld := 1, op := false, Hn := 289, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -59, J := 1 }
def rt1576 : Nat × Nat × Nat := (2, 57, 2)
def r1577 : Rec := { k := 181, l := 3, Ln := 289, Ld := 4, op := false, Hn := 89, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1577 : Nat × Nat × Nat := (2, 70, 2)
def r1578 : Rec := { k := 181, l := 3, Ln := 89, Ld := 1, op := false, Hn := 181, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -88, J := 1 }
def rt1578 : Nat × Nat × Nat := (2, 86, 2)
def r1579 : Rec := { k := 182, l := 3, Ln := 181, Ld := 3, op := false, Hn := 73, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -60, J := 1 }
def rt1579 : Nat × Nat × Nat := (2, 58, 2)
def r1580 : Rec := { k := 182, l := 3, Ln := 73, Ld := 1, op := false, Hn := 89, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -72, J := 1 }
def rt1580 : Nat × Nat × Nat := (2, 70, 2)
def r1581 : Rec := { k := 182, l := 3, Ln := 89, Ld := 1, op := false, Hn := 91, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -88, J := 1 }
def rt1581 : Nat × Nat × Nat := (2, 86, 2)
def r1582 : Rec := { k := 183, l := 3, Ln := 182, Ld := 3, op := false, Hn := 220, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -60, J := 1 }
def rt1582 : Nat × Nat × Nat := (2, 58, 2)
def r1583 : Rec := { k := 183, l := 3, Ln := 220, Ld := 3, op := false, Hn := 90, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -73, J := 1 }
def rt1583 : Nat × Nat × Nat := (2, 71, 2)
def r1584 : Rec := { k := 183, l := 3, Ln := 90, Ld := 1, op := false, Hn := 183, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := 92, J := -1 }
def rt1584 : Nat × Nat × Nat := (3, 88, 2)
def r1585 : Rec := { k := 184, l := 3, Ln := 61, Ld := 1, op := false, Hn := 147, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -60, J := 1 }
def rt1585 : Nat × Nat × Nat := (2, 58, 2)
def r1586 : Rec := { k := 184, l := 3, Ln := 147, Ld := 2, op := false, Hn := 90, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -73, J := 1 }
def rt1586 : Nat × Nat × Nat := (2, 71, 2)
def r1587 : Rec := { k := 184, l := 3, Ln := 90, Ld := 1, op := false, Hn := 92, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 92, J := -1 }
def rt1587 : Nat × Nat × Nat := (3, 89, 2)
def r1588 : Rec := { k := 185, l := 3, Ln := 184, Ld := 3, op := false, Hn := 297, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -61, J := 1 }
def rt1588 : Nat × Nat × Nat := (2, 59, 2)
def r1589 : Rec := { k := 185, l := 3, Ln := 297, Ld := 4, op := false, Hn := 183, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -74, J := 1 }
def rt1589 : Nat × Nat × Nat := (2, 72, 2)
def r1590 : Rec := { k := 185, l := 3, Ln := 183, Ld := 2, op := false, Hn := 185, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -274, J := 3 }
def rt1590 : Nat × Nat × Nat := (1, 88, 2)
def r1591 : Rec := { k := 186, l := 3, Ln := 185, Ld := 3, op := false, Hn := 149, Hd := 2, w := 5, x := 2, y := 1, u := 1, v := 0, I := -61, J := 1 }
def rt1591 : Nat × Nat × Nat := (2, 59, 2)
def r1592 : Rec := { k := 186, l := 3, Ln := 149, Ld := 2, op := false, Hn := 274, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -74, J := 1 }
def rt1592 : Nat × Nat × Nat := (2, 72, 2)
def r1593 : Rec := { k := 186, l := 3, Ln := 274, Ld := 3, op := false, Hn := 93, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -456, J := 5 }
def rt1593 : Nat × Nat × Nat := (0, 84, 2)
def r1594 : Rec := { k := 187, l := 3, Ln := 62, Ld := 1, op := false, Hn := 299, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -61, J := 1 }
def rt1594 : Nat × Nat × Nat := (2, 59, 2)
def r1595 : Rec := { k := 187, l := 3, Ln := 299, Ld := 4, op := false, Hn := 253, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -224, J := 3 }
def rt1595 : Nat × Nat × Nat := (1, 36, 2)
def r1596 : Rec := { k := 187, l := 3, Ln := 253, Ld := 3, op := false, Hn := 187, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -84, J := 1 }
def rt1596 : Nat × Nat × Nat := (2, 82, 2)
def r1597 : Rec := { k := 188, l := 3, Ln := 187, Ld := 3, op := false, Hn := 151, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1597 : Nat × Nat × Nat := (2, 60, 2)
def r1598 : Rec := { k := 188, l := 3, Ln := 151, Ld := 2, op := false, Hn := 278, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -75, J := 1 }
def rt1598 : Nat × Nat × Nat := (2, 73, 2)
def r1599 : Rec := { k := 188, l := 3, Ln := 278, Ld := 3, op := false, Hn := 94, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -92, J := 1 }
def rt1599 : Nat × Nat × Nat := (2, 90, 2)
def r1600 : Rec := { k := 189, l := 3, Ln := 188, Ld := 3, op := false, Hn := 76, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1600 : Nat × Nat × Nat := (2, 60, 2)
def r1601 : Rec := { k := 189, l := 3, Ln := 76, Ld := 1, op := false, Hn := 93, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -75, J := 1 }
def rt1601 : Nat × Nat × Nat := (2, 73, 2)
def r1602 : Rec := { k := 189, l := 3, Ln := 93, Ld := 1, op := false, Hn := 189, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -92, J := 1 }
def rt1602 : Nat × Nat × Nat := (2, 90, 2)
def r1603 : Rec := { k := 190, l := 3, Ln := 63, Ld := 1, op := false, Hn := 76, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1603 : Nat × Nat × Nat := (2, 60, 2)
def r1604 : Rec := { k := 190, l := 3, Ln := 76, Ld := 1, op := false, Hn := 93, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -75, J := 1 }
def rt1604 : Nat × Nat × Nat := (2, 73, 2)
def r1605 : Rec := { k := 190, l := 3, Ln := 93, Ld := 1, op := false, Hn := 95, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -92, J := 1 }
def rt1605 : Nat × Nat × Nat := (2, 90, 2)
def r1606 : Rec := { k := 191, l := 3, Ln := 190, Ld := 3, op := false, Hn := 307, Hd := 4, w := 5, x := 2, y := 1, u := 1, v := 0, I := -63, J := 1 }
def rt1606 : Nat × Nat × Nat := (2, 61, 2)
def r1607 : Rec := { k := 191, l := 3, Ln := 307, Ld := 4, op := false, Hn := 347, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -230, J := 3 }
def rt1607 : Nat × Nat × Nat := (1, 38, 2)
def r1608 : Rec := { k := 191, l := 3, Ln := 347, Ld := 4, op := false, Hn := 191, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -260, J := 3 }
def rt1608 : Nat × Nat × Nat := (1, 68, 2)
def r1609 : Rec := { k := 192, l := 3, Ln := 191, Ld := 3, op := false, Hn := 77, Hd := 1, w := 5, x := 2, y := 1, u := 1, v := 0, I := -63, J := 1 }
def rt1609 : Nat × Nat × Nat := (2, 61, 2)
def r1610 : Rec := { k := 192, l := 3, Ln := 77, Ld := 1, op := false, Hn := 94, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -76, J := 1 }
def rt1610 : Nat × Nat × Nat := (2, 74, 2)
def r1611 : Rec := { k := 192, l := 3, Ln := 94, Ld := 1, op := false, Hn := 96, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := 96, J := -1 }
def rt1611 : Nat × Nat × Nat := (3, 93, 2)
def r1612 : Rec := { k := 193, l := 3, Ln := 64, Ld := 1, op := false, Hn := 77, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -62, J := 1 }
def rt1612 : Nat × Nat × Nat := (2, 60, 2)
def r1613 : Rec := { k := 193, l := 3, Ln := 77, Ld := 1, op := false, Hn := 94, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -76, J := 1 }
def rt1613 : Nat × Nat × Nat := (2, 74, 2)
def r1614 : Rec := { k := 193, l := 3, Ln := 94, Ld := 1, op := false, Hn := 193, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -92, J := 1 }
def rt1614 : Nat × Nat × Nat := (2, 90, 2)
def r1615 : Rec := { k := 194, l := 3, Ln := 193, Ld := 3, op := false, Hn := 78, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1615 : Nat × Nat × Nat := (2, 62, 2)
def r1616 : Rec := { k := 194, l := 3, Ln := 78, Ld := 1, op := false, Hn := 286, Hd := 3, w := 5, x := 2, y := 1, u := 1, v := 0, I := -77, J := 1 }
def rt1616 : Nat × Nat × Nat := (2, 75, 2)
def r1617 : Rec := { k := 194, l := 3, Ln := 286, Ld := 3, op := false, Hn := 97, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -476, J := 5 }
def rt1617 : Nat × Nat × Nat := (0, 88, 2)
def r1618 : Rec := { k := 195, l := 3, Ln := 194, Ld := 3, op := false, Hn := 313, Hd := 4, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1618 : Nat × Nat × Nat := (2, 62, 2)
def r1619 : Rec := { k := 195, l := 3, Ln := 313, Ld := 4, op := false, Hn := 193, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1619 : Nat × Nat × Nat := (2, 76, 2)
def r1620 : Rec := { k := 195, l := 3, Ln := 193, Ld := 2, op := false, Hn := 195, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -96, J := 1 }
def rt1620 : Nat × Nat × Nat := (2, 94, 2)
def r1621 : Rec := { k := 196, l := 3, Ln := 65, Ld := 1, op := false, Hn := 157, Hd := 2, w := 5, x := 2, y := 1, u := 0, v := 0, I := -64, J := 1 }
def rt1621 : Nat × Nat × Nat := (2, 62, 2)
def r1622 : Rec := { k := 196, l := 3, Ln := 157, Ld := 2, op := false, Hn := 289, Hd := 3, w := 5, x := 2, y := 1, u := 0, v := 0, I := -78, J := 1 }
def rt1622 : Nat × Nat × Nat := (2, 76, 2)
def r1623 : Rec := { k := 196, l := 3, Ln := 289, Ld := 3, op := false, Hn := 98, Hd := 1, w := 5, x := 2, y := 1, u := 0, v := 0, I := -96, J := 1 }
def rt1623 : Nat × Nat × Nat := (2, 94, 2)

def s0 : SHead := { k := 4, l := 3, w := 10, o := 3, x := 2, y := 4, s := 1, t0 := 4, aN := 1, aD := 1, bN := 15, bD := 14, op := true, pt := false, I := 15, J := -14 }
def s1 : SHead := { k := 4, l := 3, w := 10, o := 3, x := 2, y := 3, s := 1, t0 := 4, aN := 15, aD := 14, bN := 13, bD := 12, op := false, pt := false, I := 13, J := -12 }
def s2 : SHead := { k := 4, l := 3, w := 11, o := 2, x := 2, y := 3, s := 1, t0 := 4, aN := 13, aD := 12, bN := 11, bD := 10, op := false, pt := false, I := 11, J := -10 }
def s3 : SHead := { k := 4, l := 3, w := 11, o := 3, x := 2, y := 3, s := 1, t0 := 4, aN := 11, aD := 10, bN := 9, bD := 8, op := false, pt := false, I := 9, J := -8 }
def s4 : SHead := { k := 4, l := 3, w := 12, o := 3, x := 2, y := 4, s := 1, t0 := 4, aN := 9, aD := 8, bN := 7, bD := 6, op := false, pt := false, I := 7, J := -6 }
def s5 : SHead := { k := 4, l := 3, w := 11, o := 3, x := 2, y := 3, s := 0, t0 := 3, aN := 7, aD := 6, bN := 6, bD := 5, op := false, pt := false, I := 6, J := -5 }
def s6 : SHead := { k := 4, l := 3, w := 12, o := 4, x := 2, y := 3, s := 1, t0 := 4, aN := 6, aD := 5, bN := 5, bD := 4, op := false, pt := false, I := 5, J := -4 }
def s7 : SHead := { k := 4, l := 3, w := 13, o := 4, x := 3, y := 3, s := 1, t0 := 3, aN := 5, aD := 4, bN := 9, bD := 7, op := false, pt := false, I := 9, J := -7 }
def s8 : SHead := { k := 4, l := 3, w := 12, o := 4, x := 2, y := 3, s := 0, t0 := 3, aN := 9, aD := 7, bN := 4, bD := 3, op := false, pt := false, I := 4, J := -3 }
def s9 : SHead := { k := 4, l := 3, w := 13, o := 4, x := 3, y := 2, s := 1, t0 := 3, aN := 4, aD := 3, bN := 7, bD := 5, op := false, pt := false, I := 7, J := -5 }
def s10 : SHead := { k := 4, l := 3, w := 13, o := 4, x := 3, y := 2, s := 0, t0 := 3, aN := 7, aD := 5, bN := 3, bD := 2, op := false, pt := false, I := -4, J := 3 }
def s11 : SHead := { k := 4, l := 3, w := 14, o := 3, x := 4, y := 2, s := 1, t0 := 3, aN := 3, aD := 2, bN := 5, bD := 3, op := false, pt := false, I := 5, J := -3 }
def s12 : SHead := { k := 4, l := 3, w := 13, o := 3, x := 4, y := 2, s := 0, t0 := 3, aN := 5, aD := 3, bN := 2, bD := 1, op := false, pt := false, I := 2, J := -1 }
def s13 : SHead := { k := 5, l := 3, w := 7, o := 3, x := 1, y := 3, s := 1, t0 := 3, aN := 4, aD := 3, bN := 7, bD := 5, op := false, pt := false, I := 7, J := -5 }
def s14 : SHead := { k := 5, l := 3, w := 9, o := 2, x := 2, y := 3, s := 2, t0 := 3, aN := 7, aD := 5, bN := 3, bD := 2, op := false, pt := false, I := -4, J := 3 }
def s15 : SHead := { k := 5, l := 3, w := 9, o := 3, x := 2, y := 2, s := 2, t0 := 3, aN := 3, aD := 2, bN := 8, bD := 5, op := false, pt := false, I := 8, J := -5 }
def s16 : SHead := { k := 5, l := 3, w := 9, o := 3, x := 2, y := 2, s := 3, t0 := 3, aN := 8, aD := 5, bN := 5, bD := 3, op := false, pt := false, I := 5, J := -3 }
def s17 : SHead := { k := 5, l := 3, w := 11, o := 3, x := 3, y := 2, s := 4, t0 := 3, aN := 5, aD := 3, bN := 2, bD := 1, op := false, pt := false, I := 2, J := -1 }
def s18 : SHead := { k := 5, l := 3, w := 11, o := 3, x := 3, y := 2, s := 3, t0 := 2, aN := 2, aD := 1, bN := 5, bD := 2, op := false, pt := false, I := 5, J := -2 }
def s19 : SHead := { k := 6, l := 3, w := 8, o := 3, x := 2, y := 3, s := 0, t0 := 3, aN := 5, aD := 3, bN := 7, bD := 4, op := false, pt := false, I := 2, J := -1 }
def s20 : SHead := { k := 6, l := 3, w := 7, o := 3, x := 1, y := 3, s := 1, t0 := 3, aN := 7, aD := 4, bN := 9, bD := 5, op := false, pt := false, I := 9, J := -5 }
def s21 : SHead := { k := 6, l := 3, w := 8, o := 2, x := 2, y := 2, s := 0, t0 := 3, aN := 9, aD := 5, bN := 2, bD := 1, op := false, pt := false, I := 2, J := -1 }
def s22 : SHead := { k := 6, l := 3, w := 11, o := 2, x := 3, y := 3, s := 1, t0 := 3, aN := 2, aD := 1, bN := 11, bD := 5, op := false, pt := false, I := 11, J := -5 }
def s23 : SHead := { k := 6, l := 3, w := 10, o := 2, x := 3, y := 2, s := 0, t0 := 3, aN := 11, aD := 5, bN := 5, bD := 2, op := false, pt := false, I := -2, J := 1 }
def s24 : SHead := { k := 6, l := 3, w := 9, o := 3, x := 4, y := 1, s := 1, t0 := 1, aN := 5, aD := 2, bN := 3, bD := 1, op := false, pt := false, I := 3, J := -1 }
def s25 : SHead := { k := 7, l := 3, w := 8, o := 3, x := 2, y := 3, s := 3, t0 := 3, aN := 2, aD := 1, bN := 2, bD := 1, op := false, pt := true, I := 15, J := -7 }
def s26 : SHead := { k := 7, l := 3, w := 5, o := 2, x := 1, y := 2, s := 1, t0 := 2, aN := 2, aD := 1, bN := 17, bD := 8, op := true, pt := false, I := 17, J := -8 }
def s27 : SHead := { k := 7, l := 3, w := 7, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 17, aD := 8, bN := 17, bD := 8, op := false, pt := true, I := 15, J := -7 }
def s28 : SHead := { k := 7, l := 3, w := 7, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 17, aD := 8, bN := 15, bD := 7, op := true, pt := false, I := 15, J := -7 }
def s29 : SHead := { k := 7, l := 3, w := 7, o := 2, x := 2, y := 2, s := 2, t0 := 3, aN := 15, aD := 7, bN := 15, bD := 7, op := false, pt := true, I := -2, J := 1 }
def s30 : SHead := { k := 7, l := 3, w := 7, o := 2, x := 2, y := 2, s := 2, t0 := 3, aN := 15, aD := 7, bN := 11, bD := 5, op := true, pt := false, I := -2, J := 1 }
def s31 : SHead := { k := 7, l := 3, w := 7, o := 3, x := 2, y := 2, s := 3, t0 := 2, aN := 11, aD := 5, bN := 11, bD := 5, op := false, pt := true, I := 9, J := -4 }
def s32 : SHead := { k := 7, l := 3, w := 7, o := 3, x := 2, y := 2, s := 3, t0 := 2, aN := 11, aD := 5, bN := 9, bD := 4, op := true, pt := false, I := 9, J := -4 }
def s33 : SHead := { k := 7, l := 3, w := 8, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 9, aD := 4, bN := 9, bD := 4, op := false, pt := true, I := 25, J := -11 }
def s34 : SHead := { k := 7, l := 3, w := 8, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 9, aD := 4, bN := 7, bD := 3, op := true, pt := false, I := 7, J := -3 }
def s35 : SHead := { k := 7, l := 3, w := 9, o := 2, x := 3, y := 2, s := 4, t0 := 3, aN := 7, aD := 3, bN := 7, bD := 3, op := false, pt := true, I := 12, J := -5 }
def s36 : SHead := { k := 7, l := 3, w := 8, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 7, aD := 3, bN := 5, bD := 2, op := true, pt := false, I := -7, J := 3 }
def s37 : SHead := { k := 7, l := 3, w := 8, o := 2, x := 2, y := 2, s := 3, t0 := 3, aN := 5, aD := 2, bN := 5, bD := 2, op := false, pt := true, I := 13, J := -5 }
def s38 : SHead := { k := 7, l := 3, w := 9, o := 2, x := 3, y := 2, s := 3, t0 := 3, aN := 5, aD := 2, bN := 8, bD := 3, op := true, pt := false, I := 3, J := -1 }
def s39 : SHead := { k := 7, l := 3, w := 9, o := 2, x := 3, y := 2, s := 3, t0 := 3, aN := 8, aD := 3, bN := 8, bD := 3, op := false, pt := true, I := -13, J := 5 }
def s40 : SHead := { k := 7, l := 3, w := 9, o := 2, x := 3, y := 2, s := 3, t0 := 3, aN := 8, aD := 3, bN := 3, bD := 1, op := true, pt := false, I := 3, J := -1 }
def s41 : SHead := { k := 7, l := 3, w := 10, o := 2, x := 4, y := 2, s := 5, t0 := 2, aN := 3, aD := 1, bN := 3, bD := 1, op := false, pt := true, I := -11, J := 4 }
def s42 : SHead := { k := 7, l := 3, w := 8, o := 2, x := 4, y := 1, s := 5, t0 := 1, aN := 3, aD := 1, bN := 7, bD := 2, op := true, pt := false, I := -3, J := 1 }
def s43 : SHead := { k := 8, l := 3, w := 6, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 7, aD := 3, bN := 7, bD := 3, op := false, pt := true, I := 5, J := -2 }
def s44 : SHead := { k := 8, l := 3, w := 6, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 12, aD := 5, bN := 12, bD := 5, op := false, pt := true, I := 5, J := -2 }
def s45 : SHead := { k := 8, l := 3, w := 6, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 12, aD := 5, bN := 5, bD := 2, op := true, pt := false, I := 5, J := -2 }
def s46 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 5, aD := 2, bN := 5, bD := 2, op := false, pt := true, I := 23, J := -9 }
def s47 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 5, aD := 2, bN := 13, bD := 5, op := true, pt := false, I := 13, J := -5 }
def s48 : SHead := { k := 8, l := 3, w := 8, o := 2, x := 2, y := 3, s := 0, t0 := 3, aN := 13, aD := 5, bN := 13, bD := 5, op := false, pt := true, I := 34, J := -13 }
def s49 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 2, y := 2, s := 0, t0 := 3, aN := 13, aD := 5, bN := 8, bD := 3, op := true, pt := false, I := 8, J := -3 }
def s50 : SHead := { k := 8, l := 3, w := 7, o := 3, x := 2, y := 2, s := 1, t0 := 2, aN := 8, aD := 3, bN := 8, bD := 3, op := false, pt := true, I := 11, J := -4 }
def s51 : SHead := { k := 8, l := 3, w := 8, o := 3, x := 3, y := 2, s := 1, t0 := 2, aN := 8, aD := 3, bN := 11, bD := 4, op := true, pt := false, I := 11, J := -4 }
def s52 : SHead := { k := 8, l := 3, w := 9, o := 2, x := 3, y := 2, s := 1, t0 := 3, aN := 11, aD := 4, bN := 11, bD := 4, op := false, pt := true, I := 25, J := -9 }
def s53 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 11, aD := 4, bN := 14, bD := 5, op := true, pt := false, I := -11, J := 4 }
def s54 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 14, aD := 5, bN := 14, bD := 5, op := false, pt := true, I := 17, J := -6 }
def s55 : SHead := { k := 8, l := 3, w := 7, o := 3, x := 2, y := 2, s := 0, t0 := 2, aN := 14, aD := 5, bN := 3, bD := 1, op := true, pt := false, I := 6, J := -2 }
def s56 : SHead := { k := 8, l := 3, w := 9, o := 2, x := 3, y := 2, s := 0, t0 := 3, aN := 3, aD := 1, bN := 3, bD := 1, op := false, pt := true, I := 10, J := -3 }
def s57 : SHead := { k := 8, l := 3, w := 9, o := 2, x := 3, y := 2, s := 1, t0 := 3, aN := 3, aD := 1, bN := 11, bD := 3, op := true, pt := false, I := -3, J := 1 }
def s58 : SHead := { k := 8, l := 3, w := 7, o := 2, x := 3, y := 1, s := 1, t0 := 2, aN := 11, aD := 3, bN := 11, bD := 3, op := false, pt := true, I := 15, J := -4 }
def s59 : SHead := { k := 8, l := 3, w := 5, o := 2, x := 2, y := 1, s := 1, t0 := 1, aN := 11, aD := 3, bN := 4, bD := 1, op := true, pt := false, I := -11, J := 3 }
def s60 : SHead := { k := 9, l := 3, w := 7, o := 3, x := 2, y := 2, s := 3, t0 := 2, aN := 3, aD := 1, bN := 3, bD := 1, op := false, pt := true, I := 19, J := -6 }
def s61 : SHead := { k := 9, l := 3, w := 7, o := 3, x := 2, y := 2, s := 3, t0 := 2, aN := 3, aD := 1, bN := 13, bD := 4, op := true, pt := false, I := 13, J := -4 }
def s62 : SHead := { k := 9, l := 3, w := 8, o := 2, x := 3, y := 2, s := 3, t0 := 2, aN := 13, aD := 4, bN := 13, bD := 4, op := false, pt := true, I := 7, J := -2 }
def s63 : SHead := { k := 9, l := 3, w := 7, o := 2, x := 2, y := 2, s := 3, t0 := 2, aN := 13, aD := 4, bN := 10, bD := 3, op := true, pt := false, I := -13, J := 4 }
def s64 : SHead := { k := 9, l := 3, w := 8, o := 2, x := 3, y := 2, s := 3, t0 := 2, aN := 10, aD := 3, bN := 10, bD := 3, op := false, pt := true, I := -13, J := 4 }
def s65 : SHead := { k := 9, l := 3, w := 8, o := 2, x := 3, y := 2, s := 3, t0 := 2, aN := 10, aD := 3, bN := 7, bD := 2, op := true, pt := false, I := 7, J := -2 }
def s66 : SHead := { k := 9, l := 3, w := 7, o := 3, x := 3, y := 1, s := 4, t0 := 1, aN := 7, aD := 2, bN := 7, bD := 2, op := false, pt := true, I := 18, J := -5 }
def s67 : SHead := { k := 9, l := 3, w := 7, o := 2, x := 3, y := 1, s := 3, t0 := 2, aN := 7, aD := 2, bN := 4, bD := 1, op := true, pt := false, I := -7, J := 2 }
def s68 : SHead := { k := 9, l := 3, w := 8, o := 2, x := 4, y := 1, s := 5, t0 := 2, aN := 4, aD := 1, bN := 4, bD := 1, op := false, pt := true, I := 9, J := -2 }
def s69 : SHead := { k := 9, l := 3, w := 6, o := 2, x := 3, y := 1, s := 4, t0 := 1, aN := 4, aD := 1, bN := 9, bD := 2, op := true, pt := false, I := -4, J := 1 }
def s70 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 3, aD := 1, bN := 3, bD := 1, op := false, pt := true, I := 13, J := -4 }
def s71 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 0, t0 := 2, aN := 13, aD := 4, bN := 13, bD := 4, op := false, pt := true, I := 20, J := -6 }
def s72 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 0, t0 := 2, aN := 23, aD := 7, bN := 23, bD := 7, op := false, pt := true, I := 20, J := -6 }
def s73 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 0, t0 := 2, aN := 33, aD := 10, bN := 33, bD := 10, op := false, pt := true, I := 20, J := -6 }
def s74 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 0, t0 := 2, aN := 33, aD := 10, bN := 10, bD := 3, op := true, pt := false, I := 20, J := -6 }
def s75 : SHead := { k := 10, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 10, aD := 3, bN := 10, bD := 3, op := false, pt := true, I := 17, J := -5 }
def s76 : SHead := { k := 10, l := 3, w := 6, o := 2, x := 2, y := 2, s := 1, t0 := 2, aN := 10, aD := 3, bN := 7, bD := 2, op := true, pt := false, I := 7, J := -2 }
def s77 : SHead := { k := 10, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 7, aD := 2, bN := 7, bD := 2, op := false, pt := true, I := 25, J := -7 }
def s78 : SHead := { k := 10, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 7, aD := 2, bN := 11, bD := 3, op := true, pt := false, I := 11, J := -3 }
def s79 : SHead := { k := 10, l := 3, w := 8, o := 3, x := 3, y := 2, s := 1, t0 := 2, aN := 11, aD := 3, bN := 11, bD := 3, op := false, pt := true, I := 15, J := -4 }
def s80 : SHead := { k := 10, l := 3, w := 7, o := 3, x := 3, y := 1, s := 1, t0 := 1, aN := 11, aD := 3, bN := 4, bD := 1, op := true, pt := false, I := -11, J := 3 }
def s81 : SHead := { k := 10, l := 3, w := 7, o := 2, x := 3, y := 1, s := 1, t0 := 2, aN := 4, aD := 1, bN := 4, bD := 1, op := false, pt := true, I := 17, J := -4 }
def s82 : SHead := { k := 10, l := 3, w := 5, o := 2, x := 2, y := 1, s := 0, t0 := 1, aN := 4, aD := 1, bN := 9, bD := 2, op := true, pt := false, I := -4, J := 1 }
def s83 : SHead := { k := 10, l := 3, w := 5, o := 2, x := 2, y := 1, s := 1, t0 := 1, aN := 9, aD := 2, bN := 9, bD := 2, op := false, pt := true, I := -13, J := 3 }
def s84 : SHead := { k := 10, l := 3, w := 5, o := 2, x := 2, y := 1, s := 1, t0 := 1, aN := 9, aD := 2, bN := 5, bD := 1, op := true, pt := false, I := 5, J := -1 }
def s85 : SHead := { k := 11, l := 3, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 2, aN := 7, aD := 2, bN := 7, bD := 2, op := false, pt := true, I := 36, J := -10 }
def s86 : SHead := { k := 11, l := 3, w := 6, o := 2, x := 2, y := 2, s := 3, t0 := 2, aN := 11, aD := 3, bN := 11, bD := 3, op := false, pt := true, I := 15, J := -4 }
def s87 : SHead := { k := 11, l := 3, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 2, aN := 15, aD := 4, bN := 15, bD := 4, op := false, pt := true, I := 38, J := -10 }
def s88 : SHead := { k := 11, l := 3, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 2, aN := 19, aD := 5, bN := 19, bD := 5, op := false, pt := true, I := 8, J := -2 }
def s89 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 2, t0 := 1, aN := 17, aD := 4, bN := 17, bD := 4, op := false, pt := true, I := -4, J := 1 }
def s90 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 2, t0 := 1, aN := 13, aD := 3, bN := 13, bD := 3, op := false, pt := true, I := -4, J := 1 }
def s91 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 22, aD := 5, bN := 22, bD := 5, op := false, pt := true, I := -13, J := 3 }
def s92 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 2, t0 := 1, aN := 31, aD := 7, bN := 31, bD := 7, op := false, pt := true, I := -22, J := 5 }
def s93 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 31, aD := 7, bN := 9, bD := 2, op := true, pt := false, I := -31, J := 7 }
def s94 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 2, t0 := 1, aN := 9, aD := 2, bN := 9, bD := 2, op := false, pt := true, I := -4, J := 1 }
def s95 : SHead := { k := 11, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 9, aD := 2, bN := 5, bD := 1, op := true, pt := false, I := 5, J := -1 }
def s96 : SHead := { k := 11, l := 3, w := 7, o := 2, x := 4, y := 1, s := 4, t0 := 1, aN := 5, aD := 1, bN := 5, bD := 1, op := false, pt := true, I := 16, J := -3 }
def s97 : SHead := { k := 11, l := 3, w := 6, o := 2, x := 3, y := 1, s := 3, t0 := 1, aN := 5, aD := 1, bN := 11, bD := 2, op := true, pt := false, I := -5, J := 1 }
def s98 : SHead := { k := 11, l := 3, w := 7, o := 3, x := 2, y := 2, s := 3, t0 := 2, aN := 4, aD := 1, bN := 4, bD := 1, op := false, pt := true, I := 17, J := -4 }
def s99 : SHead := { k := 12, l := 3, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 3, aN := 4, aD := 1, bN := 4, bD := 1, op := false, pt := true, I := -3, J := 1 }
def s100 : SHead := { k := 12, l := 3, w := 8, o := 2, x := 3, y := 2, s := 0, t0 := 3, aN := 9, aD := 2, bN := 9, bD := 2, op := false, pt := true, I := 14, J := -3 }
def s101 : SHead := { k := 12, l := 3, w := 5, o := 2, x := 2, y := 1, s := 1, t0 := 1, aN := 5, aD := 1, bN := 6, bD := 1, op := true, pt := false, I := -5, J := 1 }
def s102 : SHead := { k := 12, l := 3, w := 8, o := 2, x := 4, y := 1, s := 1, t0 := 2, aN := 5, aD := 1, bN := 5, bD := 1, op := false, pt := true, I := -29, J := 6 }
def s103 : SHead := { k := 13, l := 3, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 2, aN := 9, aD := 2, bN := 9, bD := 2, op := false, pt := true, I := 10, J := -2 }
def s104 : SHead := { k := 13, l := 3, w := 7, o := 2, x := 3, y := 1, s := 3, t0 := 2, aN := 5, aD := 1, bN := 5, bD := 1, op := false, pt := true, I := -29, J := 6 }
def s105 : SHead := { k := 13, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 16, aD := 3, bN := 16, bD := 3, op := false, pt := true, I := 27, J := -5 }
def s106 : SHead := { k := 13, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 43, aD := 8, bN := 43, bD := 8, op := false, pt := true, I := 27, J := -5 }
def s107 : SHead := { k := 13, l := 3, w := 5, o := 2, x := 2, y := 1, s := 2, t0 := 1, aN := 43, aD := 8, bN := 6, bD := 1, op := true, pt := false, I := -16, J := 3 }
def s108 : SHead := { k := 13, l := 3, w := 7, o := 2, x := 4, y := 1, s := 5, t0 := 1, aN := 6, aD := 1, bN := 6, bD := 1, op := false, pt := true, I := 19, J := -3 }
def s109 : SHead := { k := 13, l := 3, w := 7, o := 2, x := 4, y := 1, s := 4, t0 := 1, aN := 6, aD := 1, bN := 13, bD := 2, op := true, pt := false, I := -6, J := 1 }
def s110 : SHead := { k := 14, l := 3, w := 8, o := 2, x := 3, y := 2, s := 0, t0 := 3, aN := 5, aD := 1, bN := 5, bD := 1, op := false, pt := true, I := 6, J := -1 }
def s111 : SHead := { k := 14, l := 3, w := 5, o := 2, x := 2, y := 1, s := 0, t0 := 1, aN := 11, aD := 2, bN := 11, bD := 2, op := false, pt := true, I := -16, J := 3 }
def s112 : SHead := { k := 14, l := 3, w := 5, o := 2, x := 2, y := 1, s := 0, t0 := 1, aN := 23, aD := 4, bN := 23, bD := 4, op := false, pt := true, I := 6, J := -1 }
def s113 : SHead := { k := 14, l := 3, w := 5, o := 2, x := 2, y := 1, s := 1, t0 := 1, aN := 6, aD := 1, bN := 6, bD := 1, op := false, pt := true, I := -5, J := 1 }
def s114 : SHead := { k := 15, l := 3, w := 6, o := 2, x := 2, y := 2, s := 3, t0 := 2, aN := 5, aD := 1, bN := 5, bD := 1, op := false, pt := true, I := 51, J := -10 }
def s115 : SHead := { k := 15, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 6, aD := 1, bN := 6, bD := 1, op := false, pt := true, I := 19, J := -3 }
def s116 : SHead := { k := 15, l := 3, w := 8, o := 2, x := 5, y := 1, s := 6, t0 := 1, aN := 7, aD := 1, bN := 7, bD := 1, op := false, pt := true, I := 22, J := -3 }
def s117 : SHead := { k := 16, l := 3, w := 6, o := 2, x := 3, y := 1, s := 0, t0 := 1, aN := 7, aD := 1, bN := 7, bD := 1, op := false, pt := true, I := -48, J := 7 }
def s118 : SHead := { k := 17, l := 3, w := 6, o := 2, x := 3, y := 1, s := 4, t0 := 1, aN := 7, aD := 1, bN := 7, bD := 1, op := false, pt := true, I := 8, J := -1 }
def s119 : SHead := { k := 18, l := 3, w := 7, o := 2, x := 4, y := 1, s := 1, t0 := 1, aN := 8, aD := 1, bN := 8, bD := 1, op := false, pt := true, I := 25, J := -3 }
def s120 : SHead := { k := 19, l := 3, w := 5, o := 2, x := 2, y := 1, s := 3, t0 := 1, aN := 8, aD := 1, bN := 8, bD := 1, op := false, pt := true, I := 41, J := -5 }
def s121 : SHead := { k := 5, l := 4, w := 5, o := 2, x := 1, y := 2, s := 1, t0 := 0, aN := 1, aD := 1, bN := 11, bD := 10, op := true, pt := false, I := 11, J := -10 }
def s122 : SHead := { k := 5, l := 4, w := 8, o := 2, x := 2, y := 3, s := 2, t0 := 0, aN := 11, aD := 10, bN := 8, bD := 7, op := false, pt := false, I := -2, J := 2 }
def s123 : SHead := { k := 5, l := 4, w := 7, o := 3, x := 2, y := 2, s := 2, t0 := 1, aN := 8, aD := 7, bN := 6, bD := 5, op := false, pt := false, I := 6, J := -5 }
def s124 : SHead := { k := 5, l := 4, w := 8, o := 3, x := 2, y := 2, s := 3, t0 := 0, aN := 6, aD := 5, bN := 4, bD := 3, op := false, pt := false, I := -7, J := 6 }
def s125 : SHead := { k := 5, l := 4, w := 9, o := 2, x := 3, y := 2, s := 3, t0 := 1, aN := 4, aD := 3, bN := 5, bD := 3, op := false, pt := false, I := -1, J := 1 }
def s126 : SHead := { k := 6, l := 4, w := 6, o := 2, x := 1, y := 3, s := 0, t0 := 1, aN := 5, aD := 4, bN := 5, bD := 4, op := false, pt := true, I := 4, J := -3 }
def s127 : SHead := { k := 6, l := 4, w := 8, o := 2, x := 2, y := 3, s := 1, t0 := 0, aN := 4, aD := 3, bN := 4, bD := 3, op := false, pt := true, I := 27, J := -20 }
def s128 : SHead := { k := 6, l := 4, w := 5, o := 2, x := 1, y := 2, s := 1, t0 := 0, aN := 19, aD := 14, bN := 19, bD := 14, op := false, pt := true, I := 11, J := -8 }
def s129 : SHead := { k := 6, l := 4, w := 5, o := 2, x := 1, y := 2, s := 1, t0 := 0, aN := 19, aD := 14, bN := 11, bD := 8, op := true, pt := false, I := 11, J := -8 }
def s130 : SHead := { k := 6, l := 4, w := 5, o := 2, x := 1, y := 2, s := 1, t0 := 1, aN := 11, aD := 8, bN := 11, bD := 8, op := false, pt := true, I := 7, J := -5 }
def s131 : SHead := { k := 6, l := 4, w := 8, o := 2, x := 2, y := 3, s := 0, t0 := 1, aN := 11, aD := 8, bN := 3, bD := 2, op := true, pt := false, I := -4, J := 3 }
def s132 : SHead := { k := 6, l := 4, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 1, aN := 3, aD := 2, bN := 3, bD := 2, op := false, pt := true, I := 5, J := -3 }
def s133 : SHead := { k := 6, l := 4, w := 7, o := 2, x := 2, y := 2, s := 1, t0 := 1, aN := 3, aD := 2, bN := 5, bD := 3, op := true, pt := false, I := 5, J := -3 }
def s134 : SHead := { k := 6, l := 4, w := 8, o := 2, x := 3, y := 2, s := 1, t0 := 0, aN := 5, aD := 3, bN := 5, bD := 3, op := false, pt := true, I := -13, J := 8 }
def s135 : SHead := { k := 6, l := 4, w := 8, o := 2, x := 3, y := 2, s := 0, t0 := 1, aN := 5, aD := 3, bN := 9, bD := 5, op := true, pt := false, I := 2, J := -1 }
def s136 : SHead := { k := 6, l := 4, w := 8, o := 2, x := 3, y := 2, s := 1, t0 := 0, aN := 9, aD := 5, bN := 9, bD := 5, op := false, pt := true, I := 11, J := -6 }
def s137 : SHead := { k := 6, l := 4, w := 5, o := 2, x := 2, y := 1, s := 0, t0 := 1, aN := 9, aD := 5, bN := 2, bD := 1, op := true, pt := false, I := 2, J := -1 }
def s138 : SHead := { k := 7, l := 4, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 1, aN := 3, aD := 2, bN := 3, bD := 2, op := false, pt := true, I := 14, J := -9 }
def s139 : SHead := { k := 7, l := 4, w := 6, o := 2, x := 2, y := 2, s := 2, t0 := 0, aN := 8, aD := 5, bN := 8, bD := 5, op := false, pt := true, I := 10, J := -6 }
def s140 : SHead := { k := 7, l := 4, w := 8, o := 2, x := 2, y := 3, s := 3, t0 := 0, aN := 5, aD := 3, bN := 5, bD := 3, op := false, pt := true, I := 27, J := -16 }
def s141 : SHead := { k := 7, l := 4, w := 8, o := 2, x := 3, y := 2, s := 3, t0 := 0, aN := 2, aD := 1, bN := 2, bD := 1, op := false, pt := true, I := -3, J := 2 }
def s142 : SHead := { k := 8, l := 4, w := 9, o := 2, x := 3, y := 3, s := 1, t0 := 0, aN := 2, aD := 1, bN := 2, bD := 1, op := false, pt := true, I := 21, J := -10 }
def s143 : SHead := { k := 9, l := 4, w := 6, o := 2, x := 2, y := 2, s := 3, t0 := 0, aN := 2, aD := 1, bN := 2, bD := 1, op := false, pt := true, I := 21, J := -10 }

end JSP773.DChain.Recs