/-
Appendix D, §4.1 — the generated coverage layer: all 410 unequal-length pairs.

Machine-written by `gen_chain_lean.py` from `rank-intervals.json` (1,624 rank records) and
`small-identities.json` (144 small-length identities).  Each pair gets its chain, the two
`decide`d chain facts, and `excluded_k_l`, which says: if every record of the pair excludes
its own slopes, the pair has no admissible slope left.  §4.1 consumes `excluded_k_l`; the
per-record theorems are its hypotheses.

Slopes are `ρ = p / q`, arguments in the order `(q, p)`.  Admissible range of a pair:
`(k-1)/l ≤ ρ < k/(l-1)`, intersected with `ρ > 1` from condition (1); a left end above 1 is
**closed**, which is why `excluded_k_l`'s first hypothesis is `≤` for those pairs and `<`
for the pairs whose left end is 1.

The links are `recLink`/`srecLink` applied to the records of `DChainRecs`, never endpoint
literals, so a chain cannot claim an interval its record does not have; the `decide`s below
check the tiling against the record data itself.
-/
import JSP773.DChainRecs

namespace JSP773.DChain.Data

/-- `(4,3)`: 13 links, `(1, 2)`. -/
def ch4_3 : List Link :=
  [srecLink Recs.s0  -- open_ 1..15/14
  , srecLink Recs.s1  -- closed 15/14..13/12
  , srecLink Recs.s2  -- closed 13/12..11/10
  , srecLink Recs.s3  -- closed 11/10..9/8
  , srecLink Recs.s4  -- closed 9/8..7/6
  , srecLink Recs.s5  -- closed 7/6..6/5
  , srecLink Recs.s6  -- closed 6/5..5/4
  , srecLink Recs.s7  -- closed 5/4..9/7
  , srecLink Recs.s8  -- closed 9/7..4/3
  , srecLink Recs.s9  -- closed 4/3..7/5
  , srecLink Recs.s10  -- closed 7/5..3/2
  , srecLink Recs.s11  -- closed 3/2..5/3
  , srecLink Recs.s12  -- closed 5/3..2
  ]

theorem ok4_3 : ChainOK (1, 1, true) ch4_3 = true := by decide
theorem end4_3 : finish (1, 1, true) ch4_3 = (2, 1, false) := by decide
theorem excluded_4_3 {q p : Int} (hlo : q < p) (hhi : p * 1 < 2 * q)
    (hlink : ∀ L ∈ ch4_3, L.covers q p → False) : False :=
  pair_excluded ok4_3 (by simpa using hlo) (by rw [end4_3]; simpa using hhi) hlink

/-- `(5,3)`: 6 links, `[4/3, 5/2)`. -/
def ch5_3 : List Link :=
  [srecLink Recs.s13  -- closed 4/3..7/5
  , srecLink Recs.s14  -- closed 7/5..3/2
  , srecLink Recs.s15  -- closed 3/2..8/5
  , srecLink Recs.s16  -- closed 8/5..5/3
  , srecLink Recs.s17  -- closed 5/3..2
  , srecLink Recs.s18  -- closed 2..5/2
  ]

theorem ok5_3 : ChainOK (4, 3, false) ch5_3 = true := by decide
theorem end5_3 : finish (4, 3, false) ch5_3 = (5, 2, false) := by decide
theorem excluded_5_3 {q p : Int} (hlo : 4 * q ≤ p * 3) (hhi : p * 2 < 5 * q)
    (hlink : ∀ L ∈ ch5_3, L.covers q p → False) : False :=
  pair_excluded ok5_3 (by simpa using hlo) (by rw [end5_3]; simpa using hhi) hlink

/-- `(5,4)`: 5 links, `(1, 5/3)`. -/
def ch5_4 : List Link :=
  [srecLink Recs.s121  -- open_ 1..11/10
  , srecLink Recs.s122  -- closed 11/10..8/7
  , srecLink Recs.s123  -- closed 8/7..6/5
  , srecLink Recs.s124  -- closed 6/5..4/3
  , srecLink Recs.s125  -- closed 4/3..5/3
  ]

theorem ok5_4 : ChainOK (1, 1, true) ch5_4 = true := by decide
theorem end5_4 : finish (1, 1, true) ch5_4 = (5, 3, false) := by decide
theorem excluded_5_4 {q p : Int} (hlo : q < p) (hhi : p * 3 < 5 * q)
    (hlink : ∀ L ∈ ch5_4, L.covers q p → False) : False :=
  pair_excluded ok5_4 (by simpa using hlo) (by rw [end5_4]; simpa using hhi) hlink

/-- `(6,3)`: 6 links, `[5/3, 3)`. -/
def ch6_3 : List Link :=
  [srecLink Recs.s19  -- closed 5/3..7/4
  , srecLink Recs.s20  -- closed 7/4..9/5
  , srecLink Recs.s21  -- closed 9/5..2
  , srecLink Recs.s22  -- closed 2..11/5
  , srecLink Recs.s23  -- closed 11/5..5/2
  , srecLink Recs.s24  -- closed 5/2..3
  ]

theorem ok6_3 : ChainOK (5, 3, false) ch6_3 = true := by decide
theorem end6_3 : finish (5, 3, false) ch6_3 = (3, 1, false) := by decide
theorem excluded_6_3 {q p : Int} (hlo : 5 * q ≤ p * 3) (hhi : p * 1 < 3 * q)
    (hlink : ∀ L ∈ ch6_3, L.covers q p → False) : False :=
  pair_excluded ok6_3 (by simpa using hlo) (by rw [end6_3]; simpa using hhi) hlink

/-- `(6,4)`: 14 links, `[5/4, 2)`. -/
def ch6_4 : List Link :=
  [srecLink Recs.s126  -- pt 5/4..5/4
  , recLink Recs.r0  -- open_ 5/4..4/3
  , srecLink Recs.s127  -- pt 4/3..4/3
  , recLink Recs.r1  -- open_ 4/3..19/14
  , srecLink Recs.s128  -- pt 19/14..19/14
  , srecLink Recs.s129  -- open_ 19/14..11/8
  , srecLink Recs.s130  -- pt 11/8..11/8
  , srecLink Recs.s131  -- open_ 11/8..3/2
  , srecLink Recs.s132  -- pt 3/2..3/2
  , srecLink Recs.s133  -- open_ 3/2..5/3
  , srecLink Recs.s134  -- pt 5/3..5/3
  , srecLink Recs.s135  -- open_ 5/3..9/5
  , srecLink Recs.s136  -- pt 9/5..9/5
  , srecLink Recs.s137  -- open_ 9/5..2
  ]

theorem ok6_4 : ChainOK (5, 4, false) ch6_4 = true := by decide
theorem end6_4 : finish (5, 4, false) ch6_4 = (2, 1, false) := by decide
theorem excluded_6_4 {q p : Int} (hlo : 5 * q ≤ p * 4) (hhi : p * 1 < 2 * q)
    (hlink : ∀ L ∈ ch6_4, L.covers q p → False) : False :=
  pair_excluded ok6_4 (by simpa using hlo) (by rw [end6_4]; simpa using hhi) hlink

/-- `(6,5)`: 3 links, `(1, 3/2)`. -/
def ch6_5 : List Link :=
  [recLink Recs.r748  -- open_ 1..9/8
  , recLink Recs.r749  -- closed 9/8..5/4
  , recLink Recs.r750  -- closed 5/4..3/2
  ]

theorem ok6_5 : ChainOK (1, 1, true) ch6_5 = true := by decide
theorem end6_5 : finish (1, 1, true) ch6_5 = (3, 2, false) := by decide
theorem excluded_6_5 {q p : Int} (hlo : q < p) (hhi : p * 2 < 3 * q)
    (hlink : ∀ L ∈ ch6_5, L.covers q p → False) : False :=
  pair_excluded ok6_5 (by simpa using hlo) (by rw [end6_5]; simpa using hhi) hlink

/-- `(7,3)`: 18 links, `[2, 7/2)`. -/
def ch7_3 : List Link :=
  [srecLink Recs.s25  -- pt 2..2
  , srecLink Recs.s26  -- open_ 2..17/8
  , srecLink Recs.s27  -- pt 17/8..17/8
  , srecLink Recs.s28  -- open_ 17/8..15/7
  , srecLink Recs.s29  -- pt 15/7..15/7
  , srecLink Recs.s30  -- open_ 15/7..11/5
  , srecLink Recs.s31  -- pt 11/5..11/5
  , srecLink Recs.s32  -- open_ 11/5..9/4
  , srecLink Recs.s33  -- pt 9/4..9/4
  , srecLink Recs.s34  -- open_ 9/4..7/3
  , srecLink Recs.s35  -- pt 7/3..7/3
  , srecLink Recs.s36  -- open_ 7/3..5/2
  , srecLink Recs.s37  -- pt 5/2..5/2
  , srecLink Recs.s38  -- open_ 5/2..8/3
  , srecLink Recs.s39  -- pt 8/3..8/3
  , srecLink Recs.s40  -- open_ 8/3..3
  , srecLink Recs.s41  -- pt 3..3
  , srecLink Recs.s42  -- open_ 3..7/2
  ]

theorem ok7_3 : ChainOK (2, 1, false) ch7_3 = true := by decide
theorem end7_3 : finish (2, 1, false) ch7_3 = (7, 2, false) := by decide
theorem excluded_7_3 {q p : Int} (hlo : 2 * q ≤ p * 1) (hhi : p * 2 < 7 * q)
    (hlink : ∀ L ∈ ch7_3, L.covers q p → False) : False :=
  pair_excluded ok7_3 (by simpa using hlo) (by rw [end7_3]; simpa using hhi) hlink

/-- `(7,4)`: 10 links, `[3/2, 7/3)`. -/
def ch7_4 : List Link :=
  [srecLink Recs.s138  -- pt 3/2..3/2
  , recLink Recs.r2  -- open_ 3/2..8/5
  , srecLink Recs.s139  -- pt 8/5..8/5
  , recLink Recs.r3  -- open_ 8/5..5/3
  , srecLink Recs.s140  -- pt 5/3..5/3
  , recLink Recs.r4  -- open_ 5/3..12/7
  , recLink Recs.r5  -- closed 12/7..7/4
  , recLink Recs.r6  -- closed 7/4..2
  , srecLink Recs.s141  -- pt 2..2
  , recLink Recs.r7  -- open_ 2..7/3
  ]

theorem ok7_4 : ChainOK (3, 2, false) ch7_4 = true := by decide
theorem end7_4 : finish (3, 2, false) ch7_4 = (7, 3, false) := by decide
theorem excluded_7_4 {q p : Int} (hlo : 3 * q ≤ p * 2) (hhi : p * 3 < 7 * q)
    (hlink : ∀ L ∈ ch7_4, L.covers q p → False) : False :=
  pair_excluded ok7_4 (by simpa using hlo) (by rw [end7_4]; simpa using hhi) hlink

/-- `(7,5)`: 5 links, `[6/5, 7/4)`. -/
def ch7_5 : List Link :=
  [recLink Recs.r751  -- closed 6/5..4/3
  , recLink Recs.r752  -- closed 4/3..7/5
  , recLink Recs.r753  -- closed 7/5..10/7
  , recLink Recs.r754  -- closed 10/7..3/2
  , recLink Recs.r755  -- closed 3/2..7/4
  ]

theorem ok7_5 : ChainOK (6, 5, false) ch7_5 = true := by decide
theorem end7_5 : finish (6, 5, false) ch7_5 = (7, 4, false) := by decide
theorem excluded_7_5 {q p : Int} (hlo : 6 * q ≤ p * 5) (hhi : p * 4 < 7 * q)
    (hlink : ∀ L ∈ ch7_5, L.covers q p → False) : False :=
  pair_excluded ok7_5 (by simpa using hlo) (by rw [end7_5]; simpa using hhi) hlink

/-- `(7,6)`: 2 links, `(1, 7/5)`. -/
def ch7_6 : List Link :=
  [recLink Recs.r876  -- open_ 1..5/4
  , recLink Recs.r877  -- closed 5/4..7/5
  ]

theorem ok7_6 : ChainOK (1, 1, true) ch7_6 = true := by decide
theorem end7_6 : finish (1, 1, true) ch7_6 = (7, 5, false) := by decide
theorem excluded_7_6 {q p : Int} (hlo : q < p) (hhi : p * 5 < 7 * q)
    (hlink : ∀ L ∈ ch7_6, L.covers q p → False) : False :=
  pair_excluded ok7_6 (by simpa using hlo) (by rw [end7_6]; simpa using hhi) hlink

/-- `(8,3)`: 18 links, `[7/3, 4)`. -/
def ch8_3 : List Link :=
  [srecLink Recs.s43  -- pt 7/3..7/3
  , recLink Recs.r975  -- open_ 7/3..12/5
  , srecLink Recs.s44  -- pt 12/5..12/5
  , srecLink Recs.s45  -- open_ 12/5..5/2
  , srecLink Recs.s46  -- pt 5/2..5/2
  , srecLink Recs.s47  -- open_ 5/2..13/5
  , srecLink Recs.s48  -- pt 13/5..13/5
  , srecLink Recs.s49  -- open_ 13/5..8/3
  , srecLink Recs.s50  -- pt 8/3..8/3
  , srecLink Recs.s51  -- open_ 8/3..11/4
  , srecLink Recs.s52  -- pt 11/4..11/4
  , srecLink Recs.s53  -- open_ 11/4..14/5
  , srecLink Recs.s54  -- pt 14/5..14/5
  , srecLink Recs.s55  -- open_ 14/5..3
  , srecLink Recs.s56  -- pt 3..3
  , srecLink Recs.s57  -- open_ 3..11/3
  , srecLink Recs.s58  -- pt 11/3..11/3
  , srecLink Recs.s59  -- open_ 11/3..4
  ]

theorem ok8_3 : ChainOK (7, 3, false) ch8_3 = true := by decide
theorem end8_3 : finish (7, 3, false) ch8_3 = (4, 1, false) := by decide
theorem excluded_8_3 {q p : Int} (hlo : 7 * q ≤ p * 3) (hhi : p * 1 < 4 * q)
    (hlink : ∀ L ∈ ch8_3, L.covers q p → False) : False :=
  pair_excluded ok8_3 (by simpa using hlo) (by rw [end8_3]; simpa using hhi) hlink

/-- `(8,4)`: 6 links, `[7/4, 8/3)`. -/
def ch8_4 : List Link :=
  [recLink Recs.r8  -- closed 7/4..11/6
  , recLink Recs.r9  -- closed 11/6..2
  , srecLink Recs.s142  -- pt 2..2
  , recLink Recs.r10  -- open_ 2..15/7
  , recLink Recs.r11  -- closed 15/7..5/2
  , recLink Recs.r12  -- closed 5/2..8/3
  ]

theorem ok8_4 : ChainOK (7, 4, false) ch8_4 = true := by decide
theorem end8_4 : finish (7, 4, false) ch8_4 = (8, 3, false) := by decide
theorem excluded_8_4 {q p : Int} (hlo : 7 * q ≤ p * 4) (hhi : p * 3 < 8 * q)
    (hlink : ∀ L ∈ ch8_4, L.covers q p → False) : False :=
  pair_excluded ok8_4 (by simpa using hlo) (by rw [end8_4]; simpa using hhi) hlink

/-- `(8,5)`: 5 links, `[7/5, 2)`. -/
def ch8_5 : List Link :=
  [recLink Recs.r756  -- closed 7/5..13/9
  , recLink Recs.r757  -- closed 13/9..3/2
  , recLink Recs.r758  -- closed 3/2..8/5
  , recLink Recs.r759  -- closed 8/5..5/3
  , recLink Recs.r760  -- closed 5/3..2
  ]

theorem ok8_5 : ChainOK (7, 5, false) ch8_5 = true := by decide
theorem end8_5 : finish (7, 5, false) ch8_5 = (2, 1, false) := by decide
theorem excluded_8_5 {q p : Int} (hlo : 7 * q ≤ p * 5) (hhi : p * 1 < 2 * q)
    (hlink : ∀ L ∈ ch8_5, L.covers q p → False) : False :=
  pair_excluded ok8_5 (by simpa using hlo) (by rw [end8_5]; simpa using hhi) hlink

/-- `(8,6)`: 4 links, `[7/6, 8/5)`. -/
def ch8_6 : List Link :=
  [recLink Recs.r878  -- closed 7/6..6/5
  , recLink Recs.r879  -- closed 6/5..5/4
  , recLink Recs.r880  -- closed 5/4..7/5
  , recLink Recs.r881  -- closed 7/5..8/5
  ]

theorem ok8_6 : ChainOK (7, 6, false) ch8_6 = true := by decide
theorem end8_6 : finish (7, 6, false) ch8_6 = (8, 5, false) := by decide
theorem excluded_8_6 {q p : Int} (hlo : 7 * q ≤ p * 6) (hhi : p * 5 < 8 * q)
    (hlink : ∀ L ∈ ch8_6, L.covers q p → False) : False :=
  pair_excluded ok8_6 (by simpa using hlo) (by rw [end8_6]; simpa using hhi) hlink

/-- `(8,7)`: 2 links, `(1, 4/3)`. -/
def ch8_7 : List Link :=
  [recLink Recs.r942  -- open_ 1..6/5
  , recLink Recs.r943  -- closed 6/5..4/3
  ]

theorem ok8_7 : ChainOK (1, 1, true) ch8_7 = true := by decide
theorem end8_7 : finish (1, 1, true) ch8_7 = (4, 3, false) := by decide
theorem excluded_8_7 {q p : Int} (hlo : q < p) (hhi : p * 3 < 4 * q)
    (hlink : ∀ L ∈ ch8_7, L.covers q p → False) : False :=
  pair_excluded ok8_7 (by simpa using hlo) (by rw [end8_7]; simpa using hhi) hlink

/-- `(9,3)`: 12 links, `[8/3, 9/2)`. -/
def ch9_3 : List Link :=
  [recLink Recs.r976  -- closed 8/3..11/4
  , recLink Recs.r977  -- closed 11/4..3
  , srecLink Recs.s60  -- pt 3..3
  , srecLink Recs.s61  -- open_ 3..13/4
  , srecLink Recs.s62  -- pt 13/4..13/4
  , srecLink Recs.s63  -- open_ 13/4..10/3
  , srecLink Recs.s64  -- pt 10/3..10/3
  , srecLink Recs.s65  -- open_ 10/3..7/2
  , srecLink Recs.s66  -- pt 7/2..7/2
  , srecLink Recs.s67  -- open_ 7/2..4
  , srecLink Recs.s68  -- pt 4..4
  , srecLink Recs.s69  -- open_ 4..9/2
  ]

theorem ok9_3 : ChainOK (8, 3, false) ch9_3 = true := by decide
theorem end9_3 : finish (8, 3, false) ch9_3 = (9, 2, false) := by decide
theorem excluded_9_3 {q p : Int} (hlo : 8 * q ≤ p * 3) (hhi : p * 2 < 9 * q)
    (hlink : ∀ L ∈ ch9_3, L.covers q p → False) : False :=
  pair_excluded ok9_3 (by simpa using hlo) (by rw [end9_3]; simpa using hhi) hlink

/-- `(9,4)`: 7 links, `[2, 3)`. -/
def ch9_4 : List Link :=
  [srecLink Recs.s143  -- pt 2..2
  , recLink Recs.r13  -- open_ 2..21/10
  , recLink Recs.r14  -- closed 21/10..13/6
  , recLink Recs.r15  -- closed 13/6..9/4
  , recLink Recs.r16  -- closed 9/4..7/3
  , recLink Recs.r17  -- closed 7/3..11/4
  , recLink Recs.r18  -- closed 11/4..3
  ]

theorem ok9_4 : ChainOK (2, 1, false) ch9_4 = true := by decide
theorem end9_4 : finish (2, 1, false) ch9_4 = (3, 1, false) := by decide
theorem excluded_9_4 {q p : Int} (hlo : 2 * q ≤ p * 1) (hhi : p * 1 < 3 * q)
    (hlink : ∀ L ∈ ch9_4, L.covers q p → False) : False :=
  pair_excluded ok9_4 (by simpa using hlo) (by rw [end9_4]; simpa using hhi) hlink

/-- `(9,5)`: 3 links, `[8/5, 9/4)`. -/
def ch9_5 : List Link :=
  [recLink Recs.r761  -- closed 8/5..5/3
  , recLink Recs.r762  -- closed 5/3..2
  , recLink Recs.r763  -- closed 2..9/4
  ]

theorem ok9_5 : ChainOK (8, 5, false) ch9_5 = true := by decide
theorem end9_5 : finish (8, 5, false) ch9_5 = (9, 4, false) := by decide
theorem excluded_9_5 {q p : Int} (hlo : 8 * q ≤ p * 5) (hhi : p * 4 < 9 * q)
    (hlink : ∀ L ∈ ch9_5, L.covers q p → False) : False :=
  pair_excluded ok9_5 (by simpa using hlo) (by rw [end9_5]; simpa using hhi) hlink

/-- `(9,6)`: 3 links, `[4/3, 9/5)`. -/
def ch9_6 : List Link :=
  [recLink Recs.r882  -- closed 4/3..7/5
  , recLink Recs.r883  -- closed 7/5..3/2
  , recLink Recs.r884  -- closed 3/2..9/5
  ]

theorem ok9_6 : ChainOK (4, 3, false) ch9_6 = true := by decide
theorem end9_6 : finish (4, 3, false) ch9_6 = (9, 5, false) := by decide
theorem excluded_9_6 {q p : Int} (hlo : 4 * q ≤ p * 3) (hhi : p * 5 < 9 * q)
    (hlink : ∀ L ∈ ch9_6, L.covers q p → False) : False :=
  pair_excluded ok9_6 (by simpa using hlo) (by rw [end9_6]; simpa using hhi) hlink

/-- `(9,7)`: 3 links, `[8/7, 3/2)`. -/
def ch9_7 : List Link :=
  [recLink Recs.r944  -- closed 8/7..4/3
  , recLink Recs.r945  -- closed 4/3..7/5
  , recLink Recs.r946  -- closed 7/5..3/2
  ]

theorem ok9_7 : ChainOK (8, 7, false) ch9_7 = true := by decide
theorem end9_7 : finish (8, 7, false) ch9_7 = (3, 2, false) := by decide
theorem excluded_9_7 {q p : Int} (hlo : 8 * q ≤ p * 7) (hhi : p * 2 < 3 * q)
    (hlink : ∀ L ∈ ch9_7, L.covers q p → False) : False :=
  pair_excluded ok9_7 (by simpa using hlo) (by rw [end9_7]; simpa using hhi) hlink

/-- `(9,8)`: 1 links, `(1, 9/7)`. -/
def ch9_8 : List Link :=
  [recLink Recs.r961  -- open_ 1..9/7
  ]

theorem ok9_8 : ChainOK (1, 1, true) ch9_8 = true := by decide
theorem end9_8 : finish (1, 1, true) ch9_8 = (9, 7, false) := by decide
theorem excluded_9_8 {q p : Int} (hlo : q < p) (hhi : p * 7 < 9 * q)
    (hlink : ∀ L ∈ ch9_8, L.covers q p → False) : False :=
  pair_excluded ok9_8 (by simpa using hlo) (by rw [end9_8]; simpa using hhi) hlink

/-- `(10,3)`: 18 links, `[3, 5)`. -/
def ch10_3 : List Link :=
  [srecLink Recs.s70  -- pt 3..3
  , recLink Recs.r978  -- open_ 3..13/4
  , srecLink Recs.s71  -- pt 13/4..13/4
  , recLink Recs.r979  -- open_ 13/4..23/7
  , srecLink Recs.s72  -- pt 23/7..23/7
  , recLink Recs.r980  -- open_ 23/7..33/10
  , srecLink Recs.s73  -- pt 33/10..33/10
  , srecLink Recs.s74  -- open_ 33/10..10/3
  , srecLink Recs.s75  -- pt 10/3..10/3
  , srecLink Recs.s76  -- open_ 10/3..7/2
  , srecLink Recs.s77  -- pt 7/2..7/2
  , srecLink Recs.s78  -- open_ 7/2..11/3
  , srecLink Recs.s79  -- pt 11/3..11/3
  , srecLink Recs.s80  -- open_ 11/3..4
  , srecLink Recs.s81  -- pt 4..4
  , srecLink Recs.s82  -- open_ 4..9/2
  , srecLink Recs.s83  -- pt 9/2..9/2
  , srecLink Recs.s84  -- open_ 9/2..5
  ]

theorem ok10_3 : ChainOK (3, 1, false) ch10_3 = true := by decide
theorem end10_3 : finish (3, 1, false) ch10_3 = (5, 1, false) := by decide
theorem excluded_10_3 {q p : Int} (hlo : 3 * q ≤ p * 1) (hhi : p * 1 < 5 * q)
    (hlink : ∀ L ∈ ch10_3, L.covers q p → False) : False :=
  pair_excluded ok10_3 (by simpa using hlo) (by rw [end10_3]; simpa using hhi) hlink

/-- `(10,4)`: 3 links, `[9/4, 10/3)`. -/
def ch10_4 : List Link :=
  [recLink Recs.r19  -- closed 9/4..5/2
  , recLink Recs.r20  -- closed 5/2..3
  , recLink Recs.r21  -- closed 3..10/3
  ]

theorem ok10_4 : ChainOK (9, 4, false) ch10_4 = true := by decide
theorem end10_4 : finish (9, 4, false) ch10_4 = (10, 3, false) := by decide
theorem excluded_10_4 {q p : Int} (hlo : 9 * q ≤ p * 4) (hhi : p * 3 < 10 * q)
    (hlink : ∀ L ∈ ch10_4, L.covers q p → False) : False :=
  pair_excluded ok10_4 (by simpa using hlo) (by rw [end10_4]; simpa using hhi) hlink

/-- `(10,5)`: 3 links, `[9/5, 5/2)`. -/
def ch10_5 : List Link :=
  [recLink Recs.r764  -- closed 9/5..2
  , recLink Recs.r765  -- closed 2..9/4
  , recLink Recs.r766  -- closed 9/4..5/2
  ]

theorem ok10_5 : ChainOK (9, 5, false) ch10_5 = true := by decide
theorem end10_5 : finish (9, 5, false) ch10_5 = (5, 2, false) := by decide
theorem excluded_10_5 {q p : Int} (hlo : 9 * q ≤ p * 5) (hhi : p * 2 < 5 * q)
    (hlink : ∀ L ∈ ch10_5, L.covers q p → False) : False :=
  pair_excluded ok10_5 (by simpa using hlo) (by rw [end10_5]; simpa using hhi) hlink

/-- `(10,6)`: 3 links, `[3/2, 2)`. -/
def ch10_6 : List Link :=
  [recLink Recs.r885  -- closed 3/2..7/4
  , recLink Recs.r886  -- closed 7/4..9/5
  , recLink Recs.r887  -- closed 9/5..2
  ]

theorem ok10_6 : ChainOK (3, 2, false) ch10_6 = true := by decide
theorem end10_6 : finish (3, 2, false) ch10_6 = (2, 1, false) := by decide
theorem excluded_10_6 {q p : Int} (hlo : 3 * q ≤ p * 2) (hhi : p * 1 < 2 * q)
    (hlink : ∀ L ∈ ch10_6, L.covers q p → False) : False :=
  pair_excluded ok10_6 (by simpa using hlo) (by rw [end10_6]; simpa using hhi) hlink

/-- `(10,7)`: 2 links, `[9/7, 5/3)`. -/
def ch10_7 : List Link :=
  [recLink Recs.r947  -- closed 9/7..3/2
  , recLink Recs.r948  -- closed 3/2..5/3
  ]

theorem ok10_7 : ChainOK (9, 7, false) ch10_7 = true := by decide
theorem end10_7 : finish (9, 7, false) ch10_7 = (5, 3, false) := by decide
theorem excluded_10_7 {q p : Int} (hlo : 9 * q ≤ p * 7) (hhi : p * 3 < 5 * q)
    (hlink : ∀ L ∈ ch10_7, L.covers q p → False) : False :=
  pair_excluded ok10_7 (by simpa using hlo) (by rw [end10_7]; simpa using hhi) hlink

/-- `(10,8)`: 3 links, `[9/8, 10/7)`. -/
def ch10_8 : List Link :=
  [recLink Recs.r962  -- closed 9/8..9/7
  , recLink Recs.r963  -- closed 9/7..7/5
  , recLink Recs.r964  -- closed 7/5..10/7
  ]

theorem ok10_8 : ChainOK (9, 8, false) ch10_8 = true := by decide
theorem end10_8 : finish (9, 8, false) ch10_8 = (10, 7, false) := by decide
theorem excluded_10_8 {q p : Int} (hlo : 9 * q ≤ p * 8) (hhi : p * 7 < 10 * q)
    (hlink : ∀ L ∈ ch10_8, L.covers q p → False) : False :=
  pair_excluded ok10_8 (by simpa using hlo) (by rw [end10_8]; simpa using hhi) hlink

/-- `(10,9)`: 1 links, `(1, 5/4)`. -/
def ch10_9 : List Link :=
  [recLink Recs.r974  -- open_ 1..5/4
  ]

theorem ok10_9 : ChainOK (1, 1, true) ch10_9 = true := by decide
theorem end10_9 : finish (1, 1, true) ch10_9 = (5, 4, false) := by decide
theorem excluded_10_9 {q p : Int} (hlo : q < p) (hhi : p * 4 < 5 * q)
    (hlink : ∀ L ∈ ch10_9, L.covers q p → False) : False :=
  pair_excluded ok10_9 (by simpa using hlo) (by rw [end10_9]; simpa using hhi) hlink

/-- `(11,3)`: 25 links, `[10/3, 11/2)`. -/
def ch11_3 : List Link :=
  [recLink Recs.r981  -- closed 10/3..7/2
  , srecLink Recs.s85  -- pt 7/2..7/2
  , recLink Recs.r982  -- open_ 7/2..11/3
  , srecLink Recs.s86  -- pt 11/3..11/3
  , recLink Recs.r983  -- open_ 11/3..15/4
  , srecLink Recs.s87  -- pt 15/4..15/4
  , recLink Recs.r984  -- open_ 15/4..19/5
  , srecLink Recs.s88  -- pt 19/5..19/5
  , recLink Recs.r985  -- open_ 19/5..23/6
  , recLink Recs.r986  -- closed 23/6..4
  , srecLink Recs.s98  -- pt 4..4
  , recLink Recs.r987  -- open_ 4..21/5
  , recLink Recs.r988  -- closed 21/5..17/4
  , srecLink Recs.s89  -- pt 17/4..17/4
  , recLink Recs.r989  -- open_ 17/4..13/3
  , srecLink Recs.s90  -- pt 13/3..13/3
  , recLink Recs.r990  -- open_ 13/3..22/5
  , srecLink Recs.s91  -- pt 22/5..22/5
  , recLink Recs.r991  -- open_ 22/5..31/7
  , srecLink Recs.s92  -- pt 31/7..31/7
  , srecLink Recs.s93  -- open_ 31/7..9/2
  , srecLink Recs.s94  -- pt 9/2..9/2
  , srecLink Recs.s95  -- open_ 9/2..5
  , srecLink Recs.s96  -- pt 5..5
  , srecLink Recs.s97  -- open_ 5..11/2
  ]

theorem ok11_3 : ChainOK (10, 3, false) ch11_3 = true := by decide
theorem end11_3 : finish (10, 3, false) ch11_3 = (11, 2, false) := by decide
theorem excluded_11_3 {q p : Int} (hlo : 10 * q ≤ p * 3) (hhi : p * 2 < 11 * q)
    (hlink : ∀ L ∈ ch11_3, L.covers q p → False) : False :=
  pair_excluded ok11_3 (by simpa using hlo) (by rw [end11_3]; simpa using hhi) hlink

/-- `(11,4)`: 3 links, `[5/2, 11/3)`. -/
def ch11_4 : List Link :=
  [recLink Recs.r22  -- closed 5/2..11/4
  , recLink Recs.r23  -- closed 11/4..3
  , recLink Recs.r24  -- closed 3..11/3
  ]

theorem ok11_4 : ChainOK (5, 2, false) ch11_4 = true := by decide
theorem end11_4 : finish (5, 2, false) ch11_4 = (11, 3, false) := by decide
theorem excluded_11_4 {q p : Int} (hlo : 5 * q ≤ p * 2) (hhi : p * 3 < 11 * q)
    (hlink : ∀ L ∈ ch11_4, L.covers q p → False) : False :=
  pair_excluded ok11_4 (by simpa using hlo) (by rw [end11_4]; simpa using hhi) hlink

/-- `(11,5)`: 3 links, `[2, 11/4)`. -/
def ch11_5 : List Link :=
  [recLink Recs.r767  -- closed 2..16/7
  , recLink Recs.r768  -- closed 16/7..7/3
  , recLink Recs.r769  -- closed 7/3..11/4
  ]

theorem ok11_5 : ChainOK (2, 1, false) ch11_5 = true := by decide
theorem end11_5 : finish (2, 1, false) ch11_5 = (11, 4, false) := by decide
theorem excluded_11_5 {q p : Int} (hlo : 2 * q ≤ p * 1) (hhi : p * 4 < 11 * q)
    (hlink : ∀ L ∈ ch11_5, L.covers q p → False) : False :=
  pair_excluded ok11_5 (by simpa using hlo) (by rw [end11_5]; simpa using hhi) hlink

/-- `(11,6)`: 4 links, `[5/3, 11/5)`. -/
def ch11_6 : List Link :=
  [recLink Recs.r888  -- closed 5/3..7/4
  , recLink Recs.r889  -- closed 7/4..11/6
  , recLink Recs.r890  -- closed 11/6..2
  , recLink Recs.r891  -- closed 2..11/5
  ]

theorem ok11_6 : ChainOK (5, 3, false) ch11_6 = true := by decide
theorem end11_6 : finish (5, 3, false) ch11_6 = (11, 5, false) := by decide
theorem excluded_11_6 {q p : Int} (hlo : 5 * q ≤ p * 3) (hhi : p * 5 < 11 * q)
    (hlink : ∀ L ∈ ch11_6, L.covers q p → False) : False :=
  pair_excluded ok11_6 (by simpa using hlo) (by rw [end11_6]; simpa using hhi) hlink

/-- `(11,7)`: 4 links, `[10/7, 11/6)`. -/
def ch11_7 : List Link :=
  [recLink Recs.r949  -- closed 10/7..11/7
  , recLink Recs.r950  -- closed 11/7..5/3
  , recLink Recs.r951  -- closed 5/3..9/5
  , recLink Recs.r952  -- closed 9/5..11/6
  ]

theorem ok11_7 : ChainOK (10, 7, false) ch11_7 = true := by decide
theorem end11_7 : finish (10, 7, false) ch11_7 = (11, 6, false) := by decide
theorem excluded_11_7 {q p : Int} (hlo : 10 * q ≤ p * 7) (hhi : p * 6 < 11 * q)
    (hlink : ∀ L ∈ ch11_7, L.covers q p → False) : False :=
  pair_excluded ok11_7 (by simpa using hlo) (by rw [end11_7]; simpa using hhi) hlink

/-- `(11,8)`: 2 links, `[5/4, 11/7)`. -/
def ch11_8 : List Link :=
  [recLink Recs.r965  -- closed 5/4..10/7
  , recLink Recs.r966  -- closed 10/7..11/7
  ]

theorem ok11_8 : ChainOK (5, 4, false) ch11_8 = true := by decide
theorem end11_8 : finish (5, 4, false) ch11_8 = (11, 7, false) := by decide
theorem excluded_11_8 {q p : Int} (hlo : 5 * q ≤ p * 4) (hhi : p * 7 < 11 * q)
    (hlink : ∀ L ∈ ch11_8, L.covers q p → False) : False :=
  pair_excluded ok11_8 (by simpa using hlo) (by rw [end11_8]; simpa using hhi) hlink

/-- `(12,3)`: 9 links, `[11/3, 6)`. -/
def ch12_3 : List Link :=
  [recLink Recs.r992  -- closed 11/3..4
  , srecLink Recs.s99  -- pt 4..4
  , recLink Recs.r993  -- open_ 4..13/3
  , recLink Recs.r994  -- closed 13/3..9/2
  , srecLink Recs.s100  -- pt 9/2..9/2
  , recLink Recs.r995  -- open_ 9/2..19/4
  , recLink Recs.r996  -- closed 19/4..5
  , srecLink Recs.s102  -- pt 5..5
  , srecLink Recs.s101  -- open_ 5..6
  ]

theorem ok12_3 : ChainOK (11, 3, false) ch12_3 = true := by decide
theorem end12_3 : finish (11, 3, false) ch12_3 = (6, 1, false) := by decide
theorem excluded_12_3 {q p : Int} (hlo : 11 * q ≤ p * 3) (hhi : p * 1 < 6 * q)
    (hlink : ∀ L ∈ ch12_3, L.covers q p → False) : False :=
  pair_excluded ok12_3 (by simpa using hlo) (by rw [end12_3]; simpa using hhi) hlink

/-- `(12,4)`: 3 links, `[11/4, 4)`. -/
def ch12_4 : List Link :=
  [recLink Recs.r25  -- closed 11/4..3
  , recLink Recs.r26  -- closed 3..19/5
  , recLink Recs.r27  -- closed 19/5..4
  ]

theorem ok12_4 : ChainOK (11, 4, false) ch12_4 = true := by decide
theorem end12_4 : finish (11, 4, false) ch12_4 = (4, 1, false) := by decide
theorem excluded_12_4 {q p : Int} (hlo : 11 * q ≤ p * 4) (hhi : p * 1 < 4 * q)
    (hlink : ∀ L ∈ ch12_4, L.covers q p → False) : False :=
  pair_excluded ok12_4 (by simpa using hlo) (by rw [end12_4]; simpa using hhi) hlink

/-- `(12,5)`: 2 links, `[11/5, 3)`. -/
def ch12_5 : List Link :=
  [recLink Recs.r770  -- closed 11/5..7/3
  , recLink Recs.r771  -- closed 7/3..3
  ]

theorem ok12_5 : ChainOK (11, 5, false) ch12_5 = true := by decide
theorem end12_5 : finish (11, 5, false) ch12_5 = (3, 1, false) := by decide
theorem excluded_12_5 {q p : Int} (hlo : 11 * q ≤ p * 5) (hhi : p * 1 < 3 * q)
    (hlink : ∀ L ∈ ch12_5, L.covers q p → False) : False :=
  pair_excluded ok12_5 (by simpa using hlo) (by rw [end12_5]; simpa using hhi) hlink

/-- `(12,6)`: 2 links, `[11/6, 12/5)`. -/
def ch12_6 : List Link :=
  [recLink Recs.r892  -- closed 11/6..2
  , recLink Recs.r893  -- closed 2..12/5
  ]

theorem ok12_6 : ChainOK (11, 6, false) ch12_6 = true := by decide
theorem end12_6 : finish (11, 6, false) ch12_6 = (12, 5, false) := by decide
theorem excluded_12_6 {q p : Int} (hlo : 11 * q ≤ p * 6) (hhi : p * 5 < 12 * q)
    (hlink : ∀ L ∈ ch12_6, L.covers q p → False) : False :=
  pair_excluded ok12_6 (by simpa using hlo) (by rw [end12_6]; simpa using hhi) hlink

/-- `(12,7)`: 2 links, `[11/7, 2)`. -/
def ch12_7 : List Link :=
  [recLink Recs.r953  -- closed 11/7..5/3
  , recLink Recs.r954  -- closed 5/3..2
  ]

theorem ok12_7 : ChainOK (11, 7, false) ch12_7 = true := by decide
theorem end12_7 : finish (11, 7, false) ch12_7 = (2, 1, false) := by decide
theorem excluded_12_7 {q p : Int} (hlo : 11 * q ≤ p * 7) (hhi : p * 1 < 2 * q)
    (hlink : ∀ L ∈ ch12_7, L.covers q p → False) : False :=
  pair_excluded ok12_7 (by simpa using hlo) (by rw [end12_7]; simpa using hhi) hlink

/-- `(12,8)`: 3 links, `[11/8, 12/7)`. -/
def ch12_8 : List Link :=
  [recLink Recs.r967  -- closed 11/8..3/2
  , recLink Recs.r968  -- closed 3/2..8/5
  , recLink Recs.r969  -- closed 8/5..12/7
  ]

theorem ok12_8 : ChainOK (11, 8, false) ch12_8 = true := by decide
theorem end12_8 : finish (11, 8, false) ch12_8 = (12, 7, false) := by decide
theorem excluded_12_8 {q p : Int} (hlo : 11 * q ≤ p * 8) (hhi : p * 7 < 12 * q)
    (hlink : ∀ L ∈ ch12_8, L.covers q p → False) : False :=
  pair_excluded ok12_8 (by simpa using hlo) (by rw [end12_8]; simpa using hhi) hlink

/-- `(13,3)`: 12 links, `[4, 13/2)`. -/
def ch13_3 : List Link :=
  [recLink Recs.r997  -- closed 4..17/4
  , recLink Recs.r998  -- closed 17/4..9/2
  , srecLink Recs.s103  -- pt 9/2..9/2
  , recLink Recs.r999  -- open_ 9/2..5
  , srecLink Recs.s104  -- pt 5..5
  , recLink Recs.r1000  -- open_ 5..16/3
  , srecLink Recs.s105  -- pt 16/3..16/3
  , recLink Recs.r1001  -- open_ 16/3..43/8
  , srecLink Recs.s106  -- pt 43/8..43/8
  , srecLink Recs.s107  -- open_ 43/8..6
  , srecLink Recs.s108  -- pt 6..6
  , srecLink Recs.s109  -- open_ 6..13/2
  ]

theorem ok13_3 : ChainOK (4, 1, false) ch13_3 = true := by decide
theorem end13_3 : finish (4, 1, false) ch13_3 = (13, 2, false) := by decide
theorem excluded_13_3 {q p : Int} (hlo : 4 * q ≤ p * 1) (hhi : p * 2 < 13 * q)
    (hlink : ∀ L ∈ ch13_3, L.covers q p → False) : False :=
  pair_excluded ok13_3 (by simpa using hlo) (by rw [end13_3]; simpa using hhi) hlink

/-- `(13,4)`: 4 links, `[3, 13/3)`. -/
def ch13_4 : List Link :=
  [recLink Recs.r28  -- closed 3..10/3
  , recLink Recs.r29  -- closed 10/3..7/2
  , recLink Recs.r30  -- closed 7/2..4
  , recLink Recs.r31  -- closed 4..13/3
  ]

theorem ok13_4 : ChainOK (3, 1, false) ch13_4 = true := by decide
theorem end13_4 : finish (3, 1, false) ch13_4 = (13, 3, false) := by decide
theorem excluded_13_4 {q p : Int} (hlo : 3 * q ≤ p * 1) (hhi : p * 3 < 13 * q)
    (hlink : ∀ L ∈ ch13_4, L.covers q p → False) : False :=
  pair_excluded ok13_4 (by simpa using hlo) (by rw [end13_4]; simpa using hhi) hlink

/-- `(13,5)`: 3 links, `[12/5, 13/4)`. -/
def ch13_5 : List Link :=
  [recLink Recs.r772  -- closed 12/5..5/2
  , recLink Recs.r773  -- closed 5/2..3
  , recLink Recs.r774  -- closed 3..13/4
  ]

theorem ok13_5 : ChainOK (12, 5, false) ch13_5 = true := by decide
theorem end13_5 : finish (12, 5, false) ch13_5 = (13, 4, false) := by decide
theorem excluded_13_5 {q p : Int} (hlo : 12 * q ≤ p * 5) (hhi : p * 4 < 13 * q)
    (hlink : ∀ L ∈ ch13_5, L.covers q p → False) : False :=
  pair_excluded ok13_5 (by simpa using hlo) (by rw [end13_5]; simpa using hhi) hlink

/-- `(13,6)`: 2 links, `[2, 13/5)`. -/
def ch13_6 : List Link :=
  [recLink Recs.r894  -- closed 2..5/2
  , recLink Recs.r895  -- closed 5/2..13/5
  ]

theorem ok13_6 : ChainOK (2, 1, false) ch13_6 = true := by decide
theorem end13_6 : finish (2, 1, false) ch13_6 = (13, 5, false) := by decide
theorem excluded_13_6 {q p : Int} (hlo : 2 * q ≤ p * 1) (hhi : p * 5 < 13 * q)
    (hlink : ∀ L ∈ ch13_6, L.covers q p → False) : False :=
  pair_excluded ok13_6 (by simpa using hlo) (by rw [end13_6]; simpa using hhi) hlink

/-- `(13,7)`: 2 links, `[12/7, 13/6)`. -/
def ch13_7 : List Link :=
  [recLink Recs.r955  -- closed 12/7..2
  , recLink Recs.r956  -- closed 2..13/6
  ]

theorem ok13_7 : ChainOK (12, 7, false) ch13_7 = true := by decide
theorem end13_7 : finish (12, 7, false) ch13_7 = (13, 6, false) := by decide
theorem excluded_13_7 {q p : Int} (hlo : 12 * q ≤ p * 7) (hhi : p * 6 < 13 * q)
    (hlink : ∀ L ∈ ch13_7, L.covers q p → False) : False :=
  pair_excluded ok13_7 (by simpa using hlo) (by rw [end13_7]; simpa using hhi) hlink

/-- `(14,3)`: 11 links, `[13/3, 7)`. -/
def ch14_3 : List Link :=
  [recLink Recs.r1002  -- closed 13/3..9/2
  , recLink Recs.r1003  -- closed 9/2..5
  , srecLink Recs.s110  -- pt 5..5
  , recLink Recs.r1004  -- open_ 5..11/2
  , srecLink Recs.s111  -- pt 11/2..11/2
  , recLink Recs.r1005  -- open_ 11/2..23/4
  , srecLink Recs.s112  -- pt 23/4..23/4
  , recLink Recs.r1006  -- open_ 23/4..6
  , srecLink Recs.s113  -- pt 6..6
  , recLink Recs.r1007  -- open_ 6..13/2
  , recLink Recs.r1008  -- closed 13/2..7
  ]

theorem ok14_3 : ChainOK (13, 3, false) ch14_3 = true := by decide
theorem end14_3 : finish (13, 3, false) ch14_3 = (7, 1, false) := by decide
theorem excluded_14_3 {q p : Int} (hlo : 13 * q ≤ p * 3) (hhi : p * 1 < 7 * q)
    (hlink : ∀ L ∈ ch14_3, L.covers q p → False) : False :=
  pair_excluded ok14_3 (by simpa using hlo) (by rw [end14_3]; simpa using hhi) hlink

/-- `(14,4)`: 3 links, `[13/4, 14/3)`. -/
def ch14_4 : List Link :=
  [recLink Recs.r32  -- closed 13/4..7/2
  , recLink Recs.r33  -- closed 7/2..4
  , recLink Recs.r34  -- closed 4..14/3
  ]

theorem ok14_4 : ChainOK (13, 4, false) ch14_4 = true := by decide
theorem end14_4 : finish (13, 4, false) ch14_4 = (14, 3, false) := by decide
theorem excluded_14_4 {q p : Int} (hlo : 13 * q ≤ p * 4) (hhi : p * 3 < 14 * q)
    (hlink : ∀ L ∈ ch14_4, L.covers q p → False) : False :=
  pair_excluded ok14_4 (by simpa using hlo) (by rw [end14_4]; simpa using hhi) hlink

/-- `(14,5)`: 2 links, `[13/5, 7/2)`. -/
def ch14_5 : List Link :=
  [recLink Recs.r775  -- closed 13/5..3
  , recLink Recs.r776  -- closed 3..7/2
  ]

theorem ok14_5 : ChainOK (13, 5, false) ch14_5 = true := by decide
theorem end14_5 : finish (13, 5, false) ch14_5 = (7, 2, false) := by decide
theorem excluded_14_5 {q p : Int} (hlo : 13 * q ≤ p * 5) (hhi : p * 2 < 7 * q)
    (hlink : ∀ L ∈ ch14_5, L.covers q p → False) : False :=
  pair_excluded ok14_5 (by simpa using hlo) (by rw [end14_5]; simpa using hhi) hlink

/-- `(14,6)`: 3 links, `[13/6, 14/5)`. -/
def ch14_6 : List Link :=
  [recLink Recs.r896  -- closed 13/6..12/5
  , recLink Recs.r897  -- closed 12/5..5/2
  , recLink Recs.r898  -- closed 5/2..14/5
  ]

theorem ok14_6 : ChainOK (13, 6, false) ch14_6 = true := by decide
theorem end14_6 : finish (13, 6, false) ch14_6 = (14, 5, false) := by decide
theorem excluded_14_6 {q p : Int} (hlo : 13 * q ≤ p * 6) (hhi : p * 5 < 14 * q)
    (hlink : ∀ L ∈ ch14_6, L.covers q p → False) : False :=
  pair_excluded ok14_6 (by simpa using hlo) (by rw [end14_6]; simpa using hhi) hlink

/-- `(14,7)`: 2 links, `[13/7, 7/3)`. -/
def ch14_7 : List Link :=
  [recLink Recs.r957  -- closed 13/7..2
  , recLink Recs.r958  -- closed 2..7/3
  ]

theorem ok14_7 : ChainOK (13, 7, false) ch14_7 = true := by decide
theorem end14_7 : finish (13, 7, false) ch14_7 = (7, 3, false) := by decide
theorem excluded_14_7 {q p : Int} (hlo : 13 * q ≤ p * 7) (hhi : p * 3 < 7 * q)
    (hlink : ∀ L ∈ ch14_7, L.covers q p → False) : False :=
  pair_excluded ok14_7 (by simpa using hlo) (by rw [end14_7]; simpa using hhi) hlink

/-- `(15,3)`: 9 links, `[14/3, 15/2)`. -/
def ch15_3 : List Link :=
  [recLink Recs.r1009  -- closed 14/3..5
  , srecLink Recs.s114  -- pt 5..5
  , recLink Recs.r1010  -- open_ 5..28/5
  , recLink Recs.r1011  -- closed 28/5..6
  , srecLink Recs.s115  -- pt 6..6
  , recLink Recs.r1012  -- open_ 6..13/2
  , recLink Recs.r1013  -- closed 13/2..7
  , srecLink Recs.s116  -- pt 7..7
  , recLink Recs.r1014  -- open_ 7..15/2
  ]

theorem ok15_3 : ChainOK (14, 3, false) ch15_3 = true := by decide
theorem end15_3 : finish (14, 3, false) ch15_3 = (15, 2, false) := by decide
theorem excluded_15_3 {q p : Int} (hlo : 14 * q ≤ p * 3) (hhi : p * 2 < 15 * q)
    (hlink : ∀ L ∈ ch15_3, L.covers q p → False) : False :=
  pair_excluded ok15_3 (by simpa using hlo) (by rw [end15_3]; simpa using hhi) hlink

/-- `(15,4)`: 3 links, `[7/2, 5)`. -/
def ch15_4 : List Link :=
  [recLink Recs.r35  -- closed 7/2..4
  , recLink Recs.r36  -- closed 4..13/3
  , recLink Recs.r37  -- closed 13/3..5
  ]

theorem ok15_4 : ChainOK (7, 2, false) ch15_4 = true := by decide
theorem end15_4 : finish (7, 2, false) ch15_4 = (5, 1, false) := by decide
theorem excluded_15_4 {q p : Int} (hlo : 7 * q ≤ p * 2) (hhi : p * 1 < 5 * q)
    (hlink : ∀ L ∈ ch15_4, L.covers q p → False) : False :=
  pair_excluded ok15_4 (by simpa using hlo) (by rw [end15_4]; simpa using hhi) hlink

/-- `(15,5)`: 2 links, `[14/5, 15/4)`. -/
def ch15_5 : List Link :=
  [recLink Recs.r777  -- closed 14/5..3
  , recLink Recs.r778  -- closed 3..15/4
  ]

theorem ok15_5 : ChainOK (14, 5, false) ch15_5 = true := by decide
theorem end15_5 : finish (14, 5, false) ch15_5 = (15, 4, false) := by decide
theorem excluded_15_5 {q p : Int} (hlo : 14 * q ≤ p * 5) (hhi : p * 4 < 15 * q)
    (hlink : ∀ L ∈ ch15_5, L.covers q p → False) : False :=
  pair_excluded ok15_5 (by simpa using hlo) (by rw [end15_5]; simpa using hhi) hlink

/-- `(15,6)`: 3 links, `[7/3, 3)`. -/
def ch15_6 : List Link :=
  [recLink Recs.r899  -- closed 7/3..5/2
  , recLink Recs.r900  -- closed 5/2..8/3
  , recLink Recs.r901  -- closed 8/3..3
  ]

theorem ok15_6 : ChainOK (7, 3, false) ch15_6 = true := by decide
theorem end15_6 : finish (7, 3, false) ch15_6 = (3, 1, false) := by decide
theorem excluded_15_6 {q p : Int} (hlo : 7 * q ≤ p * 3) (hhi : p * 1 < 3 * q)
    (hlink : ∀ L ∈ ch15_6, L.covers q p → False) : False :=
  pair_excluded ok15_6 (by simpa using hlo) (by rw [end15_6]; simpa using hhi) hlink

/-- `(15,7)`: 2 links, `[2, 5/2)`. -/
def ch15_7 : List Link :=
  [recLink Recs.r959  -- closed 2..15/7
  , recLink Recs.r960  -- closed 15/7..5/2
  ]

theorem ok15_7 : ChainOK (2, 1, false) ch15_7 = true := by decide
theorem end15_7 : finish (2, 1, false) ch15_7 = (5, 2, false) := by decide
theorem excluded_15_7 {q p : Int} (hlo : 2 * q ≤ p * 1) (hhi : p * 2 < 5 * q)
    (hlink : ∀ L ∈ ch15_7, L.covers q p → False) : False :=
  pair_excluded ok15_7 (by simpa using hlo) (by rw [end15_7]; simpa using hhi) hlink

/-- `(15,8)`: 2 links, `[7/4, 15/7)`. -/
def ch15_8 : List Link :=
  [recLink Recs.r970  -- closed 7/4..2
  , recLink Recs.r971  -- closed 2..15/7
  ]

theorem ok15_8 : ChainOK (7, 4, false) ch15_8 = true := by decide
theorem end15_8 : finish (7, 4, false) ch15_8 = (15, 7, false) := by decide
theorem excluded_15_8 {q p : Int} (hlo : 7 * q ≤ p * 4) (hhi : p * 7 < 15 * q)
    (hlink : ∀ L ∈ ch15_8, L.covers q p → False) : False :=
  pair_excluded ok15_8 (by simpa using hlo) (by rw [end15_8]; simpa using hhi) hlink

/-- `(16,3)`: 7 links, `[5, 8)`. -/
def ch16_3 : List Link :=
  [recLink Recs.r1015  -- closed 5..11/2
  , recLink Recs.r1016  -- closed 11/2..6
  , recLink Recs.r1017  -- closed 6..19/3
  , recLink Recs.r1018  -- closed 19/3..33/5
  , recLink Recs.r1019  -- closed 33/5..7
  , srecLink Recs.s117  -- pt 7..7
  , recLink Recs.r1020  -- open_ 7..8
  ]

theorem ok16_3 : ChainOK (5, 1, false) ch16_3 = true := by decide
theorem end16_3 : finish (5, 1, false) ch16_3 = (8, 1, false) := by decide
theorem excluded_16_3 {q p : Int} (hlo : 5 * q ≤ p * 1) (hhi : p * 1 < 8 * q)
    (hlink : ∀ L ∈ ch16_3, L.covers q p → False) : False :=
  pair_excluded ok16_3 (by simpa using hlo) (by rw [end16_3]; simpa using hhi) hlink

/-- `(16,4)`: 4 links, `[15/4, 16/3)`. -/
def ch16_4 : List Link :=
  [recLink Recs.r38  -- closed 15/4..4
  , recLink Recs.r39  -- closed 4..9/2
  , recLink Recs.r40  -- closed 9/2..5
  , recLink Recs.r41  -- closed 5..16/3
  ]

theorem ok16_4 : ChainOK (15, 4, false) ch16_4 = true := by decide
theorem end16_4 : finish (15, 4, false) ch16_4 = (16, 3, false) := by decide
theorem excluded_16_4 {q p : Int} (hlo : 15 * q ≤ p * 4) (hhi : p * 3 < 16 * q)
    (hlink : ∀ L ∈ ch16_4, L.covers q p → False) : False :=
  pair_excluded ok16_4 (by simpa using hlo) (by rw [end16_4]; simpa using hhi) hlink

/-- `(16,5)`: 1 links, `[3, 4)`. -/
def ch16_5 : List Link :=
  [recLink Recs.r779  -- closed 3..4
  ]

theorem ok16_5 : ChainOK (3, 1, false) ch16_5 = true := by decide
theorem end16_5 : finish (3, 1, false) ch16_5 = (4, 1, false) := by decide
theorem excluded_16_5 {q p : Int} (hlo : 3 * q ≤ p * 1) (hhi : p * 1 < 4 * q)
    (hlink : ∀ L ∈ ch16_5, L.covers q p → False) : False :=
  pair_excluded ok16_5 (by simpa using hlo) (by rw [end16_5]; simpa using hhi) hlink

/-- `(16,6)`: 3 links, `[5/2, 16/5)`. -/
def ch16_6 : List Link :=
  [recLink Recs.r902  -- closed 5/2..11/4
  , recLink Recs.r903  -- closed 11/4..3
  , recLink Recs.r904  -- closed 3..16/5
  ]

theorem ok16_6 : ChainOK (5, 2, false) ch16_6 = true := by decide
theorem end16_6 : finish (5, 2, false) ch16_6 = (16, 5, false) := by decide
theorem excluded_16_6 {q p : Int} (hlo : 5 * q ≤ p * 2) (hhi : p * 5 < 16 * q)
    (hlink : ∀ L ∈ ch16_6, L.covers q p → False) : False :=
  pair_excluded ok16_6 (by simpa using hlo) (by rw [end16_6]; simpa using hhi) hlink

/-- `(16,8)`: 2 links, `[15/8, 16/7)`. -/
def ch16_8 : List Link :=
  [recLink Recs.r972  -- closed 15/8..2
  , recLink Recs.r973  -- closed 2..16/7
  ]

theorem ok16_8 : ChainOK (15, 8, false) ch16_8 = true := by decide
theorem end16_8 : finish (15, 8, false) ch16_8 = (16, 7, false) := by decide
theorem excluded_16_8 {q p : Int} (hlo : 15 * q ≤ p * 8) (hhi : p * 7 < 16 * q)
    (hlink : ∀ L ∈ ch16_8, L.covers q p → False) : False :=
  pair_excluded ok16_8 (by simpa using hlo) (by rw [end16_8]; simpa using hhi) hlink

/-- `(17,3)`: 7 links, `[16/3, 17/2)`. -/
def ch17_3 : List Link :=
  [recLink Recs.r1021  -- closed 16/3..6
  , recLink Recs.r1022  -- closed 6..13/2
  , recLink Recs.r1023  -- closed 13/2..7
  , srecLink Recs.s118  -- pt 7..7
  , recLink Recs.r1024  -- open_ 7..23/3
  , recLink Recs.r1025  -- closed 23/3..8
  , recLink Recs.r1026  -- closed 8..17/2
  ]

theorem ok17_3 : ChainOK (16, 3, false) ch17_3 = true := by decide
theorem end17_3 : finish (16, 3, false) ch17_3 = (17, 2, false) := by decide
theorem excluded_17_3 {q p : Int} (hlo : 16 * q ≤ p * 3) (hhi : p * 2 < 17 * q)
    (hlink : ∀ L ∈ ch17_3, L.covers q p → False) : False :=
  pair_excluded ok17_3 (by simpa using hlo) (by rw [end17_3]; simpa using hhi) hlink

/-- `(17,4)`: 3 links, `[4, 17/3)`. -/
def ch17_4 : List Link :=
  [recLink Recs.r42  -- closed 4..9/2
  , recLink Recs.r43  -- closed 9/2..5
  , recLink Recs.r44  -- closed 5..17/3
  ]

theorem ok17_4 : ChainOK (4, 1, false) ch17_4 = true := by decide
theorem end17_4 : finish (4, 1, false) ch17_4 = (17, 3, false) := by decide
theorem excluded_17_4 {q p : Int} (hlo : 4 * q ≤ p * 1) (hhi : p * 3 < 17 * q)
    (hlink : ∀ L ∈ ch17_4, L.covers q p → False) : False :=
  pair_excluded ok17_4 (by simpa using hlo) (by rw [end17_4]; simpa using hhi) hlink

/-- `(17,5)`: 3 links, `[16/5, 17/4)`. -/
def ch17_5 : List Link :=
  [recLink Recs.r780  -- closed 16/5..11/3
  , recLink Recs.r781  -- closed 11/3..4
  , recLink Recs.r782  -- closed 4..17/4
  ]

theorem ok17_5 : ChainOK (16, 5, false) ch17_5 = true := by decide
theorem end17_5 : finish (16, 5, false) ch17_5 = (17, 4, false) := by decide
theorem excluded_17_5 {q p : Int} (hlo : 16 * q ≤ p * 5) (hhi : p * 4 < 17 * q)
    (hlink : ∀ L ∈ ch17_5, L.covers q p → False) : False :=
  pair_excluded ok17_5 (by simpa using hlo) (by rw [end17_5]; simpa using hhi) hlink

/-- `(17,6)`: 2 links, `[8/3, 17/5)`. -/
def ch17_6 : List Link :=
  [recLink Recs.r905  -- closed 8/3..3
  , recLink Recs.r906  -- closed 3..17/5
  ]

theorem ok17_6 : ChainOK (8, 3, false) ch17_6 = true := by decide
theorem end17_6 : finish (8, 3, false) ch17_6 = (17, 5, false) := by decide
theorem excluded_17_6 {q p : Int} (hlo : 8 * q ≤ p * 3) (hhi : p * 5 < 17 * q)
    (hlink : ∀ L ∈ ch17_6, L.covers q p → False) : False :=
  pair_excluded ok17_6 (by simpa using hlo) (by rw [end17_6]; simpa using hhi) hlink

/-- `(18,3)`: 7 links, `[17/3, 9)`. -/
def ch18_3 : List Link :=
  [recLink Recs.r1027  -- closed 17/3..6
  , recLink Recs.r1028  -- closed 6..13/2
  , recLink Recs.r1029  -- closed 13/2..7
  , recLink Recs.r1030  -- closed 7..15/2
  , recLink Recs.r1031  -- closed 15/2..8
  , srecLink Recs.s119  -- pt 8..8
  , recLink Recs.r1032  -- open_ 8..9
  ]

theorem ok18_3 : ChainOK (17, 3, false) ch18_3 = true := by decide
theorem end18_3 : finish (17, 3, false) ch18_3 = (9, 1, false) := by decide
theorem excluded_18_3 {q p : Int} (hlo : 17 * q ≤ p * 3) (hhi : p * 1 < 9 * q)
    (hlink : ∀ L ∈ ch18_3, L.covers q p → False) : False :=
  pair_excluded ok18_3 (by simpa using hlo) (by rw [end18_3]; simpa using hhi) hlink

/-- `(18,4)`: 3 links, `[17/4, 6)`. -/
def ch18_4 : List Link :=
  [recLink Recs.r45  -- closed 17/4..9/2
  , recLink Recs.r46  -- closed 9/2..5
  , recLink Recs.r47  -- closed 5..6
  ]

theorem ok18_4 : ChainOK (17, 4, false) ch18_4 = true := by decide
theorem end18_4 : finish (17, 4, false) ch18_4 = (6, 1, false) := by decide
theorem excluded_18_4 {q p : Int} (hlo : 17 * q ≤ p * 4) (hhi : p * 1 < 6 * q)
    (hlink : ∀ L ∈ ch18_4, L.covers q p → False) : False :=
  pair_excluded ok18_4 (by simpa using hlo) (by rw [end18_4]; simpa using hhi) hlink

/-- `(18,5)`: 2 links, `[17/5, 9/2)`. -/
def ch18_5 : List Link :=
  [recLink Recs.r783  -- closed 17/5..4
  , recLink Recs.r784  -- closed 4..9/2
  ]

theorem ok18_5 : ChainOK (17, 5, false) ch18_5 = true := by decide
theorem end18_5 : finish (17, 5, false) ch18_5 = (9, 2, false) := by decide
theorem excluded_18_5 {q p : Int} (hlo : 17 * q ≤ p * 5) (hhi : p * 2 < 9 * q)
    (hlink : ∀ L ∈ ch18_5, L.covers q p → False) : False :=
  pair_excluded ok18_5 (by simpa using hlo) (by rw [end18_5]; simpa using hhi) hlink

/-- `(18,6)`: 2 links, `[17/6, 18/5)`. -/
def ch18_6 : List Link :=
  [recLink Recs.r907  -- closed 17/6..3
  , recLink Recs.r908  -- closed 3..18/5
  ]

theorem ok18_6 : ChainOK (17, 6, false) ch18_6 = true := by decide
theorem end18_6 : finish (17, 6, false) ch18_6 = (18, 5, false) := by decide
theorem excluded_18_6 {q p : Int} (hlo : 17 * q ≤ p * 6) (hhi : p * 5 < 18 * q)
    (hlink : ∀ L ∈ ch18_6, L.covers q p → False) : False :=
  pair_excluded ok18_6 (by simpa using hlo) (by rw [end18_6]; simpa using hhi) hlink

/-- `(19,3)`: 7 links, `[6, 19/2)`. -/
def ch19_3 : List Link :=
  [recLink Recs.r1033  -- closed 6..19/3
  , recLink Recs.r1034  -- closed 19/3..7
  , recLink Recs.r1035  -- closed 7..31/4
  , recLink Recs.r1036  -- closed 31/4..8
  , srecLink Recs.s120  -- pt 8..8
  , recLink Recs.r1037  -- open_ 8..9
  , recLink Recs.r1038  -- closed 9..19/2
  ]

theorem ok19_3 : ChainOK (6, 1, false) ch19_3 = true := by decide
theorem end19_3 : finish (6, 1, false) ch19_3 = (19, 2, false) := by decide
theorem excluded_19_3 {q p : Int} (hlo : 6 * q ≤ p * 1) (hhi : p * 2 < 19 * q)
    (hlink : ∀ L ∈ ch19_3, L.covers q p → False) : False :=
  pair_excluded ok19_3 (by simpa using hlo) (by rw [end19_3]; simpa using hhi) hlink

/-- `(19,4)`: 4 links, `[9/2, 19/3)`. -/
def ch19_4 : List Link :=
  [recLink Recs.r48  -- closed 9/2..19/4
  , recLink Recs.r49  -- closed 19/4..5
  , recLink Recs.r50  -- closed 5..23/4
  , recLink Recs.r51  -- closed 23/4..19/3
  ]

theorem ok19_4 : ChainOK (9, 2, false) ch19_4 = true := by decide
theorem end19_4 : finish (9, 2, false) ch19_4 = (19, 3, false) := by decide
theorem excluded_19_4 {q p : Int} (hlo : 9 * q ≤ p * 2) (hhi : p * 3 < 19 * q)
    (hlink : ∀ L ∈ ch19_4, L.covers q p → False) : False :=
  pair_excluded ok19_4 (by simpa using hlo) (by rw [end19_4]; simpa using hhi) hlink

/-- `(19,5)`: 2 links, `[18/5, 19/4)`. -/
def ch19_5 : List Link :=
  [recLink Recs.r785  -- closed 18/5..4
  , recLink Recs.r786  -- closed 4..19/4
  ]

theorem ok19_5 : ChainOK (18, 5, false) ch19_5 = true := by decide
theorem end19_5 : finish (18, 5, false) ch19_5 = (19, 4, false) := by decide
theorem excluded_19_5 {q p : Int} (hlo : 18 * q ≤ p * 5) (hhi : p * 4 < 19 * q)
    (hlink : ∀ L ∈ ch19_5, L.covers q p → False) : False :=
  pair_excluded ok19_5 (by simpa using hlo) (by rw [end19_5]; simpa using hhi) hlink

/-- `(19,6)`: 3 links, `[3, 19/5)`. -/
def ch19_6 : List Link :=
  [recLink Recs.r909  -- closed 3..10/3
  , recLink Recs.r910  -- closed 10/3..15/4
  , recLink Recs.r911  -- closed 15/4..19/5
  ]

theorem ok19_6 : ChainOK (3, 1, false) ch19_6 = true := by decide
theorem end19_6 : finish (3, 1, false) ch19_6 = (19, 5, false) := by decide
theorem excluded_19_6 {q p : Int} (hlo : 3 * q ≤ p * 1) (hhi : p * 5 < 19 * q)
    (hlink : ∀ L ∈ ch19_6, L.covers q p → False) : False :=
  pair_excluded ok19_6 (by simpa using hlo) (by rw [end19_6]; simpa using hhi) hlink

/-- `(20,3)`: 6 links, `[19/3, 10)`. -/
def ch20_3 : List Link :=
  [recLink Recs.r1039  -- closed 19/3..7
  , recLink Recs.r1040  -- closed 7..8
  , recLink Recs.r1041  -- closed 8..17/2
  , recLink Recs.r1042  -- closed 17/2..9
  , recLink Recs.r1043  -- closed 9..19/2
  , recLink Recs.r1044  -- closed 19/2..10
  ]

theorem ok20_3 : ChainOK (19, 3, false) ch20_3 = true := by decide
theorem end20_3 : finish (19, 3, false) ch20_3 = (10, 1, false) := by decide
theorem excluded_20_3 {q p : Int} (hlo : 19 * q ≤ p * 3) (hhi : p * 1 < 10 * q)
    (hlink : ∀ L ∈ ch20_3, L.covers q p → False) : False :=
  pair_excluded ok20_3 (by simpa using hlo) (by rw [end20_3]; simpa using hhi) hlink

/-- `(20,4)`: 3 links, `[19/4, 20/3)`. -/
def ch20_4 : List Link :=
  [recLink Recs.r52  -- closed 19/4..5
  , recLink Recs.r53  -- closed 5..6
  , recLink Recs.r54  -- closed 6..20/3
  ]

theorem ok20_4 : ChainOK (19, 4, false) ch20_4 = true := by decide
theorem end20_4 : finish (19, 4, false) ch20_4 = (20, 3, false) := by decide
theorem excluded_20_4 {q p : Int} (hlo : 19 * q ≤ p * 4) (hhi : p * 3 < 20 * q)
    (hlink : ∀ L ∈ ch20_4, L.covers q p → False) : False :=
  pair_excluded ok20_4 (by simpa using hlo) (by rw [end20_4]; simpa using hhi) hlink

/-- `(20,5)`: 2 links, `[19/5, 5)`. -/
def ch20_5 : List Link :=
  [recLink Recs.r787  -- closed 19/5..4
  , recLink Recs.r788  -- closed 4..5
  ]

theorem ok20_5 : ChainOK (19, 5, false) ch20_5 = true := by decide
theorem end20_5 : finish (19, 5, false) ch20_5 = (5, 1, false) := by decide
theorem excluded_20_5 {q p : Int} (hlo : 19 * q ≤ p * 5) (hhi : p * 1 < 5 * q)
    (hlink : ∀ L ∈ ch20_5, L.covers q p → False) : False :=
  pair_excluded ok20_5 (by simpa using hlo) (by rw [end20_5]; simpa using hhi) hlink

/-- `(20,6)`: 2 links, `[19/6, 4)`. -/
def ch20_6 : List Link :=
  [recLink Recs.r912  -- closed 19/6..18/5
  , recLink Recs.r913  -- closed 18/5..4
  ]

theorem ok20_6 : ChainOK (19, 6, false) ch20_6 = true := by decide
theorem end20_6 : finish (19, 6, false) ch20_6 = (4, 1, false) := by decide
theorem excluded_20_6 {q p : Int} (hlo : 19 * q ≤ p * 6) (hhi : p * 1 < 4 * q)
    (hlink : ∀ L ∈ ch20_6, L.covers q p → False) : False :=
  pair_excluded ok20_6 (by simpa using hlo) (by rw [end20_6]; simpa using hhi) hlink

/-- `(21,3)`: 5 links, `[20/3, 21/2)`. -/
def ch21_3 : List Link :=
  [recLink Recs.r1045  -- closed 20/3..7
  , recLink Recs.r1046  -- closed 7..8
  , recLink Recs.r1047  -- closed 8..9
  , recLink Recs.r1048  -- closed 9..19/2
  , recLink Recs.r1049  -- closed 19/2..21/2
  ]

theorem ok21_3 : ChainOK (20, 3, false) ch21_3 = true := by decide
theorem end21_3 : finish (20, 3, false) ch21_3 = (21, 2, false) := by decide
theorem excluded_21_3 {q p : Int} (hlo : 20 * q ≤ p * 3) (hhi : p * 2 < 21 * q)
    (hlink : ∀ L ∈ ch21_3, L.covers q p → False) : False :=
  pair_excluded ok21_3 (by simpa using hlo) (by rw [end21_3]; simpa using hhi) hlink

/-- `(21,4)`: 2 links, `[5, 7)`. -/
def ch21_4 : List Link :=
  [recLink Recs.r55  -- closed 5..6
  , recLink Recs.r56  -- closed 6..7
  ]

theorem ok21_4 : ChainOK (5, 1, false) ch21_4 = true := by decide
theorem end21_4 : finish (5, 1, false) ch21_4 = (7, 1, false) := by decide
theorem excluded_21_4 {q p : Int} (hlo : 5 * q ≤ p * 1) (hhi : p * 1 < 7 * q)
    (hlink : ∀ L ∈ ch21_4, L.covers q p → False) : False :=
  pair_excluded ok21_4 (by simpa using hlo) (by rw [end21_4]; simpa using hhi) hlink

/-- `(21,5)`: 3 links, `[4, 21/4)`. -/
def ch21_5 : List Link :=
  [recLink Recs.r789  -- closed 4..13/3
  , recLink Recs.r790  -- closed 13/3..5
  , recLink Recs.r791  -- closed 5..21/4
  ]

theorem ok21_5 : ChainOK (4, 1, false) ch21_5 = true := by decide
theorem end21_5 : finish (4, 1, false) ch21_5 = (21, 4, false) := by decide
theorem excluded_21_5 {q p : Int} (hlo : 4 * q ≤ p * 1) (hhi : p * 4 < 21 * q)
    (hlink : ∀ L ∈ ch21_5, L.covers q p → False) : False :=
  pair_excluded ok21_5 (by simpa using hlo) (by rw [end21_5]; simpa using hhi) hlink

/-- `(21,6)`: 3 links, `[10/3, 21/5)`. -/
def ch21_6 : List Link :=
  [recLink Recs.r914  -- closed 10/3..19/5
  , recLink Recs.r915  -- closed 19/5..4
  , recLink Recs.r916  -- closed 4..21/5
  ]

theorem ok21_6 : ChainOK (10, 3, false) ch21_6 = true := by decide
theorem end21_6 : finish (10, 3, false) ch21_6 = (21, 5, false) := by decide
theorem excluded_21_6 {q p : Int} (hlo : 10 * q ≤ p * 3) (hhi : p * 5 < 21 * q)
    (hlink : ∀ L ∈ ch21_6, L.covers q p → False) : False :=
  pair_excluded ok21_6 (by simpa using hlo) (by rw [end21_6]; simpa using hhi) hlink

/-- `(22,3)`: 6 links, `[7, 11)`. -/
def ch22_3 : List Link :=
  [recLink Recs.r1050  -- closed 7..15/2
  , recLink Recs.r1051  -- closed 15/2..8
  , recLink Recs.r1052  -- closed 8..9
  , recLink Recs.r1053  -- closed 9..19/2
  , recLink Recs.r1054  -- closed 19/2..31/3
  , recLink Recs.r1055  -- closed 31/3..11
  ]

theorem ok22_3 : ChainOK (7, 1, false) ch22_3 = true := by decide
theorem end22_3 : finish (7, 1, false) ch22_3 = (11, 1, false) := by decide
theorem excluded_22_3 {q p : Int} (hlo : 7 * q ≤ p * 1) (hhi : p * 1 < 11 * q)
    (hlink : ∀ L ∈ ch22_3, L.covers q p → False) : False :=
  pair_excluded ok22_3 (by simpa using hlo) (by rw [end22_3]; simpa using hhi) hlink

/-- `(22,4)`: 5 links, `[21/4, 22/3)`. -/
def ch22_4 : List Link :=
  [recLink Recs.r57  -- closed 21/4..11/2
  , recLink Recs.r58  -- closed 11/2..23/4
  , recLink Recs.r59  -- closed 23/4..6
  , recLink Recs.r60  -- closed 6..29/4
  , recLink Recs.r61  -- closed 29/4..22/3
  ]

theorem ok22_4 : ChainOK (21, 4, false) ch22_4 = true := by decide
theorem end22_4 : finish (21, 4, false) ch22_4 = (22, 3, false) := by decide
theorem excluded_22_4 {q p : Int} (hlo : 21 * q ≤ p * 4) (hhi : p * 3 < 22 * q)
    (hlink : ∀ L ∈ ch22_4, L.covers q p → False) : False :=
  pair_excluded ok22_4 (by simpa using hlo) (by rw [end22_4]; simpa using hhi) hlink

/-- `(22,5)`: 3 links, `[21/5, 11/2)`. -/
def ch22_5 : List Link :=
  [recLink Recs.r792  -- closed 21/5..5
  , recLink Recs.r793  -- closed 5..16/3
  , recLink Recs.r794  -- closed 16/3..11/2
  ]

theorem ok22_5 : ChainOK (21, 5, false) ch22_5 = true := by decide
theorem end22_5 : finish (21, 5, false) ch22_5 = (11, 2, false) := by decide
theorem excluded_22_5 {q p : Int} (hlo : 21 * q ≤ p * 5) (hhi : p * 2 < 11 * q)
    (hlink : ∀ L ∈ ch22_5, L.covers q p → False) : False :=
  pair_excluded ok22_5 (by simpa using hlo) (by rw [end22_5]; simpa using hhi) hlink

/-- `(22,6)`: 2 links, `[7/2, 22/5)`. -/
def ch22_6 : List Link :=
  [recLink Recs.r917  -- closed 7/2..4
  , recLink Recs.r918  -- closed 4..22/5
  ]

theorem ok22_6 : ChainOK (7, 2, false) ch22_6 = true := by decide
theorem end22_6 : finish (7, 2, false) ch22_6 = (22, 5, false) := by decide
theorem excluded_22_6 {q p : Int} (hlo : 7 * q ≤ p * 2) (hhi : p * 5 < 22 * q)
    (hlink : ∀ L ∈ ch22_6, L.covers q p → False) : False :=
  pair_excluded ok22_6 (by simpa using hlo) (by rw [end22_6]; simpa using hhi) hlink

/-- `(23,3)`: 5 links, `[22/3, 23/2)`. -/
def ch23_3 : List Link :=
  [recLink Recs.r1056  -- closed 22/3..8
  , recLink Recs.r1057  -- closed 8..28/3
  , recLink Recs.r1058  -- closed 28/3..10
  , recLink Recs.r1059  -- closed 10..11
  , recLink Recs.r1060  -- closed 11..23/2
  ]

theorem ok23_3 : ChainOK (22, 3, false) ch23_3 = true := by decide
theorem end23_3 : finish (22, 3, false) ch23_3 = (23, 2, false) := by decide
theorem excluded_23_3 {q p : Int} (hlo : 22 * q ≤ p * 3) (hhi : p * 2 < 23 * q)
    (hlink : ∀ L ∈ ch23_3, L.covers q p → False) : False :=
  pair_excluded ok23_3 (by simpa using hlo) (by rw [end23_3]; simpa using hhi) hlink

/-- `(23,4)`: 3 links, `[11/2, 23/3)`. -/
def ch23_4 : List Link :=
  [recLink Recs.r62  -- closed 11/2..6
  , recLink Recs.r63  -- closed 6..7
  , recLink Recs.r64  -- closed 7..23/3
  ]

theorem ok23_4 : ChainOK (11, 2, false) ch23_4 = true := by decide
theorem end23_4 : finish (11, 2, false) ch23_4 = (23, 3, false) := by decide
theorem excluded_23_4 {q p : Int} (hlo : 11 * q ≤ p * 2) (hhi : p * 3 < 23 * q)
    (hlink : ∀ L ∈ ch23_4, L.covers q p → False) : False :=
  pair_excluded ok23_4 (by simpa using hlo) (by rw [end23_4]; simpa using hhi) hlink

/-- `(23,5)`: 3 links, `[22/5, 23/4)`. -/
def ch23_5 : List Link :=
  [recLink Recs.r795  -- closed 22/5..5
  , recLink Recs.r796  -- closed 5..16/3
  , recLink Recs.r797  -- closed 16/3..23/4
  ]

theorem ok23_5 : ChainOK (22, 5, false) ch23_5 = true := by decide
theorem end23_5 : finish (22, 5, false) ch23_5 = (23, 4, false) := by decide
theorem excluded_23_5 {q p : Int} (hlo : 22 * q ≤ p * 5) (hhi : p * 4 < 23 * q)
    (hlink : ∀ L ∈ ch23_5, L.covers q p → False) : False :=
  pair_excluded ok23_5 (by simpa using hlo) (by rw [end23_5]; simpa using hhi) hlink

/-- `(23,6)`: 2 links, `[11/3, 23/5)`. -/
def ch23_6 : List Link :=
  [recLink Recs.r919  -- closed 11/3..25/6
  , recLink Recs.r920  -- closed 25/6..23/5
  ]

theorem ok23_6 : ChainOK (11, 3, false) ch23_6 = true := by decide
theorem end23_6 : finish (11, 3, false) ch23_6 = (23, 5, false) := by decide
theorem excluded_23_6 {q p : Int} (hlo : 11 * q ≤ p * 3) (hhi : p * 5 < 23 * q)
    (hlink : ∀ L ∈ ch23_6, L.covers q p → False) : False :=
  pair_excluded ok23_6 (by simpa using hlo) (by rw [end23_6]; simpa using hhi) hlink

/-- `(24,3)`: 6 links, `[23/3, 12)`. -/
def ch24_3 : List Link :=
  [recLink Recs.r1061  -- closed 23/3..8
  , recLink Recs.r1062  -- closed 8..25/3
  , recLink Recs.r1063  -- closed 25/3..9
  , recLink Recs.r1064  -- closed 9..31/3
  , recLink Recs.r1065  -- closed 31/3..23/2
  , recLink Recs.r1066  -- closed 23/2..12
  ]

theorem ok24_3 : ChainOK (23, 3, false) ch24_3 = true := by decide
theorem end24_3 : finish (23, 3, false) ch24_3 = (12, 1, false) := by decide
theorem excluded_24_3 {q p : Int} (hlo : 23 * q ≤ p * 3) (hhi : p * 1 < 12 * q)
    (hlink : ∀ L ∈ ch24_3, L.covers q p → False) : False :=
  pair_excluded ok24_3 (by simpa using hlo) (by rw [end24_3]; simpa using hhi) hlink

/-- `(24,4)`: 3 links, `[23/4, 8)`. -/
def ch24_4 : List Link :=
  [recLink Recs.r65  -- closed 23/4..6
  , recLink Recs.r66  -- closed 6..22/3
  , recLink Recs.r67  -- closed 22/3..8
  ]

theorem ok24_4 : ChainOK (23, 4, false) ch24_4 = true := by decide
theorem end24_4 : finish (23, 4, false) ch24_4 = (8, 1, false) := by decide
theorem excluded_24_4 {q p : Int} (hlo : 23 * q ≤ p * 4) (hhi : p * 1 < 8 * q)
    (hlink : ∀ L ∈ ch24_4, L.covers q p → False) : False :=
  pair_excluded ok24_4 (by simpa using hlo) (by rw [end24_4]; simpa using hhi) hlink

/-- `(24,5)`: 3 links, `[23/5, 6)`. -/
def ch24_5 : List Link :=
  [recLink Recs.r798  -- closed 23/5..5
  , recLink Recs.r799  -- closed 5..16/3
  , recLink Recs.r800  -- closed 16/3..6
  ]

theorem ok24_5 : ChainOK (23, 5, false) ch24_5 = true := by decide
theorem end24_5 : finish (23, 5, false) ch24_5 = (6, 1, false) := by decide
theorem excluded_24_5 {q p : Int} (hlo : 23 * q ≤ p * 5) (hhi : p * 1 < 6 * q)
    (hlink : ∀ L ∈ ch24_5, L.covers q p → False) : False :=
  pair_excluded ok24_5 (by simpa using hlo) (by rw [end24_5]; simpa using hhi) hlink

/-- `(24,6)`: 2 links, `[23/6, 24/5)`. -/
def ch24_6 : List Link :=
  [recLink Recs.r921  -- closed 23/6..17/4
  , recLink Recs.r922  -- closed 17/4..24/5
  ]

theorem ok24_6 : ChainOK (23, 6, false) ch24_6 = true := by decide
theorem end24_6 : finish (23, 6, false) ch24_6 = (24, 5, false) := by decide
theorem excluded_24_6 {q p : Int} (hlo : 23 * q ≤ p * 6) (hhi : p * 5 < 24 * q)
    (hlink : ∀ L ∈ ch24_6, L.covers q p → False) : False :=
  pair_excluded ok24_6 (by simpa using hlo) (by rw [end24_6]; simpa using hhi) hlink

/-- `(25,3)`: 6 links, `[8, 25/2)`. -/
def ch25_3 : List Link :=
  [recLink Recs.r1067  -- closed 8..17/2
  , recLink Recs.r1068  -- closed 17/2..9
  , recLink Recs.r1069  -- closed 9..53/5
  , recLink Recs.r1070  -- closed 53/5..11
  , recLink Recs.r1071  -- closed 11..12
  , recLink Recs.r1072  -- closed 12..25/2
  ]

theorem ok25_3 : ChainOK (8, 1, false) ch25_3 = true := by decide
theorem end25_3 : finish (8, 1, false) ch25_3 = (25, 2, false) := by decide
theorem excluded_25_3 {q p : Int} (hlo : 8 * q ≤ p * 1) (hhi : p * 2 < 25 * q)
    (hlink : ∀ L ∈ ch25_3, L.covers q p → False) : False :=
  pair_excluded ok25_3 (by simpa using hlo) (by rw [end25_3]; simpa using hhi) hlink

/-- `(25,4)`: 3 links, `[6, 25/3)`. -/
def ch25_4 : List Link :=
  [recLink Recs.r68  -- closed 6..13/2
  , recLink Recs.r69  -- closed 13/2..8
  , recLink Recs.r70  -- closed 8..25/3
  ]

theorem ok25_4 : ChainOK (6, 1, false) ch25_4 = true := by decide
theorem end25_4 : finish (6, 1, false) ch25_4 = (25, 3, false) := by decide
theorem excluded_25_4 {q p : Int} (hlo : 6 * q ≤ p * 1) (hhi : p * 3 < 25 * q)
    (hlink : ∀ L ∈ ch25_4, L.covers q p → False) : False :=
  pair_excluded ok25_4 (by simpa using hlo) (by rw [end25_4]; simpa using hhi) hlink

/-- `(25,5)`: 3 links, `[24/5, 25/4)`. -/
def ch25_5 : List Link :=
  [recLink Recs.r801  -- closed 24/5..21/4
  , recLink Recs.r802  -- closed 21/4..6
  , recLink Recs.r803  -- closed 6..25/4
  ]

theorem ok25_5 : ChainOK (24, 5, false) ch25_5 = true := by decide
theorem end25_5 : finish (24, 5, false) ch25_5 = (25, 4, false) := by decide
theorem excluded_25_5 {q p : Int} (hlo : 24 * q ≤ p * 5) (hhi : p * 4 < 25 * q)
    (hlink : ∀ L ∈ ch25_5, L.covers q p → False) : False :=
  pair_excluded ok25_5 (by simpa using hlo) (by rw [end25_5]; simpa using hhi) hlink

/-- `(25,6)`: 2 links, `[4, 5)`. -/
def ch25_6 : List Link :=
  [recLink Recs.r923  -- closed 4..9/2
  , recLink Recs.r924  -- closed 9/2..5
  ]

theorem ok25_6 : ChainOK (4, 1, false) ch25_6 = true := by decide
theorem end25_6 : finish (4, 1, false) ch25_6 = (5, 1, false) := by decide
theorem excluded_25_6 {q p : Int} (hlo : 4 * q ≤ p * 1) (hhi : p * 1 < 5 * q)
    (hlink : ∀ L ∈ ch25_6, L.covers q p → False) : False :=
  pair_excluded ok25_6 (by simpa using hlo) (by rw [end25_6]; simpa using hhi) hlink

/-- `(26,3)`: 7 links, `[25/3, 13)`. -/
def ch26_3 : List Link :=
  [recLink Recs.r1073  -- closed 25/3..9
  , recLink Recs.r1074  -- closed 9..19/2
  , recLink Recs.r1075  -- closed 19/2..10
  , recLink Recs.r1076  -- closed 10..31/3
  , recLink Recs.r1077  -- closed 31/3..11
  , recLink Recs.r1078  -- closed 11..12
  , recLink Recs.r1079  -- closed 12..13
  ]

theorem ok26_3 : ChainOK (25, 3, false) ch26_3 = true := by decide
theorem end26_3 : finish (25, 3, false) ch26_3 = (13, 1, false) := by decide
theorem excluded_26_3 {q p : Int} (hlo : 25 * q ≤ p * 3) (hhi : p * 1 < 13 * q)
    (hlink : ∀ L ∈ ch26_3, L.covers q p → False) : False :=
  pair_excluded ok26_3 (by simpa using hlo) (by rw [end26_3]; simpa using hhi) hlink

/-- `(26,4)`: 4 links, `[25/4, 26/3)`. -/
def ch26_4 : List Link :=
  [recLink Recs.r71  -- closed 25/4..13/2
  , recLink Recs.r72  -- closed 13/2..27/4
  , recLink Recs.r73  -- closed 27/4..7
  , recLink Recs.r74  -- closed 7..26/3
  ]

theorem ok26_4 : ChainOK (25, 4, false) ch26_4 = true := by decide
theorem end26_4 : finish (25, 4, false) ch26_4 = (26, 3, false) := by decide
theorem excluded_26_4 {q p : Int} (hlo : 25 * q ≤ p * 4) (hhi : p * 3 < 26 * q)
    (hlink : ∀ L ∈ ch26_4, L.covers q p → False) : False :=
  pair_excluded ok26_4 (by simpa using hlo) (by rw [end26_4]; simpa using hhi) hlink

/-- `(26,5)`: 3 links, `[5, 13/2)`. -/
def ch26_5 : List Link :=
  [recLink Recs.r804  -- closed 5..17/3
  , recLink Recs.r805  -- closed 17/3..25/4
  , recLink Recs.r806  -- closed 25/4..13/2
  ]

theorem ok26_5 : ChainOK (5, 1, false) ch26_5 = true := by decide
theorem end26_5 : finish (5, 1, false) ch26_5 = (13, 2, false) := by decide
theorem excluded_26_5 {q p : Int} (hlo : 5 * q ≤ p * 1) (hhi : p * 2 < 13 * q)
    (hlink : ∀ L ∈ ch26_5, L.covers q p → False) : False :=
  pair_excluded ok26_5 (by simpa using hlo) (by rw [end26_5]; simpa using hhi) hlink

/-- `(26,6)`: 2 links, `[25/6, 26/5)`. -/
def ch26_6 : List Link :=
  [recLink Recs.r925  -- closed 25/6..5
  , recLink Recs.r926  -- closed 5..26/5
  ]

theorem ok26_6 : ChainOK (25, 6, false) ch26_6 = true := by decide
theorem end26_6 : finish (25, 6, false) ch26_6 = (26, 5, false) := by decide
theorem excluded_26_6 {q p : Int} (hlo : 25 * q ≤ p * 6) (hhi : p * 5 < 26 * q)
    (hlink : ∀ L ∈ ch26_6, L.covers q p → False) : False :=
  pair_excluded ok26_6 (by simpa using hlo) (by rw [end26_6]; simpa using hhi) hlink

/-- `(27,3)`: 7 links, `[26/3, 27/2)`. -/
def ch27_3 : List Link :=
  [recLink Recs.r1080  -- closed 26/3..19/2
  , recLink Recs.r1081  -- closed 19/2..10
  , recLink Recs.r1082  -- closed 10..31/3
  , recLink Recs.r1083  -- closed 31/3..11
  , recLink Recs.r1084  -- closed 11..12
  , recLink Recs.r1085  -- closed 12..13
  , recLink Recs.r1086  -- closed 13..27/2
  ]

theorem ok27_3 : ChainOK (26, 3, false) ch27_3 = true := by decide
theorem end27_3 : finish (26, 3, false) ch27_3 = (27, 2, false) := by decide
theorem excluded_27_3 {q p : Int} (hlo : 26 * q ≤ p * 3) (hhi : p * 2 < 27 * q)
    (hlink : ∀ L ∈ ch27_3, L.covers q p → False) : False :=
  pair_excluded ok27_3 (by simpa using hlo) (by rw [end27_3]; simpa using hhi) hlink

/-- `(27,4)`: 3 links, `[13/2, 9)`. -/
def ch27_4 : List Link :=
  [recLink Recs.r75  -- closed 13/2..7
  , recLink Recs.r76  -- closed 7..35/4
  , recLink Recs.r77  -- closed 35/4..9
  ]

theorem ok27_4 : ChainOK (13, 2, false) ch27_4 = true := by decide
theorem end27_4 : finish (13, 2, false) ch27_4 = (9, 1, false) := by decide
theorem excluded_27_4 {q p : Int} (hlo : 13 * q ≤ p * 2) (hhi : p * 1 < 9 * q)
    (hlink : ∀ L ∈ ch27_4, L.covers q p → False) : False :=
  pair_excluded ok27_4 (by simpa using hlo) (by rw [end27_4]; simpa using hhi) hlink

/-- `(27,5)`: 3 links, `[26/5, 27/4)`. -/
def ch27_5 : List Link :=
  [recLink Recs.r807  -- closed 26/5..6
  , recLink Recs.r808  -- closed 6..20/3
  , recLink Recs.r809  -- closed 20/3..27/4
  ]

theorem ok27_5 : ChainOK (26, 5, false) ch27_5 = true := by decide
theorem end27_5 : finish (26, 5, false) ch27_5 = (27, 4, false) := by decide
theorem excluded_27_5 {q p : Int} (hlo : 26 * q ≤ p * 5) (hhi : p * 4 < 27 * q)
    (hlink : ∀ L ∈ ch27_5, L.covers q p → False) : False :=
  pair_excluded ok27_5 (by simpa using hlo) (by rw [end27_5]; simpa using hhi) hlink

/-- `(27,6)`: 2 links, `[13/3, 27/5)`. -/
def ch27_6 : List Link :=
  [recLink Recs.r927  -- closed 13/3..5
  , recLink Recs.r928  -- closed 5..27/5
  ]

theorem ok27_6 : ChainOK (13, 3, false) ch27_6 = true := by decide
theorem end27_6 : finish (13, 3, false) ch27_6 = (27, 5, false) := by decide
theorem excluded_27_6 {q p : Int} (hlo : 13 * q ≤ p * 3) (hhi : p * 5 < 27 * q)
    (hlink : ∀ L ∈ ch27_6, L.covers q p → False) : False :=
  pair_excluded ok27_6 (by simpa using hlo) (by rw [end27_6]; simpa using hhi) hlink

/-- `(28,3)`: 5 links, `[9, 14)`. -/
def ch28_3 : List Link :=
  [recLink Recs.r1087  -- closed 9..10
  , recLink Recs.r1088  -- closed 10..32/3
  , recLink Recs.r1089  -- closed 32/3..34/3
  , recLink Recs.r1090  -- closed 34/3..25/2
  , recLink Recs.r1091  -- closed 25/2..14
  ]

theorem ok28_3 : ChainOK (9, 1, false) ch28_3 = true := by decide
theorem end28_3 : finish (9, 1, false) ch28_3 = (14, 1, false) := by decide
theorem excluded_28_3 {q p : Int} (hlo : 9 * q ≤ p * 1) (hhi : p * 1 < 14 * q)
    (hlink : ∀ L ∈ ch28_3, L.covers q p → False) : False :=
  pair_excluded ok28_3 (by simpa using hlo) (by rw [end28_3]; simpa using hhi) hlink

/-- `(28,4)`: 3 links, `[27/4, 28/3)`. -/
def ch28_4 : List Link :=
  [recLink Recs.r78  -- closed 27/4..29/4
  , recLink Recs.r79  -- closed 29/4..15/2
  , recLink Recs.r80  -- closed 15/2..28/3
  ]

theorem ok28_4 : ChainOK (27, 4, false) ch28_4 = true := by decide
theorem end28_4 : finish (27, 4, false) ch28_4 = (28, 3, false) := by decide
theorem excluded_28_4 {q p : Int} (hlo : 27 * q ≤ p * 4) (hhi : p * 3 < 28 * q)
    (hlink : ∀ L ∈ ch28_4, L.covers q p → False) : False :=
  pair_excluded ok28_4 (by simpa using hlo) (by rw [end28_4]; simpa using hhi) hlink

/-- `(28,5)`: 2 links, `[27/5, 7)`. -/
def ch28_5 : List Link :=
  [recLink Recs.r810  -- closed 27/5..19/3
  , recLink Recs.r811  -- closed 19/3..7
  ]

theorem ok28_5 : ChainOK (27, 5, false) ch28_5 = true := by decide
theorem end28_5 : finish (27, 5, false) ch28_5 = (7, 1, false) := by decide
theorem excluded_28_5 {q p : Int} (hlo : 27 * q ≤ p * 5) (hhi : p * 1 < 7 * q)
    (hlink : ∀ L ∈ ch28_5, L.covers q p → False) : False :=
  pair_excluded ok28_5 (by simpa using hlo) (by rw [end28_5]; simpa using hhi) hlink

/-- `(28,6)`: 3 links, `[9/2, 28/5)`. -/
def ch28_6 : List Link :=
  [recLink Recs.r929  -- closed 9/2..5
  , recLink Recs.r930  -- closed 5..11/2
  , recLink Recs.r931  -- closed 11/2..28/5
  ]

theorem ok28_6 : ChainOK (9, 2, false) ch28_6 = true := by decide
theorem end28_6 : finish (9, 2, false) ch28_6 = (28, 5, false) := by decide
theorem excluded_28_6 {q p : Int} (hlo : 9 * q ≤ p * 2) (hhi : p * 5 < 28 * q)
    (hlink : ∀ L ∈ ch28_6, L.covers q p → False) : False :=
  pair_excluded ok28_6 (by simpa using hlo) (by rw [end28_6]; simpa using hhi) hlink

/-- `(29,3)`: 5 links, `[28/3, 29/2)`. -/
def ch29_3 : List Link :=
  [recLink Recs.r1092  -- closed 28/3..31/3
  , recLink Recs.r1093  -- closed 31/3..45/4
  , recLink Recs.r1094  -- closed 45/4..25/2
  , recLink Recs.r1095  -- closed 25/2..14
  , recLink Recs.r1096  -- closed 14..29/2
  ]

theorem ok29_3 : ChainOK (28, 3, false) ch29_3 = true := by decide
theorem end29_3 : finish (28, 3, false) ch29_3 = (29, 2, false) := by decide
theorem excluded_29_3 {q p : Int} (hlo : 28 * q ≤ p * 3) (hhi : p * 2 < 29 * q)
    (hlink : ∀ L ∈ ch29_3, L.covers q p → False) : False :=
  pair_excluded ok29_3 (by simpa using hlo) (by rw [end29_3]; simpa using hhi) hlink

/-- `(29,4)`: 4 links, `[7, 29/3)`. -/
def ch29_4 : List Link :=
  [recLink Recs.r81  -- closed 7..15/2
  , recLink Recs.r82  -- closed 15/2..31/4
  , recLink Recs.r83  -- closed 31/4..8
  , recLink Recs.r84  -- closed 8..29/3
  ]

theorem ok29_4 : ChainOK (7, 1, false) ch29_4 = true := by decide
theorem end29_4 : finish (7, 1, false) ch29_4 = (29, 3, false) := by decide
theorem excluded_29_4 {q p : Int} (hlo : 7 * q ≤ p * 1) (hhi : p * 3 < 29 * q)
    (hlink : ∀ L ∈ ch29_4, L.covers q p → False) : False :=
  pair_excluded ok29_4 (by simpa using hlo) (by rw [end29_4]; simpa using hhi) hlink

/-- `(29,5)`: 3 links, `[28/5, 29/4)`. -/
def ch29_5 : List Link :=
  [recLink Recs.r812  -- closed 28/5..6
  , recLink Recs.r813  -- closed 6..7
  , recLink Recs.r814  -- closed 7..29/4
  ]

theorem ok29_5 : ChainOK (28, 5, false) ch29_5 = true := by decide
theorem end29_5 : finish (28, 5, false) ch29_5 = (29, 4, false) := by decide
theorem excluded_29_5 {q p : Int} (hlo : 28 * q ≤ p * 5) (hhi : p * 4 < 29 * q)
    (hlink : ∀ L ∈ ch29_5, L.covers q p → False) : False :=
  pair_excluded ok29_5 (by simpa using hlo) (by rw [end29_5]; simpa using hhi) hlink

/-- `(29,6)`: 2 links, `[14/3, 29/5)`. -/
def ch29_6 : List Link :=
  [recLink Recs.r932  -- closed 14/3..16/3
  , recLink Recs.r933  -- closed 16/3..29/5
  ]

theorem ok29_6 : ChainOK (14, 3, false) ch29_6 = true := by decide
theorem end29_6 : finish (14, 3, false) ch29_6 = (29, 5, false) := by decide
theorem excluded_29_6 {q p : Int} (hlo : 14 * q ≤ p * 3) (hhi : p * 5 < 29 * q)
    (hlink : ∀ L ∈ ch29_6, L.covers q p → False) : False :=
  pair_excluded ok29_6 (by simpa using hlo) (by rw [end29_6]; simpa using hhi) hlink

/-- `(30,3)`: 5 links, `[29/3, 15)`. -/
def ch30_3 : List Link :=
  [recLink Recs.r1097  -- closed 29/3..32/3
  , recLink Recs.r1098  -- closed 32/3..23/2
  , recLink Recs.r1099  -- closed 23/2..25/2
  , recLink Recs.r1100  -- closed 25/2..14
  , recLink Recs.r1101  -- closed 14..15
  ]

theorem ok30_3 : ChainOK (29, 3, false) ch30_3 = true := by decide
theorem end30_3 : finish (29, 3, false) ch30_3 = (15, 1, false) := by decide
theorem excluded_30_3 {q p : Int} (hlo : 29 * q ≤ p * 3) (hhi : p * 1 < 15 * q)
    (hlink : ∀ L ∈ ch30_3, L.covers q p → False) : False :=
  pair_excluded ok30_3 (by simpa using hlo) (by rw [end30_3]; simpa using hhi) hlink

/-- `(30,4)`: 3 links, `[29/4, 10)`. -/
def ch30_4 : List Link :=
  [recLink Recs.r85  -- closed 29/4..23/3
  , recLink Recs.r86  -- closed 23/3..8
  , recLink Recs.r87  -- closed 8..10
  ]

theorem ok30_4 : ChainOK (29, 4, false) ch30_4 = true := by decide
theorem end30_4 : finish (29, 4, false) ch30_4 = (10, 1, false) := by decide
theorem excluded_30_4 {q p : Int} (hlo : 29 * q ≤ p * 4) (hhi : p * 1 < 10 * q)
    (hlink : ∀ L ∈ ch30_4, L.covers q p → False) : False :=
  pair_excluded ok30_4 (by simpa using hlo) (by rw [end30_4]; simpa using hhi) hlink

/-- `(30,5)`: 3 links, `[29/5, 15/2)`. -/
def ch30_5 : List Link :=
  [recLink Recs.r815  -- closed 29/5..13/2
  , recLink Recs.r816  -- closed 13/2..22/3
  , recLink Recs.r817  -- closed 22/3..15/2
  ]

theorem ok30_5 : ChainOK (29, 5, false) ch30_5 = true := by decide
theorem end30_5 : finish (29, 5, false) ch30_5 = (15, 2, false) := by decide
theorem excluded_30_5 {q p : Int} (hlo : 29 * q ≤ p * 5) (hhi : p * 2 < 15 * q)
    (hlink : ∀ L ∈ ch30_5, L.covers q p → False) : False :=
  pair_excluded ok30_5 (by simpa using hlo) (by rw [end30_5]; simpa using hhi) hlink

/-- `(30,6)`: 2 links, `[29/6, 6)`. -/
def ch30_6 : List Link :=
  [recLink Recs.r934  -- closed 29/6..27/5
  , recLink Recs.r935  -- closed 27/5..6
  ]

theorem ok30_6 : ChainOK (29, 6, false) ch30_6 = true := by decide
theorem end30_6 : finish (29, 6, false) ch30_6 = (6, 1, false) := by decide
theorem excluded_30_6 {q p : Int} (hlo : 29 * q ≤ p * 6) (hhi : p * 1 < 6 * q)
    (hlink : ∀ L ∈ ch30_6, L.covers q p → False) : False :=
  pair_excluded ok30_6 (by simpa using hlo) (by rw [end30_6]; simpa using hhi) hlink

/-- `(31,3)`: 5 links, `[10, 31/2)`. -/
def ch31_3 : List Link :=
  [recLink Recs.r1102  -- closed 10..11
  , recLink Recs.r1103  -- closed 11..12
  , recLink Recs.r1104  -- closed 12..13
  , recLink Recs.r1105  -- closed 13..14
  , recLink Recs.r1106  -- closed 14..31/2
  ]

theorem ok31_3 : ChainOK (10, 1, false) ch31_3 = true := by decide
theorem end31_3 : finish (10, 1, false) ch31_3 = (31, 2, false) := by decide
theorem excluded_31_3 {q p : Int} (hlo : 10 * q ≤ p * 1) (hhi : p * 2 < 31 * q)
    (hlink : ∀ L ∈ ch31_3, L.covers q p → False) : False :=
  pair_excluded ok31_3 (by simpa using hlo) (by rw [end31_3]; simpa using hhi) hlink

/-- `(31,4)`: 3 links, `[15/2, 31/3)`. -/
def ch31_4 : List Link :=
  [recLink Recs.r88  -- closed 15/2..8
  , recLink Recs.r89  -- closed 8..41/4
  , recLink Recs.r90  -- closed 41/4..31/3
  ]

theorem ok31_4 : ChainOK (15, 2, false) ch31_4 = true := by decide
theorem end31_4 : finish (15, 2, false) ch31_4 = (31, 3, false) := by decide
theorem excluded_31_4 {q p : Int} (hlo : 15 * q ≤ p * 2) (hhi : p * 3 < 31 * q)
    (hlink : ∀ L ∈ ch31_4, L.covers q p → False) : False :=
  pair_excluded ok31_4 (by simpa using hlo) (by rw [end31_4]; simpa using hhi) hlink

/-- `(31,5)`: 2 links, `[6, 31/4)`. -/
def ch31_5 : List Link :=
  [recLink Recs.r818  -- closed 6..7
  , recLink Recs.r819  -- closed 7..31/4
  ]

theorem ok31_5 : ChainOK (6, 1, false) ch31_5 = true := by decide
theorem end31_5 : finish (6, 1, false) ch31_5 = (31, 4, false) := by decide
theorem excluded_31_5 {q p : Int} (hlo : 6 * q ≤ p * 1) (hhi : p * 4 < 31 * q)
    (hlink : ∀ L ∈ ch31_5, L.covers q p → False) : False :=
  pair_excluded ok31_5 (by simpa using hlo) (by rw [end31_5]; simpa using hhi) hlink

/-- `(31,6)`: 2 links, `[5, 31/5)`. -/
def ch31_6 : List Link :=
  [recLink Recs.r936  -- closed 5..17/3
  , recLink Recs.r937  -- closed 17/3..31/5
  ]

theorem ok31_6 : ChainOK (5, 1, false) ch31_6 = true := by decide
theorem end31_6 : finish (5, 1, false) ch31_6 = (31, 5, false) := by decide
theorem excluded_31_6 {q p : Int} (hlo : 5 * q ≤ p * 1) (hhi : p * 5 < 31 * q)
    (hlink : ∀ L ∈ ch31_6, L.covers q p → False) : False :=
  pair_excluded ok31_6 (by simpa using hlo) (by rw [end31_6]; simpa using hhi) hlink

/-- `(32,3)`: 4 links, `[31/3, 16)`. -/
def ch32_3 : List Link :=
  [recLink Recs.r1107  -- closed 31/3..23/2
  , recLink Recs.r1108  -- closed 23/2..25/2
  , recLink Recs.r1109  -- closed 25/2..14
  , recLink Recs.r1110  -- closed 14..16
  ]

theorem ok32_3 : ChainOK (31, 3, false) ch32_3 = true := by decide
theorem end32_3 : finish (31, 3, false) ch32_3 = (16, 1, false) := by decide
theorem excluded_32_3 {q p : Int} (hlo : 31 * q ≤ p * 3) (hhi : p * 1 < 16 * q)
    (hlink : ∀ L ∈ ch32_3, L.covers q p → False) : False :=
  pair_excluded ok32_3 (by simpa using hlo) (by rw [end32_3]; simpa using hhi) hlink

/-- `(32,4)`: 4 links, `[31/4, 32/3)`. -/
def ch32_4 : List Link :=
  [recLink Recs.r91  -- closed 31/4..25/3
  , recLink Recs.r92  -- closed 25/3..43/5
  , recLink Recs.r93  -- closed 43/5..9
  , recLink Recs.r94  -- closed 9..32/3
  ]

theorem ok32_4 : ChainOK (31, 4, false) ch32_4 = true := by decide
theorem end32_4 : finish (31, 4, false) ch32_4 = (32, 3, false) := by decide
theorem excluded_32_4 {q p : Int} (hlo : 31 * q ≤ p * 4) (hhi : p * 3 < 32 * q)
    (hlink : ∀ L ∈ ch32_4, L.covers q p → False) : False :=
  pair_excluded ok32_4 (by simpa using hlo) (by rw [end32_4]; simpa using hhi) hlink

/-- `(32,5)`: 2 links, `[31/5, 8)`. -/
def ch32_5 : List Link :=
  [recLink Recs.r820  -- closed 31/5..22/3
  , recLink Recs.r821  -- closed 22/3..8
  ]

theorem ok32_5 : ChainOK (31, 5, false) ch32_5 = true := by decide
theorem end32_5 : finish (31, 5, false) ch32_5 = (8, 1, false) := by decide
theorem excluded_32_5 {q p : Int} (hlo : 31 * q ≤ p * 5) (hhi : p * 1 < 8 * q)
    (hlink : ∀ L ∈ ch32_5, L.covers q p → False) : False :=
  pair_excluded ok32_5 (by simpa using hlo) (by rw [end32_5]; simpa using hhi) hlink

/-- `(32,6)`: 2 links, `[31/6, 32/5)`. -/
def ch32_6 : List Link :=
  [recLink Recs.r938  -- closed 31/6..6
  , recLink Recs.r939  -- closed 6..32/5
  ]

theorem ok32_6 : ChainOK (31, 6, false) ch32_6 = true := by decide
theorem end32_6 : finish (31, 6, false) ch32_6 = (32, 5, false) := by decide
theorem excluded_32_6 {q p : Int} (hlo : 31 * q ≤ p * 6) (hhi : p * 5 < 32 * q)
    (hlink : ∀ L ∈ ch32_6, L.covers q p → False) : False :=
  pair_excluded ok32_6 (by simpa using hlo) (by rw [end32_6]; simpa using hhi) hlink

/-- `(33,3)`: 5 links, `[32/3, 33/2)`. -/
def ch33_3 : List Link :=
  [recLink Recs.r1111  -- closed 32/3..12
  , recLink Recs.r1112  -- closed 12..13
  , recLink Recs.r1113  -- closed 13..14
  , recLink Recs.r1114  -- closed 14..16
  , recLink Recs.r1115  -- closed 16..33/2
  ]

theorem ok33_3 : ChainOK (32, 3, false) ch33_3 = true := by decide
theorem end33_3 : finish (32, 3, false) ch33_3 = (33, 2, false) := by decide
theorem excluded_33_3 {q p : Int} (hlo : 32 * q ≤ p * 3) (hhi : p * 2 < 33 * q)
    (hlink : ∀ L ∈ ch33_3, L.covers q p → False) : False :=
  pair_excluded ok33_3 (by simpa using hlo) (by rw [end33_3]; simpa using hhi) hlink

/-- `(33,4)`: 3 links, `[8, 11)`. -/
def ch33_4 : List Link :=
  [recLink Recs.r95  -- closed 8..17/2
  , recLink Recs.r96  -- closed 17/2..9
  , recLink Recs.r97  -- closed 9..11
  ]

theorem ok33_4 : ChainOK (8, 1, false) ch33_4 = true := by decide
theorem end33_4 : finish (8, 1, false) ch33_4 = (11, 1, false) := by decide
theorem excluded_33_4 {q p : Int} (hlo : 8 * q ≤ p * 1) (hhi : p * 1 < 11 * q)
    (hlink : ∀ L ∈ ch33_4, L.covers q p → False) : False :=
  pair_excluded ok33_4 (by simpa using hlo) (by rw [end33_4]; simpa using hhi) hlink

/-- `(33,5)`: 2 links, `[32/5, 33/4)`. -/
def ch33_5 : List Link :=
  [recLink Recs.r822  -- closed 32/5..15/2
  , recLink Recs.r823  -- closed 15/2..33/4
  ]

theorem ok33_5 : ChainOK (32, 5, false) ch33_5 = true := by decide
theorem end33_5 : finish (32, 5, false) ch33_5 = (33, 4, false) := by decide
theorem excluded_33_5 {q p : Int} (hlo : 32 * q ≤ p * 5) (hhi : p * 4 < 33 * q)
    (hlink : ∀ L ∈ ch33_5, L.covers q p → False) : False :=
  pair_excluded ok33_5 (by simpa using hlo) (by rw [end33_5]; simpa using hhi) hlink

/-- `(34,3)`: 5 links, `[11, 17)`. -/
def ch34_3 : List Link :=
  [recLink Recs.r1116  -- closed 11..12
  , recLink Recs.r1117  -- closed 12..13
  , recLink Recs.r1118  -- closed 13..14
  , recLink Recs.r1119  -- closed 14..46/3
  , recLink Recs.r1120  -- closed 46/3..17
  ]

theorem ok34_3 : ChainOK (11, 1, false) ch34_3 = true := by decide
theorem end34_3 : finish (11, 1, false) ch34_3 = (17, 1, false) := by decide
theorem excluded_34_3 {q p : Int} (hlo : 11 * q ≤ p * 1) (hhi : p * 1 < 17 * q)
    (hlink : ∀ L ∈ ch34_3, L.covers q p → False) : False :=
  pair_excluded ok34_3 (by simpa using hlo) (by rw [end34_3]; simpa using hhi) hlink

/-- `(34,4)`: 3 links, `[33/4, 34/3)`. -/
def ch34_4 : List Link :=
  [recLink Recs.r98  -- closed 33/4..35/4
  , recLink Recs.r99  -- closed 35/4..9
  , recLink Recs.r100  -- closed 9..34/3
  ]

theorem ok34_4 : ChainOK (33, 4, false) ch34_4 = true := by decide
theorem end34_4 : finish (33, 4, false) ch34_4 = (34, 3, false) := by decide
theorem excluded_34_4 {q p : Int} (hlo : 33 * q ≤ p * 4) (hhi : p * 3 < 34 * q)
    (hlink : ∀ L ∈ ch34_4, L.covers q p → False) : False :=
  pair_excluded ok34_4 (by simpa using hlo) (by rw [end34_4]; simpa using hhi) hlink

/-- `(34,5)`: 3 links, `[33/5, 17/2)`. -/
def ch34_5 : List Link :=
  [recLink Recs.r824  -- closed 33/5..7
  , recLink Recs.r825  -- closed 7..8
  , recLink Recs.r826  -- closed 8..17/2
  ]

theorem ok34_5 : ChainOK (33, 5, false) ch34_5 = true := by decide
theorem end34_5 : finish (33, 5, false) ch34_5 = (17, 2, false) := by decide
theorem excluded_34_5 {q p : Int} (hlo : 33 * q ≤ p * 5) (hhi : p * 2 < 17 * q)
    (hlink : ∀ L ∈ ch34_5, L.covers q p → False) : False :=
  pair_excluded ok34_5 (by simpa using hlo) (by rw [end34_5]; simpa using hhi) hlink

/-- `(34,6)`: 2 links, `[11/2, 34/5)`. -/
def ch34_6 : List Link :=
  [recLink Recs.r940  -- closed 11/2..32/5
  , recLink Recs.r941  -- closed 32/5..34/5
  ]

theorem ok34_6 : ChainOK (11, 2, false) ch34_6 = true := by decide
theorem end34_6 : finish (11, 2, false) ch34_6 = (34, 5, false) := by decide
theorem excluded_34_6 {q p : Int} (hlo : 11 * q ≤ p * 2) (hhi : p * 5 < 34 * q)
    (hlink : ∀ L ∈ ch34_6, L.covers q p → False) : False :=
  pair_excluded ok34_6 (by simpa using hlo) (by rw [end34_6]; simpa using hhi) hlink

/-- `(35,3)`: 5 links, `[34/3, 35/2)`. -/
def ch35_3 : List Link :=
  [recLink Recs.r1121  -- closed 34/3..51/4
  , recLink Recs.r1122  -- closed 51/4..41/3
  , recLink Recs.r1123  -- closed 41/3..15
  , recLink Recs.r1124  -- closed 15..17
  , recLink Recs.r1125  -- closed 17..35/2
  ]

theorem ok35_3 : ChainOK (34, 3, false) ch35_3 = true := by decide
theorem end35_3 : finish (34, 3, false) ch35_3 = (35, 2, false) := by decide
theorem excluded_35_3 {q p : Int} (hlo : 34 * q ≤ p * 3) (hhi : p * 2 < 35 * q)
    (hlink : ∀ L ∈ ch35_3, L.covers q p → False) : False :=
  pair_excluded ok35_3 (by simpa using hlo) (by rw [end35_3]; simpa using hhi) hlink

/-- `(35,4)`: 5 links, `[17/2, 35/3)`. -/
def ch35_4 : List Link :=
  [recLink Recs.r101  -- closed 17/2..9
  , recLink Recs.r102  -- closed 9..19/2
  , recLink Recs.r103  -- closed 19/2..39/4
  , recLink Recs.r104  -- closed 39/4..10
  , recLink Recs.r105  -- closed 10..35/3
  ]

theorem ok35_4 : ChainOK (17, 2, false) ch35_4 = true := by decide
theorem end35_4 : finish (17, 2, false) ch35_4 = (35, 3, false) := by decide
theorem excluded_35_4 {q p : Int} (hlo : 17 * q ≤ p * 2) (hhi : p * 3 < 35 * q)
    (hlink : ∀ L ∈ ch35_4, L.covers q p → False) : False :=
  pair_excluded ok35_4 (by simpa using hlo) (by rw [end35_4]; simpa using hhi) hlink

/-- `(35,5)`: 3 links, `[34/5, 35/4)`. -/
def ch35_5 : List Link :=
  [recLink Recs.r827  -- closed 34/5..38/5
  , recLink Recs.r828  -- closed 38/5..8
  , recLink Recs.r829  -- closed 8..35/4
  ]

theorem ok35_5 : ChainOK (34, 5, false) ch35_5 = true := by decide
theorem end35_5 : finish (34, 5, false) ch35_5 = (35, 4, false) := by decide
theorem excluded_35_5 {q p : Int} (hlo : 34 * q ≤ p * 5) (hhi : p * 4 < 35 * q)
    (hlink : ∀ L ∈ ch35_5, L.covers q p → False) : False :=
  pair_excluded ok35_5 (by simpa using hlo) (by rw [end35_5]; simpa using hhi) hlink

/-- `(36,3)`: 5 links, `[35/3, 18)`. -/
def ch36_3 : List Link :=
  [recLink Recs.r1126  -- closed 35/3..13
  , recLink Recs.r1127  -- closed 13..14
  , recLink Recs.r1128  -- closed 14..15
  , recLink Recs.r1129  -- closed 15..17
  , recLink Recs.r1130  -- closed 17..18
  ]

theorem ok36_3 : ChainOK (35, 3, false) ch36_3 = true := by decide
theorem end36_3 : finish (35, 3, false) ch36_3 = (18, 1, false) := by decide
theorem excluded_36_3 {q p : Int} (hlo : 35 * q ≤ p * 3) (hhi : p * 1 < 18 * q)
    (hlink : ∀ L ∈ ch36_3, L.covers q p → False) : False :=
  pair_excluded ok36_3 (by simpa using hlo) (by rw [end36_3]; simpa using hhi) hlink

/-- `(36,4)`: 3 links, `[35/4, 12)`. -/
def ch36_4 : List Link :=
  [recLink Recs.r106  -- closed 35/4..19/2
  , recLink Recs.r107  -- closed 19/2..10
  , recLink Recs.r108  -- closed 10..12
  ]

theorem ok36_4 : ChainOK (35, 4, false) ch36_4 = true := by decide
theorem end36_4 : finish (35, 4, false) ch36_4 = (12, 1, false) := by decide
theorem excluded_36_4 {q p : Int} (hlo : 35 * q ≤ p * 4) (hhi : p * 1 < 12 * q)
    (hlink : ∀ L ∈ ch36_4, L.covers q p → False) : False :=
  pair_excluded ok36_4 (by simpa using hlo) (by rw [end36_4]; simpa using hhi) hlink

/-- `(36,5)`: 2 links, `[7, 9)`. -/
def ch36_5 : List Link :=
  [recLink Recs.r830  -- closed 7..8
  , recLink Recs.r831  -- closed 8..9
  ]

theorem ok36_5 : ChainOK (7, 1, false) ch36_5 = true := by decide
theorem end36_5 : finish (7, 1, false) ch36_5 = (9, 1, false) := by decide
theorem excluded_36_5 {q p : Int} (hlo : 7 * q ≤ p * 1) (hhi : p * 1 < 9 * q)
    (hlink : ∀ L ∈ ch36_5, L.covers q p → False) : False :=
  pair_excluded ok36_5 (by simpa using hlo) (by rw [end36_5]; simpa using hhi) hlink

/-- `(37,3)`: 4 links, `[12, 37/2)`. -/
def ch37_3 : List Link :=
  [recLink Recs.r1131  -- closed 12..27/2
  , recLink Recs.r1132  -- closed 27/2..15
  , recLink Recs.r1133  -- closed 15..17
  , recLink Recs.r1134  -- closed 17..37/2
  ]

theorem ok37_3 : ChainOK (12, 1, false) ch37_3 = true := by decide
theorem end37_3 : finish (12, 1, false) ch37_3 = (37, 2, false) := by decide
theorem excluded_37_3 {q p : Int} (hlo : 12 * q ≤ p * 1) (hhi : p * 2 < 37 * q)
    (hlink : ∀ L ∈ ch37_3, L.covers q p → False) : False :=
  pair_excluded ok37_3 (by simpa using hlo) (by rw [end37_3]; simpa using hhi) hlink

/-- `(37,4)`: 2 links, `[9, 37/3)`. -/
def ch37_4 : List Link :=
  [recLink Recs.r109  -- closed 9..10
  , recLink Recs.r110  -- closed 10..37/3
  ]

theorem ok37_4 : ChainOK (9, 1, false) ch37_4 = true := by decide
theorem end37_4 : finish (9, 1, false) ch37_4 = (37, 3, false) := by decide
theorem excluded_37_4 {q p : Int} (hlo : 9 * q ≤ p * 1) (hhi : p * 3 < 37 * q)
    (hlink : ∀ L ∈ ch37_4, L.covers q p → False) : False :=
  pair_excluded ok37_4 (by simpa using hlo) (by rw [end37_4]; simpa using hhi) hlink

/-- `(37,5)`: 2 links, `[36/5, 37/4)`. -/
def ch37_5 : List Link :=
  [recLink Recs.r832  -- closed 36/5..26/3
  , recLink Recs.r833  -- closed 26/3..37/4
  ]

theorem ok37_5 : ChainOK (36, 5, false) ch37_5 = true := by decide
theorem end37_5 : finish (36, 5, false) ch37_5 = (37, 4, false) := by decide
theorem excluded_37_5 {q p : Int} (hlo : 36 * q ≤ p * 5) (hhi : p * 4 < 37 * q)
    (hlink : ∀ L ∈ ch37_5, L.covers q p → False) : False :=
  pair_excluded ok37_5 (by simpa using hlo) (by rw [end37_5]; simpa using hhi) hlink

/-- `(38,3)`: 4 links, `[37/3, 19)`. -/
def ch38_3 : List Link :=
  [recLink Recs.r1135  -- closed 37/3..14
  , recLink Recs.r1136  -- closed 14..15
  , recLink Recs.r1137  -- closed 15..17
  , recLink Recs.r1138  -- closed 17..19
  ]

theorem ok38_3 : ChainOK (37, 3, false) ch38_3 = true := by decide
theorem end38_3 : finish (37, 3, false) ch38_3 = (19, 1, false) := by decide
theorem excluded_38_3 {q p : Int} (hlo : 37 * q ≤ p * 3) (hhi : p * 1 < 19 * q)
    (hlink : ∀ L ∈ ch38_3, L.covers q p → False) : False :=
  pair_excluded ok38_3 (by simpa using hlo) (by rw [end38_3]; simpa using hhi) hlink

/-- `(38,4)`: 5 links, `[37/4, 38/3)`. -/
def ch38_4 : List Link :=
  [recLink Recs.r111  -- closed 37/4..10
  , recLink Recs.r112  -- closed 10..21/2
  , recLink Recs.r113  -- closed 21/2..43/4
  , recLink Recs.r114  -- closed 43/4..11
  , recLink Recs.r115  -- closed 11..38/3
  ]

theorem ok38_4 : ChainOK (37, 4, false) ch38_4 = true := by decide
theorem end38_4 : finish (37, 4, false) ch38_4 = (38, 3, false) := by decide
theorem excluded_38_4 {q p : Int} (hlo : 37 * q ≤ p * 4) (hhi : p * 3 < 38 * q)
    (hlink : ∀ L ∈ ch38_4, L.covers q p → False) : False :=
  pair_excluded ok38_4 (by simpa using hlo) (by rw [end38_4]; simpa using hhi) hlink

/-- `(38,5)`: 2 links, `[37/5, 19/2)`. -/
def ch38_5 : List Link :=
  [recLink Recs.r834  -- closed 37/5..9
  , recLink Recs.r835  -- closed 9..19/2
  ]

theorem ok38_5 : ChainOK (37, 5, false) ch38_5 = true := by decide
theorem end38_5 : finish (37, 5, false) ch38_5 = (19, 2, false) := by decide
theorem excluded_38_5 {q p : Int} (hlo : 37 * q ≤ p * 5) (hhi : p * 2 < 19 * q)
    (hlink : ∀ L ∈ ch38_5, L.covers q p → False) : False :=
  pair_excluded ok38_5 (by simpa using hlo) (by rw [end38_5]; simpa using hhi) hlink

/-- `(39,3)`: 4 links, `[38/3, 39/2)`. -/
def ch39_3 : List Link :=
  [recLink Recs.r1139  -- closed 38/3..43/3
  , recLink Recs.r1140  -- closed 43/3..16
  , recLink Recs.r1141  -- closed 16..18
  , recLink Recs.r1142  -- closed 18..39/2
  ]

theorem ok39_3 : ChainOK (38, 3, false) ch39_3 = true := by decide
theorem end39_3 : finish (38, 3, false) ch39_3 = (39, 2, false) := by decide
theorem excluded_39_3 {q p : Int} (hlo : 38 * q ≤ p * 3) (hhi : p * 2 < 39 * q)
    (hlink : ∀ L ∈ ch39_3, L.covers q p → False) : False :=
  pair_excluded ok39_3 (by simpa using hlo) (by rw [end39_3]; simpa using hhi) hlink

/-- `(39,4)`: 4 links, `[19/2, 13)`. -/
def ch39_4 : List Link :=
  [recLink Recs.r116  -- closed 19/2..10
  , recLink Recs.r117  -- closed 10..21/2
  , recLink Recs.r118  -- closed 21/2..11
  , recLink Recs.r119  -- closed 11..13
  ]

theorem ok39_4 : ChainOK (19, 2, false) ch39_4 = true := by decide
theorem end39_4 : finish (19, 2, false) ch39_4 = (13, 1, false) := by decide
theorem excluded_39_4 {q p : Int} (hlo : 19 * q ≤ p * 2) (hhi : p * 1 < 13 * q)
    (hlink : ∀ L ∈ ch39_4, L.covers q p → False) : False :=
  pair_excluded ok39_4 (by simpa using hlo) (by rw [end39_4]; simpa using hhi) hlink

/-- `(39,5)`: 3 links, `[38/5, 39/4)`. -/
def ch39_5 : List Link :=
  [recLink Recs.r836  -- closed 38/5..33/4
  , recLink Recs.r837  -- closed 33/4..29/3
  , recLink Recs.r838  -- closed 29/3..39/4
  ]

theorem ok39_5 : ChainOK (38, 5, false) ch39_5 = true := by decide
theorem end39_5 : finish (38, 5, false) ch39_5 = (39, 4, false) := by decide
theorem excluded_39_5 {q p : Int} (hlo : 38 * q ≤ p * 5) (hhi : p * 4 < 39 * q)
    (hlink : ∀ L ∈ ch39_5, L.covers q p → False) : False :=
  pair_excluded ok39_5 (by simpa using hlo) (by rw [end39_5]; simpa using hhi) hlink

/-- `(40,3)`: 4 links, `[13, 20)`. -/
def ch40_3 : List Link :=
  [recLink Recs.r1143  -- closed 13..15
  , recLink Recs.r1144  -- closed 15..33/2
  , recLink Recs.r1145  -- closed 33/2..19
  , recLink Recs.r1146  -- closed 19..20
  ]

theorem ok40_3 : ChainOK (13, 1, false) ch40_3 = true := by decide
theorem end40_3 : finish (13, 1, false) ch40_3 = (20, 1, false) := by decide
theorem excluded_40_3 {q p : Int} (hlo : 13 * q ≤ p * 1) (hhi : p * 1 < 20 * q)
    (hlink : ∀ L ∈ ch40_3, L.covers q p → False) : False :=
  pair_excluded ok40_3 (by simpa using hlo) (by rw [end40_3]; simpa using hhi) hlink

/-- `(40,4)`: 3 links, `[39/4, 40/3)`. -/
def ch40_4 : List Link :=
  [recLink Recs.r120  -- closed 39/4..21/2
  , recLink Recs.r121  -- closed 21/2..11
  , recLink Recs.r122  -- closed 11..40/3
  ]

theorem ok40_4 : ChainOK (39, 4, false) ch40_4 = true := by decide
theorem end40_4 : finish (39, 4, false) ch40_4 = (40, 3, false) := by decide
theorem excluded_40_4 {q p : Int} (hlo : 39 * q ≤ p * 4) (hhi : p * 3 < 40 * q)
    (hlink : ∀ L ∈ ch40_4, L.covers q p → False) : False :=
  pair_excluded ok40_4 (by simpa using hlo) (by rw [end40_4]; simpa using hhi) hlink

/-- `(40,5)`: 3 links, `[39/5, 10)`. -/
def ch40_5 : List Link :=
  [recLink Recs.r839  -- closed 39/5..44/5
  , recLink Recs.r840  -- closed 44/5..39/4
  , recLink Recs.r841  -- closed 39/4..10
  ]

theorem ok40_5 : ChainOK (39, 5, false) ch40_5 = true := by decide
theorem end40_5 : finish (39, 5, false) ch40_5 = (10, 1, false) := by decide
theorem excluded_40_5 {q p : Int} (hlo : 39 * q ≤ p * 5) (hhi : p * 1 < 10 * q)
    (hlink : ∀ L ∈ ch40_5, L.covers q p → False) : False :=
  pair_excluded ok40_5 (by simpa using hlo) (by rw [end40_5]; simpa using hhi) hlink

/-- `(41,3)`: 4 links, `[40/3, 41/2)`. -/
def ch41_3 : List Link :=
  [recLink Recs.r1147  -- closed 40/3..15
  , recLink Recs.r1148  -- closed 15..33/2
  , recLink Recs.r1149  -- closed 33/2..19
  , recLink Recs.r1150  -- closed 19..41/2
  ]

theorem ok41_3 : ChainOK (40, 3, false) ch41_3 = true := by decide
theorem end41_3 : finish (40, 3, false) ch41_3 = (41, 2, false) := by decide
theorem excluded_41_3 {q p : Int} (hlo : 40 * q ≤ p * 3) (hhi : p * 2 < 41 * q)
    (hlink : ∀ L ∈ ch41_3, L.covers q p → False) : False :=
  pair_excluded ok41_3 (by simpa using hlo) (by rw [end41_3]; simpa using hhi) hlink

/-- `(41,4)`: 7 links, `[10, 41/3)`. -/
def ch41_4 : List Link :=
  [recLink Recs.r123  -- closed 10..11
  , recLink Recs.r124  -- closed 11..23/2
  , recLink Recs.r125  -- closed 23/2..47/4
  , recLink Recs.r126  -- closed 47/4..12
  , recLink Recs.r127  -- closed 12..25/2
  , recLink Recs.r128  -- closed 25/2..13
  , recLink Recs.r129  -- closed 13..41/3
  ]

theorem ok41_4 : ChainOK (10, 1, false) ch41_4 = true := by decide
theorem end41_4 : finish (10, 1, false) ch41_4 = (41, 3, false) := by decide
theorem excluded_41_4 {q p : Int} (hlo : 10 * q ≤ p * 1) (hhi : p * 3 < 41 * q)
    (hlink : ∀ L ∈ ch41_4, L.covers q p → False) : False :=
  pair_excluded ok41_4 (by simpa using hlo) (by rw [end41_4]; simpa using hhi) hlink

/-- `(41,5)`: 2 links, `[8, 41/4)`. -/
def ch41_5 : List Link :=
  [recLink Recs.r842  -- closed 8..28/3
  , recLink Recs.r843  -- closed 28/3..41/4
  ]

theorem ok41_5 : ChainOK (8, 1, false) ch41_5 = true := by decide
theorem end41_5 : finish (8, 1, false) ch41_5 = (41, 4, false) := by decide
theorem excluded_41_5 {q p : Int} (hlo : 8 * q ≤ p * 1) (hhi : p * 4 < 41 * q)
    (hlink : ∀ L ∈ ch41_5, L.covers q p → False) : False :=
  pair_excluded ok41_5 (by simpa using hlo) (by rw [end41_5]; simpa using hhi) hlink

/-- `(42,3)`: 4 links, `[41/3, 21)`. -/
def ch42_3 : List Link :=
  [recLink Recs.r1151  -- closed 41/3..31/2
  , recLink Recs.r1152  -- closed 31/2..35/2
  , recLink Recs.r1153  -- closed 35/2..61/3
  , recLink Recs.r1154  -- closed 61/3..21
  ]

theorem ok42_3 : ChainOK (41, 3, false) ch42_3 = true := by decide
theorem end42_3 : finish (41, 3, false) ch42_3 = (21, 1, false) := by decide
theorem excluded_42_3 {q p : Int} (hlo : 41 * q ≤ p * 3) (hhi : p * 1 < 21 * q)
    (hlink : ∀ L ∈ ch42_3, L.covers q p → False) : False :=
  pair_excluded ok42_3 (by simpa using hlo) (by rw [end42_3]; simpa using hhi) hlink

/-- `(42,4)`: 7 links, `[41/4, 14)`. -/
def ch42_4 : List Link :=
  [recLink Recs.r130  -- closed 41/4..11
  , recLink Recs.r131  -- closed 11..23/2
  , recLink Recs.r132  -- closed 23/2..12
  , recLink Recs.r133  -- closed 12..25/2
  , recLink Recs.r134  -- closed 25/2..13
  , recLink Recs.r135  -- closed 13..27/2
  , recLink Recs.r136  -- closed 27/2..14
  ]

theorem ok42_4 : ChainOK (41, 4, false) ch42_4 = true := by decide
theorem end42_4 : finish (41, 4, false) ch42_4 = (14, 1, false) := by decide
theorem excluded_42_4 {q p : Int} (hlo : 41 * q ≤ p * 4) (hhi : p * 1 < 14 * q)
    (hlink : ∀ L ∈ ch42_4, L.covers q p → False) : False :=
  pair_excluded ok42_4 (by simpa using hlo) (by rw [end42_4]; simpa using hhi) hlink

/-- `(42,5)`: 2 links, `[41/5, 21/2)`. -/
def ch42_5 : List Link :=
  [recLink Recs.r844  -- closed 41/5..10
  , recLink Recs.r845  -- closed 10..21/2
  ]

theorem ok42_5 : ChainOK (41, 5, false) ch42_5 = true := by decide
theorem end42_5 : finish (41, 5, false) ch42_5 = (21, 2, false) := by decide
theorem excluded_42_5 {q p : Int} (hlo : 41 * q ≤ p * 5) (hhi : p * 2 < 21 * q)
    (hlink : ∀ L ∈ ch42_5, L.covers q p → False) : False :=
  pair_excluded ok42_5 (by simpa using hlo) (by rw [end42_5]; simpa using hhi) hlink

/-- `(43,3)`: 4 links, `[14, 43/2)`. -/
def ch43_3 : List Link :=
  [recLink Recs.r1155  -- closed 14..16
  , recLink Recs.r1156  -- closed 16..18
  , recLink Recs.r1157  -- closed 18..41/2
  , recLink Recs.r1158  -- closed 41/2..43/2
  ]

theorem ok43_3 : ChainOK (14, 1, false) ch43_3 = true := by decide
theorem end43_3 : finish (14, 1, false) ch43_3 = (43, 2, false) := by decide
theorem excluded_43_3 {q p : Int} (hlo : 14 * q ≤ p * 1) (hhi : p * 2 < 43 * q)
    (hlink : ∀ L ∈ ch43_3, L.covers q p → False) : False :=
  pair_excluded ok43_3 (by simpa using hlo) (by rw [end43_3]; simpa using hhi) hlink

/-- `(43,4)`: 7 links, `[21/2, 43/3)`. -/
def ch43_4 : List Link :=
  [recLink Recs.r137  -- closed 21/2..45/4
  , recLink Recs.r138  -- closed 45/4..47/4
  , recLink Recs.r139  -- closed 47/4..12
  , recLink Recs.r140  -- closed 12..25/2
  , recLink Recs.r141  -- closed 25/2..13
  , recLink Recs.r142  -- closed 13..27/2
  , recLink Recs.r143  -- closed 27/2..43/3
  ]

theorem ok43_4 : ChainOK (21, 2, false) ch43_4 = true := by decide
theorem end43_4 : finish (21, 2, false) ch43_4 = (43, 3, false) := by decide
theorem excluded_43_4 {q p : Int} (hlo : 21 * q ≤ p * 2) (hhi : p * 3 < 43 * q)
    (hlink : ∀ L ∈ ch43_4, L.covers q p → False) : False :=
  pair_excluded ok43_4 (by simpa using hlo) (by rw [end43_4]; simpa using hhi) hlink

/-- `(43,5)`: 2 links, `[42/5, 43/4)`. -/
def ch43_5 : List Link :=
  [recLink Recs.r846  -- closed 42/5..10
  , recLink Recs.r847  -- closed 10..43/4
  ]

theorem ok43_5 : ChainOK (42, 5, false) ch43_5 = true := by decide
theorem end43_5 : finish (42, 5, false) ch43_5 = (43, 4, false) := by decide
theorem excluded_43_5 {q p : Int} (hlo : 42 * q ≤ p * 5) (hhi : p * 4 < 43 * q)
    (hlink : ∀ L ∈ ch43_5, L.covers q p → False) : False :=
  pair_excluded ok43_5 (by simpa using hlo) (by rw [end43_5]; simpa using hhi) hlink

/-- `(44,3)`: 3 links, `[43/3, 22)`. -/
def ch44_3 : List Link :=
  [recLink Recs.r1159  -- closed 43/3..33/2
  , recLink Recs.r1160  -- closed 33/2..56/3
  , recLink Recs.r1161  -- closed 56/3..22
  ]

theorem ok44_3 : ChainOK (43, 3, false) ch44_3 = true := by decide
theorem end44_3 : finish (43, 3, false) ch44_3 = (22, 1, false) := by decide
theorem excluded_44_3 {q p : Int} (hlo : 43 * q ≤ p * 3) (hhi : p * 1 < 22 * q)
    (hlink : ∀ L ∈ ch44_3, L.covers q p → False) : False :=
  pair_excluded ok44_3 (by simpa using hlo) (by rw [end44_3]; simpa using hhi) hlink

/-- `(44,4)`: 8 links, `[43/4, 44/3)`. -/
def ch44_4 : List Link :=
  [recLink Recs.r144  -- closed 43/4..35/3
  , recLink Recs.r145  -- closed 35/3..49/4
  , recLink Recs.r146  -- closed 49/4..25/2
  , recLink Recs.r147  -- closed 25/2..51/4
  , recLink Recs.r148  -- closed 51/4..13
  , recLink Recs.r149  -- closed 13..27/2
  , recLink Recs.r150  -- closed 27/2..43/3
  , recLink Recs.r151  -- closed 43/3..44/3
  ]

theorem ok44_4 : ChainOK (43, 4, false) ch44_4 = true := by decide
theorem end44_4 : finish (43, 4, false) ch44_4 = (44, 3, false) := by decide
theorem excluded_44_4 {q p : Int} (hlo : 43 * q ≤ p * 4) (hhi : p * 3 < 44 * q)
    (hlink : ∀ L ∈ ch44_4, L.covers q p → False) : False :=
  pair_excluded ok44_4 (by simpa using hlo) (by rw [end44_4]; simpa using hhi) hlink

/-- `(44,5)`: 2 links, `[43/5, 11)`. -/
def ch44_5 : List Link :=
  [recLink Recs.r848  -- closed 43/5..28/3
  , recLink Recs.r849  -- closed 28/3..11
  ]

theorem ok44_5 : ChainOK (43, 5, false) ch44_5 = true := by decide
theorem end44_5 : finish (43, 5, false) ch44_5 = (11, 1, false) := by decide
theorem excluded_44_5 {q p : Int} (hlo : 43 * q ≤ p * 5) (hhi : p * 1 < 11 * q)
    (hlink : ∀ L ∈ ch44_5, L.covers q p → False) : False :=
  pair_excluded ok44_5 (by simpa using hlo) (by rw [end44_5]; simpa using hhi) hlink

/-- `(45,3)`: 4 links, `[44/3, 45/2)`. -/
def ch45_3 : List Link :=
  [recLink Recs.r1162  -- closed 44/3..67/4
  , recLink Recs.r1163  -- closed 67/4..18
  , recLink Recs.r1164  -- closed 18..20
  , recLink Recs.r1165  -- closed 20..45/2
  ]

theorem ok45_3 : ChainOK (44, 3, false) ch45_3 = true := by decide
theorem end45_3 : finish (44, 3, false) ch45_3 = (45, 2, false) := by decide
theorem excluded_45_3 {q p : Int} (hlo : 44 * q ≤ p * 3) (hhi : p * 2 < 45 * q)
    (hlink : ∀ L ∈ ch45_3, L.covers q p → False) : False :=
  pair_excluded ok45_3 (by simpa using hlo) (by rw [end45_3]; simpa using hhi) hlink

/-- `(45,4)`: 6 links, `[11, 15)`. -/
def ch45_4 : List Link :=
  [recLink Recs.r152  -- closed 11..12
  , recLink Recs.r153  -- closed 12..25/2
  , recLink Recs.r154  -- closed 25/2..13
  , recLink Recs.r155  -- closed 13..27/2
  , recLink Recs.r156  -- closed 27/2..14
  , recLink Recs.r157  -- closed 14..15
  ]

theorem ok45_4 : ChainOK (11, 1, false) ch45_4 = true := by decide
theorem end45_4 : finish (11, 1, false) ch45_4 = (15, 1, false) := by decide
theorem excluded_45_4 {q p : Int} (hlo : 11 * q ≤ p * 1) (hhi : p * 1 < 15 * q)
    (hlink : ∀ L ∈ ch45_4, L.covers q p → False) : False :=
  pair_excluded ok45_4 (by simpa using hlo) (by rw [end45_4]; simpa using hhi) hlink

/-- `(45,5)`: 2 links, `[44/5, 45/4)`. -/
def ch45_5 : List Link :=
  [recLink Recs.r850  -- closed 44/5..10
  , recLink Recs.r851  -- closed 10..45/4
  ]

theorem ok45_5 : ChainOK (44, 5, false) ch45_5 = true := by decide
theorem end45_5 : finish (44, 5, false) ch45_5 = (45, 4, false) := by decide
theorem excluded_45_5 {q p : Int} (hlo : 44 * q ≤ p * 5) (hhi : p * 4 < 45 * q)
    (hlink : ∀ L ∈ ch45_5, L.covers q p → False) : False :=
  pair_excluded ok45_5 (by simpa using hlo) (by rw [end45_5]; simpa using hhi) hlink

/-- `(46,3)`: 4 links, `[15, 23)`. -/
def ch46_3 : List Link :=
  [recLink Recs.r1166  -- closed 15..17
  , recLink Recs.r1167  -- closed 17..19
  , recLink Recs.r1168  -- closed 19..65/3
  , recLink Recs.r1169  -- closed 65/3..23
  ]

theorem ok46_3 : ChainOK (15, 1, false) ch46_3 = true := by decide
theorem end46_3 : finish (15, 1, false) ch46_3 = (23, 1, false) := by decide
theorem excluded_46_3 {q p : Int} (hlo : 15 * q ≤ p * 1) (hhi : p * 1 < 23 * q)
    (hlink : ∀ L ∈ ch46_3, L.covers q p → False) : False :=
  pair_excluded ok46_3 (by simpa using hlo) (by rw [end46_3]; simpa using hhi) hlink

/-- `(46,4)`: 7 links, `[45/4, 46/3)`. -/
def ch46_4 : List Link :=
  [recLink Recs.r158  -- closed 45/4..12
  , recLink Recs.r159  -- closed 12..25/2
  , recLink Recs.r160  -- closed 25/2..13
  , recLink Recs.r161  -- closed 13..27/2
  , recLink Recs.r162  -- closed 27/2..14
  , recLink Recs.r163  -- closed 14..29/2
  , recLink Recs.r164  -- closed 29/2..46/3
  ]

theorem ok46_4 : ChainOK (45, 4, false) ch46_4 = true := by decide
theorem end46_4 : finish (45, 4, false) ch46_4 = (46, 3, false) := by decide
theorem excluded_46_4 {q p : Int} (hlo : 45 * q ≤ p * 4) (hhi : p * 3 < 46 * q)
    (hlink : ∀ L ∈ ch46_4, L.covers q p → False) : False :=
  pair_excluded ok46_4 (by simpa using hlo) (by rw [end46_4]; simpa using hhi) hlink

/-- `(46,5)`: 2 links, `[9, 23/2)`. -/
def ch46_5 : List Link :=
  [recLink Recs.r852  -- closed 9..11
  , recLink Recs.r853  -- closed 11..23/2
  ]

theorem ok46_5 : ChainOK (9, 1, false) ch46_5 = true := by decide
theorem end46_5 : finish (9, 1, false) ch46_5 = (23, 2, false) := by decide
theorem excluded_46_5 {q p : Int} (hlo : 9 * q ≤ p * 1) (hhi : p * 2 < 23 * q)
    (hlink : ∀ L ∈ ch46_5, L.covers q p → False) : False :=
  pair_excluded ok46_5 (by simpa using hlo) (by rw [end46_5]; simpa using hhi) hlink

/-- `(47,3)`: 4 links, `[46/3, 47/2)`. -/
def ch47_3 : List Link :=
  [recLink Recs.r1170  -- closed 46/3..53/3
  , recLink Recs.r1171  -- closed 53/3..20
  , recLink Recs.r1172  -- closed 20..23
  , recLink Recs.r1173  -- closed 23..47/2
  ]

theorem ok47_3 : ChainOK (46, 3, false) ch47_3 = true := by decide
theorem end47_3 : finish (46, 3, false) ch47_3 = (47, 2, false) := by decide
theorem excluded_47_3 {q p : Int} (hlo : 46 * q ≤ p * 3) (hhi : p * 2 < 47 * q)
    (hlink : ∀ L ∈ ch47_3, L.covers q p → False) : False :=
  pair_excluded ok47_3 (by simpa using hlo) (by rw [end47_3]; simpa using hhi) hlink

/-- `(47,4)`: 8 links, `[23/2, 47/3)`. -/
def ch47_4 : List Link :=
  [recLink Recs.r165  -- closed 23/2..37/3
  , recLink Recs.r166  -- closed 37/3..13
  , recLink Recs.r167  -- closed 13..27/2
  , recLink Recs.r168  -- closed 27/2..55/4
  , recLink Recs.r169  -- closed 55/4..14
  , recLink Recs.r170  -- closed 14..29/2
  , recLink Recs.r171  -- closed 29/2..31/2
  , recLink Recs.r172  -- closed 31/2..47/3
  ]

theorem ok47_4 : ChainOK (23, 2, false) ch47_4 = true := by decide
theorem end47_4 : finish (23, 2, false) ch47_4 = (47, 3, false) := by decide
theorem excluded_47_4 {q p : Int} (hlo : 23 * q ≤ p * 2) (hhi : p * 3 < 47 * q)
    (hlink : ∀ L ∈ ch47_4, L.covers q p → False) : False :=
  pair_excluded ok47_4 (by simpa using hlo) (by rw [end47_4]; simpa using hhi) hlink

/-- `(47,5)`: 2 links, `[46/5, 47/4)`. -/
def ch47_5 : List Link :=
  [recLink Recs.r854  -- closed 46/5..11
  , recLink Recs.r855  -- closed 11..47/4
  ]

theorem ok47_5 : ChainOK (46, 5, false) ch47_5 = true := by decide
theorem end47_5 : finish (46, 5, false) ch47_5 = (47, 4, false) := by decide
theorem excluded_47_5 {q p : Int} (hlo : 46 * q ≤ p * 5) (hhi : p * 4 < 47 * q)
    (hlink : ∀ L ∈ ch47_5, L.covers q p → False) : False :=
  pair_excluded ok47_5 (by simpa using hlo) (by rw [end47_5]; simpa using hhi) hlink

/-- `(48,3)`: 4 links, `[47/3, 24)`. -/
def ch48_3 : List Link :=
  [recLink Recs.r1174  -- closed 47/3..18
  , recLink Recs.r1175  -- closed 18..20
  , recLink Recs.r1176  -- closed 20..23
  , recLink Recs.r1177  -- closed 23..24
  ]

theorem ok48_3 : ChainOK (47, 3, false) ch48_3 = true := by decide
theorem end48_3 : finish (47, 3, false) ch48_3 = (24, 1, false) := by decide
theorem excluded_48_3 {q p : Int} (hlo : 47 * q ≤ p * 3) (hhi : p * 1 < 24 * q)
    (hlink : ∀ L ∈ ch48_3, L.covers q p → False) : False :=
  pair_excluded ok48_3 (by simpa using hlo) (by rw [end48_3]; simpa using hhi) hlink

/-- `(48,4)`: 7 links, `[47/4, 16)`. -/
def ch48_4 : List Link :=
  [recLink Recs.r173  -- closed 47/4..51/4
  , recLink Recs.r174  -- closed 51/4..40/3
  , recLink Recs.r175  -- closed 40/3..41/3
  , recLink Recs.r176  -- closed 41/3..14
  , recLink Recs.r177  -- closed 14..29/2
  , recLink Recs.r178  -- closed 29/2..46/3
  , recLink Recs.r179  -- closed 46/3..16
  ]

theorem ok48_4 : ChainOK (47, 4, false) ch48_4 = true := by decide
theorem end48_4 : finish (47, 4, false) ch48_4 = (16, 1, false) := by decide
theorem excluded_48_4 {q p : Int} (hlo : 47 * q ≤ p * 4) (hhi : p * 1 < 16 * q)
    (hlink : ∀ L ∈ ch48_4, L.covers q p → False) : False :=
  pair_excluded ok48_4 (by simpa using hlo) (by rw [end48_4]; simpa using hhi) hlink

/-- `(48,5)`: 2 links, `[47/5, 12)`. -/
def ch48_5 : List Link :=
  [recLink Recs.r856  -- closed 47/5..34/3
  , recLink Recs.r857  -- closed 34/3..12
  ]

theorem ok48_5 : ChainOK (47, 5, false) ch48_5 = true := by decide
theorem end48_5 : finish (47, 5, false) ch48_5 = (12, 1, false) := by decide
theorem excluded_48_5 {q p : Int} (hlo : 47 * q ≤ p * 5) (hhi : p * 1 < 12 * q)
    (hlink : ∀ L ∈ ch48_5, L.covers q p → False) : False :=
  pair_excluded ok48_5 (by simpa using hlo) (by rw [end48_5]; simpa using hhi) hlink

/-- `(49,3)`: 4 links, `[16, 49/2)`. -/
def ch49_3 : List Link :=
  [recLink Recs.r1178  -- closed 16..18
  , recLink Recs.r1179  -- closed 18..20
  , recLink Recs.r1180  -- closed 20..23
  , recLink Recs.r1181  -- closed 23..49/2
  ]

theorem ok49_3 : ChainOK (16, 1, false) ch49_3 = true := by decide
theorem end49_3 : finish (16, 1, false) ch49_3 = (49, 2, false) := by decide
theorem excluded_49_3 {q p : Int} (hlo : 16 * q ≤ p * 1) (hhi : p * 2 < 49 * q)
    (hlink : ∀ L ∈ ch49_3, L.covers q p → False) : False :=
  pair_excluded ok49_3 (by simpa using hlo) (by rw [end49_3]; simpa using hhi) hlink

/-- `(49,4)`: 6 links, `[12, 49/3)`. -/
def ch49_4 : List Link :=
  [recLink Recs.r180  -- closed 12..13
  , recLink Recs.r181  -- closed 13..27/2
  , recLink Recs.r182  -- closed 27/2..14
  , recLink Recs.r183  -- closed 14..29/2
  , recLink Recs.r184  -- closed 29/2..61/4
  , recLink Recs.r185  -- closed 61/4..49/3
  ]

theorem ok49_4 : ChainOK (12, 1, false) ch49_4 = true := by decide
theorem end49_4 : finish (12, 1, false) ch49_4 = (49, 3, false) := by decide
theorem excluded_49_4 {q p : Int} (hlo : 12 * q ≤ p * 1) (hhi : p * 3 < 49 * q)
    (hlink : ∀ L ∈ ch49_4, L.covers q p → False) : False :=
  pair_excluded ok49_4 (by simpa using hlo) (by rw [end49_4]; simpa using hhi) hlink

/-- `(49,5)`: 2 links, `[48/5, 49/4)`. -/
def ch49_5 : List Link :=
  [recLink Recs.r858  -- closed 48/5..21/2
  , recLink Recs.r859  -- closed 21/2..49/4
  ]

theorem ok49_5 : ChainOK (48, 5, false) ch49_5 = true := by decide
theorem end49_5 : finish (48, 5, false) ch49_5 = (49, 4, false) := by decide
theorem excluded_49_5 {q p : Int} (hlo : 48 * q ≤ p * 5) (hhi : p * 4 < 49 * q)
    (hlink : ∀ L ∈ ch49_5, L.covers q p → False) : False :=
  pair_excluded ok49_5 (by simpa using hlo) (by rw [end49_5]; simpa using hhi) hlink

/-- `(50,3)`: 3 links, `[49/3, 25)`. -/
def ch50_3 : List Link :=
  [recLink Recs.r1182  -- closed 49/3..19
  , recLink Recs.r1183  -- closed 19..64/3
  , recLink Recs.r1184  -- closed 64/3..25
  ]

theorem ok50_3 : ChainOK (49, 3, false) ch50_3 = true := by decide
theorem end50_3 : finish (49, 3, false) ch50_3 = (25, 1, false) := by decide
theorem excluded_50_3 {q p : Int} (hlo : 49 * q ≤ p * 3) (hhi : p * 1 < 25 * q)
    (hlink : ∀ L ∈ ch50_3, L.covers q p → False) : False :=
  pair_excluded ok50_3 (by simpa using hlo) (by rw [end50_3]; simpa using hhi) hlink

/-- `(50,4)`: 7 links, `[49/4, 50/3)`. -/
def ch50_4 : List Link :=
  [recLink Recs.r186  -- closed 49/4..53/4
  , recLink Recs.r187  -- closed 53/4..14
  , recLink Recs.r188  -- closed 14..29/2
  , recLink Recs.r189  -- closed 29/2..59/4
  , recLink Recs.r190  -- closed 59/4..15
  , recLink Recs.r191  -- closed 15..16
  , recLink Recs.r192  -- closed 16..50/3
  ]

theorem ok50_4 : ChainOK (49, 4, false) ch50_4 = true := by decide
theorem end50_4 : finish (49, 4, false) ch50_4 = (50, 3, false) := by decide
theorem excluded_50_4 {q p : Int} (hlo : 49 * q ≤ p * 4) (hhi : p * 3 < 50 * q)
    (hlink : ∀ L ∈ ch50_4, L.covers q p → False) : False :=
  pair_excluded ok50_4 (by simpa using hlo) (by rw [end50_4]; simpa using hhi) hlink

/-- `(50,5)`: 2 links, `[49/5, 25/2)`. -/
def ch50_5 : List Link :=
  [recLink Recs.r860  -- closed 49/5..11
  , recLink Recs.r861  -- closed 11..25/2
  ]

theorem ok50_5 : ChainOK (49, 5, false) ch50_5 = true := by decide
theorem end50_5 : finish (49, 5, false) ch50_5 = (25, 2, false) := by decide
theorem excluded_50_5 {q p : Int} (hlo : 49 * q ≤ p * 5) (hhi : p * 2 < 25 * q)
    (hlink : ∀ L ∈ ch50_5, L.covers q p → False) : False :=
  pair_excluded ok50_5 (by simpa using hlo) (by rw [end50_5]; simpa using hhi) hlink

/-- `(51,3)`: 4 links, `[50/3, 51/2)`. -/
def ch51_3 : List Link :=
  [recLink Recs.r1185  -- closed 50/3..19
  , recLink Recs.r1186  -- closed 19..64/3
  , recLink Recs.r1187  -- closed 64/3..76/3
  , recLink Recs.r1188  -- closed 76/3..51/2
  ]

theorem ok51_3 : ChainOK (50, 3, false) ch51_3 = true := by decide
theorem end51_3 : finish (50, 3, false) ch51_3 = (51, 2, false) := by decide
theorem excluded_51_3 {q p : Int} (hlo : 50 * q ≤ p * 3) (hhi : p * 2 < 51 * q)
    (hlink : ∀ L ∈ ch51_3, L.covers q p → False) : False :=
  pair_excluded ok51_3 (by simpa using hlo) (by rw [end51_3]; simpa using hhi) hlink

/-- `(51,4)`: 6 links, `[25/2, 17)`. -/
def ch51_4 : List Link :=
  [recLink Recs.r193  -- closed 25/2..27/2
  , recLink Recs.r194  -- closed 27/2..14
  , recLink Recs.r195  -- closed 14..29/2
  , recLink Recs.r196  -- closed 29/2..15
  , recLink Recs.r197  -- closed 15..16
  , recLink Recs.r198  -- closed 16..17
  ]

theorem ok51_4 : ChainOK (25, 2, false) ch51_4 = true := by decide
theorem end51_4 : finish (25, 2, false) ch51_4 = (17, 1, false) := by decide
theorem excluded_51_4 {q p : Int} (hlo : 25 * q ≤ p * 2) (hhi : p * 1 < 17 * q)
    (hlink : ∀ L ∈ ch51_4, L.covers q p → False) : False :=
  pair_excluded ok51_4 (by simpa using hlo) (by rw [end51_4]; simpa using hhi) hlink

/-- `(51,5)`: 2 links, `[10, 51/4)`. -/
def ch51_5 : List Link :=
  [recLink Recs.r862  -- closed 10..12
  , recLink Recs.r863  -- closed 12..51/4
  ]

theorem ok51_5 : ChainOK (10, 1, false) ch51_5 = true := by decide
theorem end51_5 : finish (10, 1, false) ch51_5 = (51, 4, false) := by decide
theorem excluded_51_5 {q p : Int} (hlo : 10 * q ≤ p * 1) (hhi : p * 4 < 51 * q)
    (hlink : ∀ L ∈ ch51_5, L.covers q p → False) : False :=
  pair_excluded ok51_5 (by simpa using hlo) (by rw [end51_5]; simpa using hhi) hlink

/-- `(52,3)`: 3 links, `[17, 26)`. -/
def ch52_3 : List Link :=
  [recLink Recs.r1189  -- closed 17..58/3
  , recLink Recs.r1190  -- closed 58/3..67/3
  , recLink Recs.r1191  -- closed 67/3..26
  ]

theorem ok52_3 : ChainOK (17, 1, false) ch52_3 = true := by decide
theorem end52_3 : finish (17, 1, false) ch52_3 = (26, 1, false) := by decide
theorem excluded_52_3 {q p : Int} (hlo : 17 * q ≤ p * 1) (hhi : p * 1 < 26 * q)
    (hlink : ∀ L ∈ ch52_3, L.covers q p → False) : False :=
  pair_excluded ok52_3 (by simpa using hlo) (by rw [end52_3]; simpa using hhi) hlink

/-- `(52,4)`: 6 links, `[51/4, 52/3)`. -/
def ch52_4 : List Link :=
  [recLink Recs.r199  -- closed 51/4..14
  , recLink Recs.r200  -- closed 14..29/2
  , recLink Recs.r201  -- closed 29/2..15
  , recLink Recs.r202  -- closed 15..16
  , recLink Recs.r203  -- closed 16..17
  , recLink Recs.r204  -- closed 17..52/3
  ]

theorem ok52_4 : ChainOK (51, 4, false) ch52_4 = true := by decide
theorem end52_4 : finish (51, 4, false) ch52_4 = (52, 3, false) := by decide
theorem excluded_52_4 {q p : Int} (hlo : 51 * q ≤ p * 4) (hhi : p * 3 < 52 * q)
    (hlink : ∀ L ∈ ch52_4, L.covers q p → False) : False :=
  pair_excluded ok52_4 (by simpa using hlo) (by rw [end52_4]; simpa using hhi) hlink

/-- `(52,5)`: 2 links, `[51/5, 13)`. -/
def ch52_5 : List Link :=
  [recLink Recs.r864  -- closed 51/5..37/3
  , recLink Recs.r865  -- closed 37/3..13
  ]

theorem ok52_5 : ChainOK (51, 5, false) ch52_5 = true := by decide
theorem end52_5 : finish (51, 5, false) ch52_5 = (13, 1, false) := by decide
theorem excluded_52_5 {q p : Int} (hlo : 51 * q ≤ p * 5) (hhi : p * 1 < 13 * q)
    (hlink : ∀ L ∈ ch52_5, L.covers q p → False) : False :=
  pair_excluded ok52_5 (by simpa using hlo) (by rw [end52_5]; simpa using hhi) hlink

/-- `(53,3)`: 3 links, `[52/3, 53/2)`. -/
def ch53_3 : List Link :=
  [recLink Recs.r1192  -- closed 52/3..20
  , recLink Recs.r1193  -- closed 20..45/2
  , recLink Recs.r1194  -- closed 45/2..53/2
  ]

theorem ok53_3 : ChainOK (52, 3, false) ch53_3 = true := by decide
theorem end53_3 : finish (52, 3, false) ch53_3 = (53, 2, false) := by decide
theorem excluded_53_3 {q p : Int} (hlo : 52 * q ≤ p * 3) (hhi : p * 2 < 53 * q)
    (hlink : ∀ L ∈ ch53_3, L.covers q p → False) : False :=
  pair_excluded ok53_3 (by simpa using hlo) (by rw [end53_3]; simpa using hhi) hlink

/-- `(53,4)`: 8 links, `[13, 53/3)`. -/
def ch53_4 : List Link :=
  [recLink Recs.r205  -- closed 13..14
  , recLink Recs.r206  -- closed 14..29/2
  , recLink Recs.r207  -- closed 29/2..15
  , recLink Recs.r208  -- closed 15..31/2
  , recLink Recs.r209  -- closed 31/2..63/4
  , recLink Recs.r210  -- closed 63/4..16
  , recLink Recs.r211  -- closed 16..17
  , recLink Recs.r212  -- closed 17..53/3
  ]

theorem ok53_4 : ChainOK (13, 1, false) ch53_4 = true := by decide
theorem end53_4 : finish (13, 1, false) ch53_4 = (53, 3, false) := by decide
theorem excluded_53_4 {q p : Int} (hlo : 13 * q ≤ p * 1) (hhi : p * 3 < 53 * q)
    (hlink : ∀ L ∈ ch53_4, L.covers q p → False) : False :=
  pair_excluded ok53_4 (by simpa using hlo) (by rw [end53_4]; simpa using hhi) hlink

/-- `(53,5)`: 2 links, `[52/5, 53/4)`. -/
def ch53_5 : List Link :=
  [recLink Recs.r866  -- closed 52/5..25/2
  , recLink Recs.r867  -- closed 25/2..53/4
  ]

theorem ok53_5 : ChainOK (52, 5, false) ch53_5 = true := by decide
theorem end53_5 : finish (52, 5, false) ch53_5 = (53, 4, false) := by decide
theorem excluded_53_5 {q p : Int} (hlo : 52 * q ≤ p * 5) (hhi : p * 4 < 53 * q)
    (hlink : ∀ L ∈ ch53_5, L.covers q p → False) : False :=
  pair_excluded ok53_5 (by simpa using hlo) (by rw [end53_5]; simpa using hhi) hlink

/-- `(54,3)`: 3 links, `[53/3, 27)`. -/
def ch54_3 : List Link :=
  [recLink Recs.r1195  -- closed 53/3..41/2
  , recLink Recs.r1196  -- closed 41/2..71/3
  , recLink Recs.r1197  -- closed 71/3..27
  ]

theorem ok54_3 : ChainOK (53, 3, false) ch54_3 = true := by decide
theorem end54_3 : finish (53, 3, false) ch54_3 = (27, 1, false) := by decide
theorem excluded_54_3 {q p : Int} (hlo : 53 * q ≤ p * 3) (hhi : p * 1 < 27 * q)
    (hlink : ∀ L ∈ ch54_3, L.covers q p → False) : False :=
  pair_excluded ok54_3 (by simpa using hlo) (by rw [end54_3]; simpa using hhi) hlink

/-- `(54,4)`: 6 links, `[53/4, 18)`. -/
def ch54_4 : List Link :=
  [recLink Recs.r213  -- closed 53/4..43/3
  , recLink Recs.r214  -- closed 43/3..15
  , recLink Recs.r215  -- closed 15..31/2
  , recLink Recs.r216  -- closed 31/2..16
  , recLink Recs.r217  -- closed 16..17
  , recLink Recs.r218  -- closed 17..18
  ]

theorem ok54_4 : ChainOK (53, 4, false) ch54_4 = true := by decide
theorem end54_4 : finish (53, 4, false) ch54_4 = (18, 1, false) := by decide
theorem excluded_54_4 {q p : Int} (hlo : 53 * q ≤ p * 4) (hhi : p * 1 < 18 * q)
    (hlink : ∀ L ∈ ch54_4, L.covers q p → False) : False :=
  pair_excluded ok54_4 (by simpa using hlo) (by rw [end54_4]; simpa using hhi) hlink

/-- `(54,5)`: 2 links, `[53/5, 27/2)`. -/
def ch54_5 : List Link :=
  [recLink Recs.r868  -- closed 53/5..23/2
  , recLink Recs.r869  -- closed 23/2..27/2
  ]

theorem ok54_5 : ChainOK (53, 5, false) ch54_5 = true := by decide
theorem end54_5 : finish (53, 5, false) ch54_5 = (27, 2, false) := by decide
theorem excluded_54_5 {q p : Int} (hlo : 53 * q ≤ p * 5) (hhi : p * 2 < 27 * q)
    (hlink : ∀ L ∈ ch54_5, L.covers q p → False) : False :=
  pair_excluded ok54_5 (by simpa using hlo) (by rw [end54_5]; simpa using hhi) hlink

/-- `(55,3)`: 3 links, `[18, 55/2)`. -/
def ch55_3 : List Link :=
  [recLink Recs.r1198  -- closed 18..41/2
  , recLink Recs.r1199  -- closed 41/2..71/3
  , recLink Recs.r1200  -- closed 71/3..55/2
  ]

theorem ok55_3 : ChainOK (18, 1, false) ch55_3 = true := by decide
theorem end55_3 : finish (18, 1, false) ch55_3 = (55, 2, false) := by decide
theorem excluded_55_3 {q p : Int} (hlo : 18 * q ≤ p * 1) (hhi : p * 2 < 55 * q)
    (hlink : ∀ L ∈ ch55_3, L.covers q p → False) : False :=
  pair_excluded ok55_3 (by simpa using hlo) (by rw [end55_3]; simpa using hhi) hlink

/-- `(55,4)`: 7 links, `[27/2, 55/3)`. -/
def ch55_4 : List Link :=
  [recLink Recs.r219  -- closed 27/2..29/2
  , recLink Recs.r220  -- closed 29/2..15
  , recLink Recs.r221  -- closed 15..31/2
  , recLink Recs.r222  -- closed 31/2..16
  , recLink Recs.r223  -- closed 16..17
  , recLink Recs.r224  -- closed 17..18
  , recLink Recs.r225  -- closed 18..55/3
  ]

theorem ok55_4 : ChainOK (27, 2, false) ch55_4 = true := by decide
theorem end55_4 : finish (27, 2, false) ch55_4 = (55, 3, false) := by decide
theorem excluded_55_4 {q p : Int} (hlo : 27 * q ≤ p * 2) (hhi : p * 3 < 55 * q)
    (hlink : ∀ L ∈ ch55_4, L.covers q p → False) : False :=
  pair_excluded ok55_4 (by simpa using hlo) (by rw [end55_4]; simpa using hhi) hlink

/-- `(55,5)`: 2 links, `[54/5, 55/4)`. -/
def ch55_5 : List Link :=
  [recLink Recs.r870  -- closed 54/5..49/4
  , recLink Recs.r871  -- closed 49/4..55/4
  ]

theorem ok55_5 : ChainOK (54, 5, false) ch55_5 = true := by decide
theorem end55_5 : finish (54, 5, false) ch55_5 = (55, 4, false) := by decide
theorem excluded_55_5 {q p : Int} (hlo : 54 * q ≤ p * 5) (hhi : p * 4 < 55 * q)
    (hlink : ∀ L ∈ ch55_5, L.covers q p → False) : False :=
  pair_excluded ok55_5 (by simpa using hlo) (by rw [end55_5]; simpa using hhi) hlink

/-- `(56,3)`: 3 links, `[55/3, 28)`. -/
def ch56_3 : List Link :=
  [recLink Recs.r1201  -- closed 55/3..64/3
  , recLink Recs.r1202  -- closed 64/3..25
  , recLink Recs.r1203  -- closed 25..28
  ]

theorem ok56_3 : ChainOK (55, 3, false) ch56_3 = true := by decide
theorem end56_3 : finish (55, 3, false) ch56_3 = (28, 1, false) := by decide
theorem excluded_56_3 {q p : Int} (hlo : 55 * q ≤ p * 3) (hhi : p * 1 < 28 * q)
    (hlink : ∀ L ∈ ch56_3, L.covers q p → False) : False :=
  pair_excluded ok56_3 (by simpa using hlo) (by rw [end56_3]; simpa using hhi) hlink

/-- `(56,4)`: 8 links, `[55/4, 56/3)`. -/
def ch56_4 : List Link :=
  [recLink Recs.r226  -- closed 55/4..15
  , recLink Recs.r227  -- closed 15..31/2
  , recLink Recs.r228  -- closed 31/2..16
  , recLink Recs.r229  -- closed 16..33/2
  , recLink Recs.r230  -- closed 33/2..67/4
  , recLink Recs.r231  -- closed 67/4..17
  , recLink Recs.r232  -- closed 17..18
  , recLink Recs.r233  -- closed 18..56/3
  ]

theorem ok56_4 : ChainOK (55, 4, false) ch56_4 = true := by decide
theorem end56_4 : finish (55, 4, false) ch56_4 = (56, 3, false) := by decide
theorem excluded_56_4 {q p : Int} (hlo : 55 * q ≤ p * 4) (hhi : p * 3 < 56 * q)
    (hlink : ∀ L ∈ ch56_4, L.covers q p → False) : False :=
  pair_excluded ok56_4 (by simpa using hlo) (by rw [end56_4]; simpa using hhi) hlink

/-- `(56,5)`: 2 links, `[11, 14)`. -/
def ch56_5 : List Link :=
  [recLink Recs.r872  -- closed 11..13
  , recLink Recs.r873  -- closed 13..14
  ]

theorem ok56_5 : ChainOK (11, 1, false) ch56_5 = true := by decide
theorem end56_5 : finish (11, 1, false) ch56_5 = (14, 1, false) := by decide
theorem excluded_56_5 {q p : Int} (hlo : 11 * q ≤ p * 1) (hhi : p * 1 < 14 * q)
    (hlink : ∀ L ∈ ch56_5, L.covers q p → False) : False :=
  pair_excluded ok56_5 (by simpa using hlo) (by rw [end56_5]; simpa using hhi) hlink

/-- `(57,3)`: 3 links, `[56/3, 57/2)`. -/
def ch57_3 : List Link :=
  [recLink Recs.r1204  -- closed 56/3..65/3
  , recLink Recs.r1205  -- closed 65/3..25
  , recLink Recs.r1206  -- closed 25..57/2
  ]

theorem ok57_3 : ChainOK (56, 3, false) ch57_3 = true := by decide
theorem end57_3 : finish (56, 3, false) ch57_3 = (57, 2, false) := by decide
theorem excluded_57_3 {q p : Int} (hlo : 56 * q ≤ p * 3) (hhi : p * 2 < 57 * q)
    (hlink : ∀ L ∈ ch57_3, L.covers q p → False) : False :=
  pair_excluded ok57_3 (by simpa using hlo) (by rw [end57_3]; simpa using hhi) hlink

/-- `(57,4)`: 6 links, `[14, 19)`. -/
def ch57_4 : List Link :=
  [recLink Recs.r234  -- closed 14..15
  , recLink Recs.r235  -- closed 15..16
  , recLink Recs.r236  -- closed 16..33/2
  , recLink Recs.r237  -- closed 33/2..17
  , recLink Recs.r238  -- closed 17..18
  , recLink Recs.r239  -- closed 18..19
  ]

theorem ok57_4 : ChainOK (14, 1, false) ch57_4 = true := by decide
theorem end57_4 : finish (14, 1, false) ch57_4 = (19, 1, false) := by decide
theorem excluded_57_4 {q p : Int} (hlo : 14 * q ≤ p * 1) (hhi : p * 1 < 19 * q)
    (hlink : ∀ L ∈ ch57_4, L.covers q p → False) : False :=
  pair_excluded ok57_4 (by simpa using hlo) (by rw [end57_4]; simpa using hhi) hlink

/-- `(58,3)`: 3 links, `[19, 29)`. -/
def ch58_3 : List Link :=
  [recLink Recs.r1207  -- closed 19..22
  , recLink Recs.r1208  -- closed 22..25
  , recLink Recs.r1209  -- closed 25..29
  ]

theorem ok58_3 : ChainOK (19, 1, false) ch58_3 = true := by decide
theorem end58_3 : finish (19, 1, false) ch58_3 = (29, 1, false) := by decide
theorem excluded_58_3 {q p : Int} (hlo : 19 * q ≤ p * 1) (hhi : p * 1 < 29 * q)
    (hlink : ∀ L ∈ ch58_3, L.covers q p → False) : False :=
  pair_excluded ok58_3 (by simpa using hlo) (by rw [end58_3]; simpa using hhi) hlink

/-- `(58,4)`: 6 links, `[57/4, 58/3)`. -/
def ch58_4 : List Link :=
  [recLink Recs.r240  -- closed 57/4..31/2
  , recLink Recs.r241  -- closed 31/2..16
  , recLink Recs.r242  -- closed 16..33/2
  , recLink Recs.r243  -- closed 33/2..17
  , recLink Recs.r244  -- closed 17..18
  , recLink Recs.r245  -- closed 18..58/3
  ]

theorem ok58_4 : ChainOK (57, 4, false) ch58_4 = true := by decide
theorem end58_4 : finish (57, 4, false) ch58_4 = (58, 3, false) := by decide
theorem excluded_58_4 {q p : Int} (hlo : 57 * q ≤ p * 4) (hhi : p * 3 < 58 * q)
    (hlink : ∀ L ∈ ch58_4, L.covers q p → False) : False :=
  pair_excluded ok58_4 (by simpa using hlo) (by rw [end58_4]; simpa using hhi) hlink

/-- `(59,3)`: 3 links, `[58/3, 59/2)`. -/
def ch59_3 : List Link :=
  [recLink Recs.r1210  -- closed 58/3..45/2
  , recLink Recs.r1211  -- closed 45/2..26
  , recLink Recs.r1212  -- closed 26..59/2
  ]

theorem ok59_3 : ChainOK (58, 3, false) ch59_3 = true := by decide
theorem end59_3 : finish (58, 3, false) ch59_3 = (59, 2, false) := by decide
theorem excluded_59_3 {q p : Int} (hlo : 58 * q ≤ p * 3) (hhi : p * 2 < 59 * q)
    (hlink : ∀ L ∈ ch59_3, L.covers q p → False) : False :=
  pair_excluded ok59_3 (by simpa using hlo) (by rw [end59_3]; simpa using hhi) hlink

/-- `(59,4)`: 8 links, `[29/2, 59/3)`. -/
def ch59_4 : List Link :=
  [recLink Recs.r246  -- closed 29/2..47/3
  , recLink Recs.r247  -- closed 47/3..33/2
  , recLink Recs.r248  -- closed 33/2..17
  , recLink Recs.r249  -- closed 17..35/2
  , recLink Recs.r250  -- closed 35/2..71/4
  , recLink Recs.r251  -- closed 71/4..18
  , recLink Recs.r252  -- closed 18..19
  , recLink Recs.r253  -- closed 19..59/3
  ]

theorem ok59_4 : ChainOK (29, 2, false) ch59_4 = true := by decide
theorem end59_4 : finish (29, 2, false) ch59_4 = (59, 3, false) := by decide
theorem excluded_59_4 {q p : Int} (hlo : 29 * q ≤ p * 2) (hhi : p * 3 < 59 * q)
    (hlink : ∀ L ∈ ch59_4, L.covers q p → False) : False :=
  pair_excluded ok59_4 (by simpa using hlo) (by rw [end59_4]; simpa using hhi) hlink

/-- `(60,3)`: 3 links, `[59/3, 30)`. -/
def ch60_3 : List Link :=
  [recLink Recs.r1213  -- closed 59/3..23
  , recLink Recs.r1214  -- closed 23..79/3
  , recLink Recs.r1215  -- closed 79/3..30
  ]

theorem ok60_3 : ChainOK (59, 3, false) ch60_3 = true := by decide
theorem end60_3 : finish (59, 3, false) ch60_3 = (30, 1, false) := by decide
theorem excluded_60_3 {q p : Int} (hlo : 59 * q ≤ p * 3) (hhi : p * 1 < 30 * q)
    (hlink : ∀ L ∈ ch60_3, L.covers q p → False) : False :=
  pair_excluded ok60_3 (by simpa using hlo) (by rw [end60_3]; simpa using hhi) hlink

/-- `(60,4)`: 6 links, `[59/4, 20)`. -/
def ch60_4 : List Link :=
  [recLink Recs.r254  -- closed 59/4..16
  , recLink Recs.r255  -- closed 16..17
  , recLink Recs.r256  -- closed 17..35/2
  , recLink Recs.r257  -- closed 35/2..18
  , recLink Recs.r258  -- closed 18..19
  , recLink Recs.r259  -- closed 19..20
  ]

theorem ok60_4 : ChainOK (59, 4, false) ch60_4 = true := by decide
theorem end60_4 : finish (59, 4, false) ch60_4 = (20, 1, false) := by decide
theorem excluded_60_4 {q p : Int} (hlo : 59 * q ≤ p * 4) (hhi : p * 1 < 20 * q)
    (hlink : ∀ L ∈ ch60_4, L.covers q p → False) : False :=
  pair_excluded ok60_4 (by simpa using hlo) (by rw [end60_4]; simpa using hhi) hlink

/-- `(60,5)`: 2 links, `[59/5, 15)`. -/
def ch60_5 : List Link :=
  [recLink Recs.r874  -- closed 59/5..27/2
  , recLink Recs.r875  -- closed 27/2..15
  ]

theorem ok60_5 : ChainOK (59, 5, false) ch60_5 = true := by decide
theorem end60_5 : finish (59, 5, false) ch60_5 = (15, 1, false) := by decide
theorem excluded_60_5 {q p : Int} (hlo : 59 * q ≤ p * 5) (hhi : p * 1 < 15 * q)
    (hlink : ∀ L ∈ ch60_5, L.covers q p → False) : False :=
  pair_excluded ok60_5 (by simpa using hlo) (by rw [end60_5]; simpa using hhi) hlink

/-- `(61,3)`: 3 links, `[20, 61/2)`. -/
def ch61_3 : List Link :=
  [recLink Recs.r1216  -- closed 20..23
  , recLink Recs.r1217  -- closed 23..79/3
  , recLink Recs.r1218  -- closed 79/3..61/2
  ]

theorem ok61_3 : ChainOK (20, 1, false) ch61_3 = true := by decide
theorem end61_3 : finish (20, 1, false) ch61_3 = (61, 2, false) := by decide
theorem excluded_61_3 {q p : Int} (hlo : 20 * q ≤ p * 1) (hhi : p * 2 < 61 * q)
    (hlink : ∀ L ∈ ch61_3, L.covers q p → False) : False :=
  pair_excluded ok61_3 (by simpa using hlo) (by rw [end61_3]; simpa using hhi) hlink

/-- `(61,4)`: 6 links, `[15, 61/3)`. -/
def ch61_4 : List Link :=
  [recLink Recs.r260  -- closed 15..65/4
  , recLink Recs.r261  -- closed 65/4..17
  , recLink Recs.r262  -- closed 17..35/2
  , recLink Recs.r263  -- closed 35/2..18
  , recLink Recs.r264  -- closed 18..19
  , recLink Recs.r265  -- closed 19..61/3
  ]

theorem ok61_4 : ChainOK (15, 1, false) ch61_4 = true := by decide
theorem end61_4 : finish (15, 1, false) ch61_4 = (61, 3, false) := by decide
theorem excluded_61_4 {q p : Int} (hlo : 15 * q ≤ p * 1) (hhi : p * 3 < 61 * q)
    (hlink : ∀ L ∈ ch61_4, L.covers q p → False) : False :=
  pair_excluded ok61_4 (by simpa using hlo) (by rw [end61_4]; simpa using hhi) hlink

/-- `(62,3)`: 3 links, `[61/3, 31)`. -/
def ch62_3 : List Link :=
  [recLink Recs.r1219  -- closed 61/3..24
  , recLink Recs.r1220  -- closed 24..83/3
  , recLink Recs.r1221  -- closed 83/3..31
  ]

theorem ok62_3 : ChainOK (61, 3, false) ch62_3 = true := by decide
theorem end62_3 : finish (61, 3, false) ch62_3 = (31, 1, false) := by decide
theorem excluded_62_3 {q p : Int} (hlo : 61 * q ≤ p * 3) (hhi : p * 1 < 31 * q)
    (hlink : ∀ L ∈ ch62_3, L.covers q p → False) : False :=
  pair_excluded ok62_3 (by simpa using hlo) (by rw [end62_3]; simpa using hhi) hlink

/-- `(62,4)`: 8 links, `[61/4, 62/3)`. -/
def ch62_4 : List Link :=
  [recLink Recs.r266  -- closed 61/4..33/2
  , recLink Recs.r267  -- closed 33/2..69/4
  , recLink Recs.r268  -- closed 69/4..18
  , recLink Recs.r269  -- closed 18..37/2
  , recLink Recs.r270  -- closed 37/2..75/4
  , recLink Recs.r271  -- closed 75/4..19
  , recLink Recs.r272  -- closed 19..61/3
  , recLink Recs.r273  -- closed 61/3..62/3
  ]

theorem ok62_4 : ChainOK (61, 4, false) ch62_4 = true := by decide
theorem end62_4 : finish (61, 4, false) ch62_4 = (62, 3, false) := by decide
theorem excluded_62_4 {q p : Int} (hlo : 61 * q ≤ p * 4) (hhi : p * 3 < 62 * q)
    (hlink : ∀ L ∈ ch62_4, L.covers q p → False) : False :=
  pair_excluded ok62_4 (by simpa using hlo) (by rw [end62_4]; simpa using hhi) hlink

/-- `(63,3)`: 3 links, `[62/3, 63/2)`. -/
def ch63_3 : List Link :=
  [recLink Recs.r1222  -- closed 62/3..24
  , recLink Recs.r1223  -- closed 24..55/2
  , recLink Recs.r1224  -- closed 55/2..63/2
  ]

theorem ok63_3 : ChainOK (62, 3, false) ch63_3 = true := by decide
theorem end63_3 : finish (62, 3, false) ch63_3 = (63, 2, false) := by decide
theorem excluded_63_3 {q p : Int} (hlo : 62 * q ≤ p * 3) (hhi : p * 2 < 63 * q)
    (hlink : ∀ L ∈ ch63_3, L.covers q p → False) : False :=
  pair_excluded ok63_3 (by simpa using hlo) (by rw [end63_3]; simpa using hhi) hlink

/-- `(63,4)`: 7 links, `[31/2, 21)`. -/
def ch63_4 : List Link :=
  [recLink Recs.r274  -- closed 31/2..67/4
  , recLink Recs.r275  -- closed 67/4..53/3
  , recLink Recs.r276  -- closed 53/3..55/3
  , recLink Recs.r277  -- closed 55/3..56/3
  , recLink Recs.r278  -- closed 56/3..19
  , recLink Recs.r279  -- closed 19..20
  , recLink Recs.r280  -- closed 20..21
  ]

theorem ok63_4 : ChainOK (31, 2, false) ch63_4 = true := by decide
theorem end63_4 : finish (31, 2, false) ch63_4 = (21, 1, false) := by decide
theorem excluded_63_4 {q p : Int} (hlo : 31 * q ≤ p * 2) (hhi : p * 1 < 21 * q)
    (hlink : ∀ L ∈ ch63_4, L.covers q p → False) : False :=
  pair_excluded ok63_4 (by simpa using hlo) (by rw [end63_4]; simpa using hhi) hlink

/-- `(64,3)`: 3 links, `[21, 32)`. -/
def ch64_3 : List Link :=
  [recLink Recs.r1225  -- closed 21..97/4
  , recLink Recs.r1226  -- closed 97/4..57/2
  , recLink Recs.r1227  -- closed 57/2..32
  ]

theorem ok64_3 : ChainOK (21, 1, false) ch64_3 = true := by decide
theorem end64_3 : finish (21, 1, false) ch64_3 = (32, 1, false) := by decide
theorem excluded_64_3 {q p : Int} (hlo : 21 * q ≤ p * 1) (hhi : p * 1 < 32 * q)
    (hlink : ∀ L ∈ ch64_3, L.covers q p → False) : False :=
  pair_excluded ok64_3 (by simpa using hlo) (by rw [end64_3]; simpa using hhi) hlink

/-- `(64,4)`: 6 links, `[63/4, 64/3)`. -/
def ch64_4 : List Link :=
  [recLink Recs.r281  -- closed 63/4..69/4
  , recLink Recs.r282  -- closed 69/4..18
  , recLink Recs.r283  -- closed 18..37/2
  , recLink Recs.r284  -- closed 37/2..19
  , recLink Recs.r285  -- closed 19..20
  , recLink Recs.r286  -- closed 20..64/3
  ]

theorem ok64_4 : ChainOK (63, 4, false) ch64_4 = true := by decide
theorem end64_4 : finish (63, 4, false) ch64_4 = (64, 3, false) := by decide
theorem excluded_64_4 {q p : Int} (hlo : 63 * q ≤ p * 4) (hhi : p * 3 < 64 * q)
    (hlink : ∀ L ∈ ch64_4, L.covers q p → False) : False :=
  pair_excluded ok64_4 (by simpa using hlo) (by rw [end64_4]; simpa using hhi) hlink

/-- `(65,3)`: 3 links, `[64/3, 65/2)`. -/
def ch65_3 : List Link :=
  [recLink Recs.r1228  -- closed 64/3..25
  , recLink Recs.r1229  -- closed 25..29
  , recLink Recs.r1230  -- closed 29..65/2
  ]

theorem ok65_3 : ChainOK (64, 3, false) ch65_3 = true := by decide
theorem end65_3 : finish (64, 3, false) ch65_3 = (65, 2, false) := by decide
theorem excluded_65_3 {q p : Int} (hlo : 64 * q ≤ p * 3) (hhi : p * 2 < 65 * q)
    (hlink : ∀ L ∈ ch65_3, L.covers q p → False) : False :=
  pair_excluded ok65_3 (by simpa using hlo) (by rw [end65_3]; simpa using hhi) hlink

/-- `(65,4)`: 8 links, `[16, 65/3)`. -/
def ch65_4 : List Link :=
  [recLink Recs.r287  -- closed 16..52/3
  , recLink Recs.r288  -- closed 52/3..73/4
  , recLink Recs.r289  -- closed 73/4..19
  , recLink Recs.r290  -- closed 19..39/2
  , recLink Recs.r291  -- closed 39/2..79/4
  , recLink Recs.r292  -- closed 79/4..20
  , recLink Recs.r293  -- closed 20..43/2
  , recLink Recs.r294  -- closed 43/2..65/3
  ]

theorem ok65_4 : ChainOK (16, 1, false) ch65_4 = true := by decide
theorem end65_4 : finish (16, 1, false) ch65_4 = (65, 3, false) := by decide
theorem excluded_65_4 {q p : Int} (hlo : 16 * q ≤ p * 1) (hhi : p * 3 < 65 * q)
    (hlink : ∀ L ∈ ch65_4, L.covers q p → False) : False :=
  pair_excluded ok65_4 (by simpa using hlo) (by rw [end65_4]; simpa using hhi) hlink

/-- `(66,3)`: 3 links, `[65/3, 33)`. -/
def ch66_3 : List Link :=
  [recLink Recs.r1231  -- closed 65/3..76/3
  , recLink Recs.r1232  -- closed 76/3..30
  , recLink Recs.r1233  -- closed 30..33
  ]

theorem ok66_3 : ChainOK (65, 3, false) ch66_3 = true := by decide
theorem end66_3 : finish (65, 3, false) ch66_3 = (33, 1, false) := by decide
theorem excluded_66_3 {q p : Int} (hlo : 65 * q ≤ p * 3) (hhi : p * 1 < 33 * q)
    (hlink : ∀ L ∈ ch66_3, L.covers q p → False) : False :=
  pair_excluded ok66_3 (by simpa using hlo) (by rw [end66_3]; simpa using hhi) hlink

/-- `(66,4)`: 7 links, `[65/4, 22)`. -/
def ch66_4 : List Link :=
  [recLink Recs.r295  -- closed 65/4..53/3
  , recLink Recs.r296  -- closed 53/3..56/3
  , recLink Recs.r297  -- closed 56/3..58/3
  , recLink Recs.r298  -- closed 58/3..59/3
  , recLink Recs.r299  -- closed 59/3..20
  , recLink Recs.r300  -- closed 20..64/3
  , recLink Recs.r301  -- closed 64/3..22
  ]

theorem ok66_4 : ChainOK (65, 4, false) ch66_4 = true := by decide
theorem end66_4 : finish (65, 4, false) ch66_4 = (22, 1, false) := by decide
theorem excluded_66_4 {q p : Int} (hlo : 65 * q ≤ p * 4) (hhi : p * 1 < 22 * q)
    (hlink : ∀ L ∈ ch66_4, L.covers q p → False) : False :=
  pair_excluded ok66_4 (by simpa using hlo) (by rw [end66_4]; simpa using hhi) hlink

/-- `(67,3)`: 3 links, `[22, 67/2)`. -/
def ch67_3 : List Link :=
  [recLink Recs.r1234  -- closed 22..51/2
  , recLink Recs.r1235  -- closed 51/2..30
  , recLink Recs.r1236  -- closed 30..67/2
  ]

theorem ok67_3 : ChainOK (22, 1, false) ch67_3 = true := by decide
theorem end67_3 : finish (22, 1, false) ch67_3 = (67, 2, false) := by decide
theorem excluded_67_3 {q p : Int} (hlo : 22 * q ≤ p * 1) (hhi : p * 2 < 67 * q)
    (hlink : ∀ L ∈ ch67_3, L.covers q p → False) : False :=
  pair_excluded ok67_3 (by simpa using hlo) (by rw [end67_3]; simpa using hhi) hlink

/-- `(67,4)`: 6 links, `[33/2, 67/3)`. -/
def ch67_4 : List Link :=
  [recLink Recs.r302  -- closed 33/2..18
  , recLink Recs.r303  -- closed 18..19
  , recLink Recs.r304  -- closed 19..39/2
  , recLink Recs.r305  -- closed 39/2..20
  , recLink Recs.r306  -- closed 20..21
  , recLink Recs.r307  -- closed 21..67/3
  ]

theorem ok67_4 : ChainOK (33, 2, false) ch67_4 = true := by decide
theorem end67_4 : finish (33, 2, false) ch67_4 = (67, 3, false) := by decide
theorem excluded_67_4 {q p : Int} (hlo : 33 * q ≤ p * 2) (hhi : p * 3 < 67 * q)
    (hlink : ∀ L ∈ ch67_4, L.covers q p → False) : False :=
  pair_excluded ok67_4 (by simpa using hlo) (by rw [end67_4]; simpa using hhi) hlink

/-- `(68,3)`: 3 links, `[67/3, 34)`. -/
def ch68_3 : List Link :=
  [recLink Recs.r1237  -- closed 67/3..105/4
  , recLink Recs.r1238  -- closed 105/4..31
  , recLink Recs.r1239  -- closed 31..34
  ]

theorem ok68_3 : ChainOK (67, 3, false) ch68_3 = true := by decide
theorem end68_3 : finish (67, 3, false) ch68_3 = (34, 1, false) := by decide
theorem excluded_68_3 {q p : Int} (hlo : 67 * q ≤ p * 3) (hhi : p * 1 < 34 * q)
    (hlink : ∀ L ∈ ch68_3, L.covers q p → False) : False :=
  pair_excluded ok68_3 (by simpa using hlo) (by rw [end68_3]; simpa using hhi) hlink

/-- `(68,4)`: 7 links, `[67/4, 68/3)`. -/
def ch68_4 : List Link :=
  [recLink Recs.r308  -- closed 67/4..55/3
  , recLink Recs.r309  -- closed 55/3..77/4
  , recLink Recs.r310  -- closed 77/4..20
  , recLink Recs.r311  -- closed 20..41/2
  , recLink Recs.r312  -- closed 41/2..83/4
  , recLink Recs.r313  -- closed 83/4..21
  , recLink Recs.r314  -- closed 21..68/3
  ]

theorem ok68_4 : ChainOK (67, 4, false) ch68_4 = true := by decide
theorem end68_4 : finish (67, 4, false) ch68_4 = (68, 3, false) := by decide
theorem excluded_68_4 {q p : Int} (hlo : 67 * q ≤ p * 4) (hhi : p * 3 < 68 * q)
    (hlink : ∀ L ∈ ch68_4, L.covers q p → False) : False :=
  pair_excluded ok68_4 (by simpa using hlo) (by rw [end68_4]; simpa using hhi) hlink

/-- `(69,3)`: 3 links, `[68/3, 69/2)`. -/
def ch69_3 : List Link :=
  [recLink Recs.r1240  -- closed 68/3..53/2
  , recLink Recs.r1241  -- closed 53/2..31
  , recLink Recs.r1242  -- closed 31..69/2
  ]

theorem ok69_3 : ChainOK (68, 3, false) ch69_3 = true := by decide
theorem end69_3 : finish (68, 3, false) ch69_3 = (69, 2, false) := by decide
theorem excluded_69_3 {q p : Int} (hlo : 68 * q ≤ p * 3) (hhi : p * 2 < 69 * q)
    (hlink : ∀ L ∈ ch69_3, L.covers q p → False) : False :=
  pair_excluded ok69_3 (by simpa using hlo) (by rw [end69_3]; simpa using hhi) hlink

/-- `(69,4)`: 7 links, `[17, 23)`. -/
def ch69_4 : List Link :=
  [recLink Recs.r315  -- closed 17..37/2
  , recLink Recs.r316  -- closed 37/2..58/3
  , recLink Recs.r317  -- closed 58/3..20
  , recLink Recs.r318  -- closed 20..41/2
  , recLink Recs.r319  -- closed 41/2..21
  , recLink Recs.r320  -- closed 21..45/2
  , recLink Recs.r321  -- closed 45/2..23
  ]

theorem ok69_4 : ChainOK (17, 1, false) ch69_4 = true := by decide
theorem end69_4 : finish (17, 1, false) ch69_4 = (23, 1, false) := by decide
theorem excluded_69_4 {q p : Int} (hlo : 17 * q ≤ p * 1) (hhi : p * 1 < 23 * q)
    (hlink : ∀ L ∈ ch69_4, L.covers q p → False) : False :=
  pair_excluded ok69_4 (by simpa using hlo) (by rw [end69_4]; simpa using hhi) hlink

/-- `(70,3)`: 3 links, `[23, 35)`. -/
def ch70_3 : List Link :=
  [recLink Recs.r1243  -- closed 23..107/4
  , recLink Recs.r1244  -- closed 107/4..59/2
  , recLink Recs.r1245  -- closed 59/2..35
  ]

theorem ok70_3 : ChainOK (23, 1, false) ch70_3 = true := by decide
theorem end70_3 : finish (23, 1, false) ch70_3 = (35, 1, false) := by decide
theorem excluded_70_3 {q p : Int} (hlo : 23 * q ≤ p * 1) (hhi : p * 1 < 35 * q)
    (hlink : ∀ L ∈ ch70_3, L.covers q p → False) : False :=
  pair_excluded ok70_3 (by simpa using hlo) (by rw [end70_3]; simpa using hhi) hlink

/-- `(70,4)`: 6 links, `[69/4, 70/3)`. -/
def ch70_4 : List Link :=
  [recLink Recs.r322  -- closed 69/4..75/4
  , recLink Recs.r323  -- closed 75/4..79/4
  , recLink Recs.r324  -- closed 79/4..41/2
  , recLink Recs.r325  -- closed 41/2..21
  , recLink Recs.r326  -- closed 21..67/3
  , recLink Recs.r327  -- closed 67/3..70/3
  ]

theorem ok70_4 : ChainOK (69, 4, false) ch70_4 = true := by decide
theorem end70_4 : finish (69, 4, false) ch70_4 = (70, 3, false) := by decide
theorem excluded_70_4 {q p : Int} (hlo : 69 * q ≤ p * 4) (hhi : p * 3 < 70 * q)
    (hlink : ∀ L ∈ ch70_4, L.covers q p → False) : False :=
  pair_excluded ok70_4 (by simpa using hlo) (by rw [end70_4]; simpa using hhi) hlink

/-- `(71,3)`: 3 links, `[70/3, 71/2)`. -/
def ch71_3 : List Link :=
  [recLink Recs.r1246  -- closed 70/3..55/2
  , recLink Recs.r1247  -- closed 55/2..65/2
  , recLink Recs.r1248  -- closed 65/2..71/2
  ]

theorem ok71_3 : ChainOK (70, 3, false) ch71_3 = true := by decide
theorem end71_3 : finish (70, 3, false) ch71_3 = (71, 2, false) := by decide
theorem excluded_71_3 {q p : Int} (hlo : 70 * q ≤ p * 3) (hhi : p * 2 < 71 * q)
    (hlink : ∀ L ∈ ch71_3, L.covers q p → False) : False :=
  pair_excluded ok71_3 (by simpa using hlo) (by rw [end71_3]; simpa using hhi) hlink

/-- `(71,4)`: 8 links, `[35/2, 71/3)`. -/
def ch71_4 : List Link :=
  [recLink Recs.r328  -- closed 35/2..19
  , recLink Recs.r329  -- closed 19..20
  , recLink Recs.r330  -- closed 20..41/2
  , recLink Recs.r331  -- closed 41/2..21
  , recLink Recs.r332  -- closed 21..43/2
  , recLink Recs.r333  -- closed 43/2..87/4
  , recLink Recs.r334  -- closed 87/4..22
  , recLink Recs.r335  -- closed 22..71/3
  ]

theorem ok71_4 : ChainOK (35, 2, false) ch71_4 = true := by decide
theorem end71_4 : finish (35, 2, false) ch71_4 = (71, 3, false) := by decide
theorem excluded_71_4 {q p : Int} (hlo : 35 * q ≤ p * 2) (hhi : p * 3 < 71 * q)
    (hlink : ∀ L ∈ ch71_4, L.covers q p → False) : False :=
  pair_excluded ok71_4 (by simpa using hlo) (by rw [end71_4]; simpa using hhi) hlink

/-- `(72,3)`: 3 links, `[71/3, 36)`. -/
def ch72_3 : List Link :=
  [recLink Recs.r1249  -- closed 71/3..28
  , recLink Recs.r1250  -- closed 28..98/3
  , recLink Recs.r1251  -- closed 98/3..36
  ]

theorem ok72_3 : ChainOK (71, 3, false) ch72_3 = true := by decide
theorem end72_3 : finish (71, 3, false) ch72_3 = (36, 1, false) := by decide
theorem excluded_72_3 {q p : Int} (hlo : 71 * q ≤ p * 3) (hhi : p * 1 < 36 * q)
    (hlink : ∀ L ∈ ch72_3, L.covers q p → False) : False :=
  pair_excluded ok72_3 (by simpa using hlo) (by rw [end72_3]; simpa using hhi) hlink

/-- `(72,4)`: 7 links, `[71/4, 24)`. -/
def ch72_4 : List Link :=
  [recLink Recs.r336  -- closed 71/4..39/2
  , recLink Recs.r337  -- closed 39/2..61/3
  , recLink Recs.r338  -- closed 61/3..21
  , recLink Recs.r339  -- closed 21..43/2
  , recLink Recs.r340  -- closed 43/2..22
  , recLink Recs.r341  -- closed 22..71/3
  , recLink Recs.r342  -- closed 71/3..24
  ]

theorem ok72_4 : ChainOK (71, 4, false) ch72_4 = true := by decide
theorem end72_4 : finish (71, 4, false) ch72_4 = (24, 1, false) := by decide
theorem excluded_72_4 {q p : Int} (hlo : 71 * q ≤ p * 4) (hhi : p * 1 < 24 * q)
    (hlink : ∀ L ∈ ch72_4, L.covers q p → False) : False :=
  pair_excluded ok72_4 (by simpa using hlo) (by rw [end72_4]; simpa using hhi) hlink

/-- `(73,3)`: 3 links, `[24, 73/2)`. -/
def ch73_3 : List Link :=
  [recLink Recs.r1252  -- closed 24..28
  , recLink Recs.r1253  -- closed 28..65/2
  , recLink Recs.r1254  -- closed 65/2..73/2
  ]

theorem ok73_3 : ChainOK (24, 1, false) ch73_3 = true := by decide
theorem end73_3 : finish (24, 1, false) ch73_3 = (73, 2, false) := by decide
theorem excluded_73_3 {q p : Int} (hlo : 24 * q ≤ p * 1) (hhi : p * 2 < 73 * q)
    (hlink : ∀ L ∈ ch73_3, L.covers q p → False) : False :=
  pair_excluded ok73_3 (by simpa using hlo) (by rw [end73_3]; simpa using hhi) hlink

/-- `(73,4)`: 7 links, `[18, 73/3)`. -/
def ch73_4 : List Link :=
  [recLink Recs.r343  -- closed 18..39/2
  , recLink Recs.r344  -- closed 39/2..41/2
  , recLink Recs.r345  -- closed 41/2..21
  , recLink Recs.r346  -- closed 21..43/2
  , recLink Recs.r347  -- closed 43/2..22
  , recLink Recs.r348  -- closed 22..47/2
  , recLink Recs.r349  -- closed 47/2..73/3
  ]

theorem ok73_4 : ChainOK (18, 1, false) ch73_4 = true := by decide
theorem end73_4 : finish (18, 1, false) ch73_4 = (73, 3, false) := by decide
theorem excluded_73_4 {q p : Int} (hlo : 18 * q ≤ p * 1) (hhi : p * 3 < 73 * q)
    (hlink : ∀ L ∈ ch73_4, L.covers q p → False) : False :=
  pair_excluded ok73_4 (by simpa using hlo) (by rw [end73_4]; simpa using hhi) hlink

/-- `(74,3)`: 3 links, `[73/3, 37)`. -/
def ch74_3 : List Link :=
  [recLink Recs.r1255  -- closed 73/3..115/4
  , recLink Recs.r1256  -- closed 115/4..32
  , recLink Recs.r1257  -- closed 32..37
  ]

theorem ok74_3 : ChainOK (73, 3, false) ch74_3 = true := by decide
theorem end74_3 : finish (73, 3, false) ch74_3 = (37, 1, false) := by decide
theorem excluded_74_3 {q p : Int} (hlo : 73 * q ≤ p * 3) (hhi : p * 1 < 37 * q)
    (hlink : ∀ L ∈ ch74_3, L.covers q p → False) : False :=
  pair_excluded ok74_3 (by simpa using hlo) (by rw [end74_3]; simpa using hhi) hlink

/-- `(74,4)`: 8 links, `[73/4, 74/3)`. -/
def ch74_4 : List Link :=
  [recLink Recs.r350  -- closed 73/4..20
  , recLink Recs.r351  -- closed 20..21
  , recLink Recs.r352  -- closed 21..43/2
  , recLink Recs.r353  -- closed 43/2..22
  , recLink Recs.r354  -- closed 22..45/2
  , recLink Recs.r355  -- closed 45/2..91/4
  , recLink Recs.r356  -- closed 91/4..23
  , recLink Recs.r357  -- closed 23..74/3
  ]

theorem ok74_4 : ChainOK (73, 4, false) ch74_4 = true := by decide
theorem end74_4 : finish (73, 4, false) ch74_4 = (74, 3, false) := by decide
theorem excluded_74_4 {q p : Int} (hlo : 73 * q ≤ p * 4) (hhi : p * 3 < 74 * q)
    (hlink : ∀ L ∈ ch74_4, L.covers q p → False) : False :=
  pair_excluded ok74_4 (by simpa using hlo) (by rw [end74_4]; simpa using hhi) hlink

/-- `(75,3)`: 3 links, `[74/3, 75/2)`. -/
def ch75_3 : List Link :=
  [recLink Recs.r1258  -- closed 74/3..29
  , recLink Recs.r1259  -- closed 29..34
  , recLink Recs.r1260  -- closed 34..75/2
  ]

theorem ok75_3 : ChainOK (74, 3, false) ch75_3 = true := by decide
theorem end75_3 : finish (74, 3, false) ch75_3 = (75, 2, false) := by decide
theorem excluded_75_3 {q p : Int} (hlo : 74 * q ≤ p * 3) (hhi : p * 2 < 75 * q)
    (hlink : ∀ L ∈ ch75_3, L.covers q p → False) : False :=
  pair_excluded ok75_3 (by simpa using hlo) (by rw [end75_3]; simpa using hhi) hlink

/-- `(75,4)`: 6 links, `[37/2, 25)`. -/
def ch75_4 : List Link :=
  [recLink Recs.r358  -- closed 37/2..20
  , recLink Recs.r359  -- closed 20..21
  , recLink Recs.r360  -- closed 21..22
  , recLink Recs.r361  -- closed 22..45/2
  , recLink Recs.r362  -- closed 45/2..23
  , recLink Recs.r363  -- closed 23..25
  ]

theorem ok75_4 : ChainOK (37, 2, false) ch75_4 = true := by decide
theorem end75_4 : finish (37, 2, false) ch75_4 = (25, 1, false) := by decide
theorem excluded_75_4 {q p : Int} (hlo : 37 * q ≤ p * 2) (hhi : p * 1 < 25 * q)
    (hlink : ∀ L ∈ ch75_4, L.covers q p → False) : False :=
  pair_excluded ok75_4 (by simpa using hlo) (by rw [end75_4]; simpa using hhi) hlink

/-- `(76,3)`: 3 links, `[25, 38)`. -/
def ch76_3 : List Link :=
  [recLink Recs.r1261  -- closed 25..29
  , recLink Recs.r1262  -- closed 29..34
  , recLink Recs.r1263  -- closed 34..38
  ]

theorem ok76_3 : ChainOK (25, 1, false) ch76_3 = true := by decide
theorem end76_3 : finish (25, 1, false) ch76_3 = (38, 1, false) := by decide
theorem excluded_76_3 {q p : Int} (hlo : 25 * q ≤ p * 1) (hhi : p * 1 < 38 * q)
    (hlink : ∀ L ∈ ch76_3, L.covers q p → False) : False :=
  pair_excluded ok76_3 (by simpa using hlo) (by rw [end76_3]; simpa using hhi) hlink

/-- `(76,4)`: 7 links, `[75/4, 76/3)`. -/
def ch76_4 : List Link :=
  [recLink Recs.r364  -- closed 75/4..41/2
  , recLink Recs.r365  -- closed 41/2..43/2
  , recLink Recs.r366  -- closed 43/2..22
  , recLink Recs.r367  -- closed 22..45/2
  , recLink Recs.r368  -- closed 45/2..23
  , recLink Recs.r369  -- closed 23..74/3
  , recLink Recs.r370  -- closed 74/3..76/3
  ]

theorem ok76_4 : ChainOK (75, 4, false) ch76_4 = true := by decide
theorem end76_4 : finish (75, 4, false) ch76_4 = (76, 3, false) := by decide
theorem excluded_76_4 {q p : Int} (hlo : 75 * q ≤ p * 4) (hhi : p * 3 < 76 * q)
    (hlink : ∀ L ∈ ch76_4, L.covers q p → False) : False :=
  pair_excluded ok76_4 (by simpa using hlo) (by rw [end76_4]; simpa using hhi) hlink

/-- `(77,3)`: 3 links, `[76/3, 77/2)`. -/
def ch77_3 : List Link :=
  [recLink Recs.r1264  -- closed 76/3..30
  , recLink Recs.r1265  -- closed 30..35
  , recLink Recs.r1266  -- closed 35..77/2
  ]

theorem ok77_3 : ChainOK (76, 3, false) ch77_3 = true := by decide
theorem end77_3 : finish (76, 3, false) ch77_3 = (77, 2, false) := by decide
theorem excluded_77_3 {q p : Int} (hlo : 76 * q ≤ p * 3) (hhi : p * 2 < 77 * q)
    (hlink : ∀ L ∈ ch77_3, L.covers q p → False) : False :=
  pair_excluded ok77_3 (by simpa using hlo) (by rw [end77_3]; simpa using hhi) hlink

/-- `(77,4)`: 8 links, `[19, 77/3)`. -/
def ch77_4 : List Link :=
  [recLink Recs.r371  -- closed 19..62/3
  , recLink Recs.r372  -- closed 62/3..22
  , recLink Recs.r373  -- closed 22..45/2
  , recLink Recs.r374  -- closed 45/2..23
  , recLink Recs.r375  -- closed 23..47/2
  , recLink Recs.r376  -- closed 47/2..95/4
  , recLink Recs.r377  -- closed 95/4..24
  , recLink Recs.r378  -- closed 24..77/3
  ]

theorem ok77_4 : ChainOK (19, 1, false) ch77_4 = true := by decide
theorem end77_4 : finish (19, 1, false) ch77_4 = (77, 3, false) := by decide
theorem excluded_77_4 {q p : Int} (hlo : 19 * q ≤ p * 1) (hhi : p * 3 < 77 * q)
    (hlink : ∀ L ∈ ch77_4, L.covers q p → False) : False :=
  pair_excluded ok77_4 (by simpa using hlo) (by rw [end77_4]; simpa using hhi) hlink

/-- `(78,3)`: 3 links, `[77/3, 39)`. -/
def ch78_3 : List Link :=
  [recLink Recs.r1267  -- closed 77/3..121/4
  , recLink Recs.r1268  -- closed 121/4..36
  , recLink Recs.r1269  -- closed 36..39
  ]

theorem ok78_3 : ChainOK (77, 3, false) ch78_3 = true := by decide
theorem end78_3 : finish (77, 3, false) ch78_3 = (39, 1, false) := by decide
theorem excluded_78_3 {q p : Int} (hlo : 77 * q ≤ p * 3) (hhi : p * 1 < 39 * q)
    (hlink : ∀ L ∈ ch78_3, L.covers q p → False) : False :=
  pair_excluded ok78_3 (by simpa using hlo) (by rw [end78_3]; simpa using hhi) hlink

/-- `(78,4)`: 6 links, `[77/4, 26)`. -/
def ch78_4 : List Link :=
  [recLink Recs.r379  -- closed 77/4..21
  , recLink Recs.r380  -- closed 21..22
  , recLink Recs.r381  -- closed 22..23
  , recLink Recs.r382  -- closed 23..47/2
  , recLink Recs.r383  -- closed 47/2..24
  , recLink Recs.r384  -- closed 24..26
  ]

theorem ok78_4 : ChainOK (77, 4, false) ch78_4 = true := by decide
theorem end78_4 : finish (77, 4, false) ch78_4 = (26, 1, false) := by decide
theorem excluded_78_4 {q p : Int} (hlo : 77 * q ≤ p * 4) (hhi : p * 1 < 26 * q)
    (hlink : ∀ L ∈ ch78_4, L.covers q p → False) : False :=
  pair_excluded ok78_4 (by simpa using hlo) (by rw [end78_4]; simpa using hhi) hlink

/-- `(79,3)`: 3 links, `[26, 79/2)`. -/
def ch79_3 : List Link :=
  [recLink Recs.r1270  -- closed 26..61/2
  , recLink Recs.r1271  -- closed 61/2..36
  , recLink Recs.r1272  -- closed 36..79/2
  ]

theorem ok79_3 : ChainOK (26, 1, false) ch79_3 = true := by decide
theorem end79_3 : finish (26, 1, false) ch79_3 = (79, 2, false) := by decide
theorem excluded_79_3 {q p : Int} (hlo : 26 * q ≤ p * 1) (hhi : p * 2 < 79 * q)
    (hlink : ∀ L ∈ ch79_3, L.covers q p → False) : False :=
  pair_excluded ok79_3 (by simpa using hlo) (by rw [end79_3]; simpa using hhi) hlink

/-- `(79,4)`: 7 links, `[39/2, 79/3)`. -/
def ch79_4 : List Link :=
  [recLink Recs.r385  -- closed 39/2..85/4
  , recLink Recs.r386  -- closed 85/4..45/2
  , recLink Recs.r387  -- closed 45/2..23
  , recLink Recs.r388  -- closed 23..47/2
  , recLink Recs.r389  -- closed 47/2..24
  , recLink Recs.r390  -- closed 24..26
  , recLink Recs.r391  -- closed 26..79/3
  ]

theorem ok79_4 : ChainOK (39, 2, false) ch79_4 = true := by decide
theorem end79_4 : finish (39, 2, false) ch79_4 = (79, 3, false) := by decide
theorem excluded_79_4 {q p : Int} (hlo : 39 * q ≤ p * 2) (hhi : p * 3 < 79 * q)
    (hlink : ∀ L ∈ ch79_4, L.covers q p → False) : False :=
  pair_excluded ok79_4 (by simpa using hlo) (by rw [end79_4]; simpa using hhi) hlink

/-- `(80,3)`: 3 links, `[79/3, 40)`. -/
def ch80_3 : List Link :=
  [recLink Recs.r1273  -- closed 79/3..31
  , recLink Recs.r1274  -- closed 31..109/3
  , recLink Recs.r1275  -- closed 109/3..40
  ]

theorem ok80_3 : ChainOK (79, 3, false) ch80_3 = true := by decide
theorem end80_3 : finish (79, 3, false) ch80_3 = (40, 1, false) := by decide
theorem excluded_80_3 {q p : Int} (hlo : 79 * q ≤ p * 3) (hhi : p * 1 < 40 * q)
    (hlink : ∀ L ∈ ch80_3, L.covers q p → False) : False :=
  pair_excluded ok80_3 (by simpa using hlo) (by rw [end80_3]; simpa using hhi) hlink

/-- `(80,4)`: 8 links, `[79/4, 80/3)`. -/
def ch80_4 : List Link :=
  [recLink Recs.r392  -- closed 79/4..65/3
  , recLink Recs.r393  -- closed 65/3..23
  , recLink Recs.r394  -- closed 23..47/2
  , recLink Recs.r395  -- closed 47/2..24
  , recLink Recs.r396  -- closed 24..49/2
  , recLink Recs.r397  -- closed 49/2..99/4
  , recLink Recs.r398  -- closed 99/4..25
  , recLink Recs.r399  -- closed 25..80/3
  ]

theorem ok80_4 : ChainOK (79, 4, false) ch80_4 = true := by decide
theorem end80_4 : finish (79, 4, false) ch80_4 = (80, 3, false) := by decide
theorem excluded_80_4 {q p : Int} (hlo : 79 * q ≤ p * 4) (hhi : p * 3 < 80 * q)
    (hlink : ∀ L ∈ ch80_4, L.covers q p → False) : False :=
  pair_excluded ok80_4 (by simpa using hlo) (by rw [end80_4]; simpa using hhi) hlink

/-- `(81,3)`: 3 links, `[80/3, 81/2)`. -/
def ch81_3 : List Link :=
  [recLink Recs.r1276  -- closed 80/3..63/2
  , recLink Recs.r1277  -- closed 63/2..75/2
  , recLink Recs.r1278  -- closed 75/2..81/2
  ]

theorem ok81_3 : ChainOK (80, 3, false) ch81_3 = true := by decide
theorem end81_3 : finish (80, 3, false) ch81_3 = (81, 2, false) := by decide
theorem excluded_81_3 {q p : Int} (hlo : 80 * q ≤ p * 3) (hhi : p * 2 < 81 * q)
    (hlink : ∀ L ∈ ch81_3, L.covers q p → False) : False :=
  pair_excluded ok81_3 (by simpa using hlo) (by rw [end81_3]; simpa using hhi) hlink

/-- `(81,4)`: 6 links, `[20, 27)`. -/
def ch81_4 : List Link :=
  [recLink Recs.r400  -- closed 20..87/4
  , recLink Recs.r401  -- closed 87/4..23
  , recLink Recs.r402  -- closed 23..24
  , recLink Recs.r403  -- closed 24..49/2
  , recLink Recs.r404  -- closed 49/2..25
  , recLink Recs.r405  -- closed 25..27
  ]

theorem ok81_4 : ChainOK (20, 1, false) ch81_4 = true := by decide
theorem end81_4 : finish (20, 1, false) ch81_4 = (27, 1, false) := by decide
theorem excluded_81_4 {q p : Int} (hlo : 20 * q ≤ p * 1) (hhi : p * 1 < 27 * q)
    (hlink : ∀ L ∈ ch81_4, L.covers q p → False) : False :=
  pair_excluded ok81_4 (by simpa using hlo) (by rw [end81_4]; simpa using hhi) hlink

/-- `(82,3)`: 3 links, `[27, 41)`. -/
def ch82_3 : List Link :=
  [recLink Recs.r1279  -- closed 27..95/3
  , recLink Recs.r1280  -- closed 95/3..75/2
  , recLink Recs.r1281  -- closed 75/2..41
  ]

theorem ok82_3 : ChainOK (27, 1, false) ch82_3 = true := by decide
theorem end82_3 : finish (27, 1, false) ch82_3 = (41, 1, false) := by decide
theorem excluded_82_3 {q p : Int} (hlo : 27 * q ≤ p * 1) (hhi : p * 1 < 41 * q)
    (hlink : ∀ L ∈ ch82_3, L.covers q p → False) : False :=
  pair_excluded ok82_3 (by simpa using hlo) (by rw [end82_3]; simpa using hhi) hlink

/-- `(82,4)`: 7 links, `[81/4, 82/3)`. -/
def ch82_4 : List Link :=
  [recLink Recs.r406  -- closed 81/4..22
  , recLink Recs.r407  -- closed 22..23
  , recLink Recs.r408  -- closed 23..24
  , recLink Recs.r409  -- closed 24..49/2
  , recLink Recs.r410  -- closed 49/2..25
  , recLink Recs.r411  -- closed 25..27
  , recLink Recs.r412  -- closed 27..82/3
  ]

theorem ok82_4 : ChainOK (81, 4, false) ch82_4 = true := by decide
theorem end82_4 : finish (81, 4, false) ch82_4 = (82, 3, false) := by decide
theorem excluded_82_4 {q p : Int} (hlo : 81 * q ≤ p * 4) (hhi : p * 3 < 82 * q)
    (hlink : ∀ L ∈ ch82_4, L.covers q p → False) : False :=
  pair_excluded ok82_4 (by simpa using hlo) (by rw [end82_4]; simpa using hhi) hlink

/-- `(83,3)`: 3 links, `[82/3, 83/2)`. -/
def ch83_3 : List Link :=
  [recLink Recs.r1282  -- closed 82/3..65/2
  , recLink Recs.r1283  -- closed 65/2..39
  , recLink Recs.r1284  -- closed 39..83/2
  ]

theorem ok83_3 : ChainOK (82, 3, false) ch83_3 = true := by decide
theorem end83_3 : finish (82, 3, false) ch83_3 = (83, 2, false) := by decide
theorem excluded_83_3 {q p : Int} (hlo : 82 * q ≤ p * 3) (hhi : p * 2 < 83 * q)
    (hlink : ∀ L ∈ ch83_3, L.covers q p → False) : False :=
  pair_excluded ok83_3 (by simpa using hlo) (by rw [end83_3]; simpa using hhi) hlink

/-- `(83,4)`: 8 links, `[41/2, 83/3)`. -/
def ch83_4 : List Link :=
  [recLink Recs.r413  -- closed 41/2..67/3
  , recLink Recs.r414  -- closed 67/3..47/2
  , recLink Recs.r415  -- closed 47/2..97/4
  , recLink Recs.r416  -- closed 97/4..25
  , recLink Recs.r417  -- closed 25..51/2
  , recLink Recs.r418  -- closed 51/2..103/4
  , recLink Recs.r419  -- closed 103/4..26
  , recLink Recs.r420  -- closed 26..83/3
  ]

theorem ok83_4 : ChainOK (41, 2, false) ch83_4 = true := by decide
theorem end83_4 : finish (41, 2, false) ch83_4 = (83, 3, false) := by decide
theorem excluded_83_4 {q p : Int} (hlo : 41 * q ≤ p * 2) (hhi : p * 3 < 83 * q)
    (hlink : ∀ L ∈ ch83_4, L.covers q p → False) : False :=
  pair_excluded ok83_4 (by simpa using hlo) (by rw [end83_4]; simpa using hhi) hlink

/-- `(84,3)`: 3 links, `[83/3, 42)`. -/
def ch84_3 : List Link :=
  [recLink Recs.r1285  -- closed 83/3..131/4
  , recLink Recs.r1286  -- closed 131/4..109/3
  , recLink Recs.r1287  -- closed 109/3..42
  ]

theorem ok84_3 : ChainOK (83, 3, false) ch84_3 = true := by decide
theorem end84_3 : finish (83, 3, false) ch84_3 = (42, 1, false) := by decide
theorem excluded_84_3 {q p : Int} (hlo : 83 * q ≤ p * 3) (hhi : p * 1 < 42 * q)
    (hlink : ∀ L ∈ ch84_3, L.covers q p → False) : False :=
  pair_excluded ok84_3 (by simpa using hlo) (by rw [end84_3]; simpa using hhi) hlink

/-- `(84,4)`: 6 links, `[83/4, 28)`. -/
def ch84_4 : List Link :=
  [recLink Recs.r421  -- closed 83/4..91/4
  , recLink Recs.r422  -- closed 91/4..24
  , recLink Recs.r423  -- closed 24..25
  , recLink Recs.r424  -- closed 25..51/2
  , recLink Recs.r425  -- closed 51/2..26
  , recLink Recs.r426  -- closed 26..28
  ]

theorem ok84_4 : ChainOK (83, 4, false) ch84_4 = true := by decide
theorem end84_4 : finish (83, 4, false) ch84_4 = (28, 1, false) := by decide
theorem excluded_84_4 {q p : Int} (hlo : 83 * q ≤ p * 4) (hhi : p * 1 < 28 * q)
    (hlink : ∀ L ∈ ch84_4, L.covers q p → False) : False :=
  pair_excluded ok84_4 (by simpa using hlo) (by rw [end84_4]; simpa using hhi) hlink

/-- `(85,3)`: 3 links, `[28, 85/2)`. -/
def ch85_3 : List Link :=
  [recLink Recs.r1288  -- closed 28..33
  , recLink Recs.r1289  -- closed 33..39
  , recLink Recs.r1290  -- closed 39..85/2
  ]

theorem ok85_3 : ChainOK (28, 1, false) ch85_3 = true := by decide
theorem end85_3 : finish (28, 1, false) ch85_3 = (85, 2, false) := by decide
theorem excluded_85_3 {q p : Int} (hlo : 28 * q ≤ p * 1) (hhi : p * 2 < 85 * q)
    (hlink : ∀ L ∈ ch85_3, L.covers q p → False) : False :=
  pair_excluded ok85_3 (by simpa using hlo) (by rw [end85_3]; simpa using hhi) hlink

/-- `(85,4)`: 6 links, `[21, 85/3)`. -/
def ch85_4 : List Link :=
  [recLink Recs.r427  -- closed 21..23
  , recLink Recs.r428  -- closed 23..24
  , recLink Recs.r429  -- closed 24..25
  , recLink Recs.r430  -- closed 25..51/2
  , recLink Recs.r431  -- closed 51/2..26
  , recLink Recs.r432  -- closed 26..85/3
  ]

theorem ok85_4 : ChainOK (21, 1, false) ch85_4 = true := by decide
theorem end85_4 : finish (21, 1, false) ch85_4 = (85, 3, false) := by decide
theorem excluded_85_4 {q p : Int} (hlo : 21 * q ≤ p * 1) (hhi : p * 3 < 85 * q)
    (hlink : ∀ L ∈ ch85_4, L.covers q p → False) : False :=
  pair_excluded ok85_4 (by simpa using hlo) (by rw [end85_4]; simpa using hhi) hlink

/-- `(86,3)`: 3 links, `[85/3, 43)`. -/
def ch86_3 : List Link :=
  [recLink Recs.r1291  -- closed 85/3..101/3
  , recLink Recs.r1292  -- closed 101/3..40
  , recLink Recs.r1293  -- closed 40..43
  ]

theorem ok86_3 : ChainOK (85, 3, false) ch86_3 = true := by decide
theorem end86_3 : finish (85, 3, false) ch86_3 = (43, 1, false) := by decide
theorem excluded_86_3 {q p : Int} (hlo : 85 * q ≤ p * 3) (hhi : p * 1 < 43 * q)
    (hlink : ∀ L ∈ ch86_3, L.covers q p → False) : False :=
  pair_excluded ok86_3 (by simpa using hlo) (by rw [end86_3]; simpa using hhi) hlink

/-- `(86,4)`: 8 links, `[85/4, 86/3)`. -/
def ch86_4 : List Link :=
  [recLink Recs.r433  -- closed 85/4..93/4
  , recLink Recs.r434  -- closed 93/4..49/2
  , recLink Recs.r435  -- closed 49/2..101/4
  , recLink Recs.r436  -- closed 101/4..26
  , recLink Recs.r437  -- closed 26..53/2
  , recLink Recs.r438  -- closed 53/2..107/4
  , recLink Recs.r439  -- closed 107/4..27
  , recLink Recs.r440  -- closed 27..86/3
  ]

theorem ok86_4 : ChainOK (85, 4, false) ch86_4 = true := by decide
theorem end86_4 : finish (85, 4, false) ch86_4 = (86, 3, false) := by decide
theorem excluded_86_4 {q p : Int} (hlo : 85 * q ≤ p * 4) (hhi : p * 3 < 86 * q)
    (hlink : ∀ L ∈ ch86_4, L.covers q p → False) : False :=
  pair_excluded ok86_4 (by simpa using hlo) (by rw [end86_4]; simpa using hhi) hlink

/-- `(87,3)`: 3 links, `[86/3, 87/2)`. -/
def ch87_3 : List Link :=
  [recLink Recs.r1294  -- closed 86/3..34
  , recLink Recs.r1295  -- closed 34..40
  , recLink Recs.r1296  -- closed 40..87/2
  ]

theorem ok87_3 : ChainOK (86, 3, false) ch87_3 = true := by decide
theorem end87_3 : finish (86, 3, false) ch87_3 = (87, 2, false) := by decide
theorem excluded_87_3 {q p : Int} (hlo : 86 * q ≤ p * 3) (hhi : p * 2 < 87 * q)
    (hlink : ∀ L ∈ ch87_3, L.covers q p → False) : False :=
  pair_excluded ok87_3 (by simpa using hlo) (by rw [end87_3]; simpa using hhi) hlink

/-- `(87,4)`: 7 links, `[43/2, 29)`. -/
def ch87_4 : List Link :=
  [recLink Recs.r441  -- closed 43/2..47/2
  , recLink Recs.r442  -- closed 47/2..74/3
  , recLink Recs.r443  -- closed 74/3..77/3
  , recLink Recs.r444  -- closed 77/3..79/3
  , recLink Recs.r445  -- closed 79/3..80/3
  , recLink Recs.r446  -- closed 80/3..27
  , recLink Recs.r447  -- closed 27..29
  ]

theorem ok87_4 : ChainOK (43, 2, false) ch87_4 = true := by decide
theorem end87_4 : finish (43, 2, false) ch87_4 = (29, 1, false) := by decide
theorem excluded_87_4 {q p : Int} (hlo : 43 * q ≤ p * 2) (hhi : p * 1 < 29 * q)
    (hlink : ∀ L ∈ ch87_4, L.covers q p → False) : False :=
  pair_excluded ok87_4 (by simpa using hlo) (by rw [end87_4]; simpa using hhi) hlink

/-- `(88,3)`: 3 links, `[29, 44)`. -/
def ch88_3 : List Link :=
  [recLink Recs.r1297  -- closed 29..34
  , recLink Recs.r1298  -- closed 34..40
  , recLink Recs.r1299  -- closed 40..44
  ]

theorem ok88_3 : ChainOK (29, 1, false) ch88_3 = true := by decide
theorem end88_3 : finish (29, 1, false) ch88_3 = (44, 1, false) := by decide
theorem excluded_88_3 {q p : Int} (hlo : 29 * q ≤ p * 1) (hhi : p * 1 < 44 * q)
    (hlink : ∀ L ∈ ch88_3, L.covers q p → False) : False :=
  pair_excluded ok88_3 (by simpa using hlo) (by rw [end88_3]; simpa using hhi) hlink

/-- `(88,4)`: 6 links, `[87/4, 88/3)`. -/
def ch88_4 : List Link :=
  [recLink Recs.r448  -- closed 87/4..24
  , recLink Recs.r449  -- closed 24..25
  , recLink Recs.r450  -- closed 25..26
  , recLink Recs.r451  -- closed 26..53/2
  , recLink Recs.r452  -- closed 53/2..27
  , recLink Recs.r453  -- closed 27..88/3
  ]

theorem ok88_4 : ChainOK (87, 4, false) ch88_4 = true := by decide
theorem end88_4 : finish (87, 4, false) ch88_4 = (88, 3, false) := by decide
theorem excluded_88_4 {q p : Int} (hlo : 87 * q ≤ p * 4) (hhi : p * 3 < 88 * q)
    (hlink : ∀ L ∈ ch88_4, L.covers q p → False) : False :=
  pair_excluded ok88_4 (by simpa using hlo) (by rw [end88_4]; simpa using hhi) hlink

/-- `(89,3)`: 3 links, `[88/3, 89/2)`. -/
def ch89_3 : List Link :=
  [recLink Recs.r1300  -- closed 88/3..35
  , recLink Recs.r1301  -- closed 35..83/2
  , recLink Recs.r1302  -- closed 83/2..89/2
  ]

theorem ok89_3 : ChainOK (88, 3, false) ch89_3 = true := by decide
theorem end89_3 : finish (88, 3, false) ch89_3 = (89, 2, false) := by decide
theorem excluded_89_3 {q p : Int} (hlo : 88 * q ≤ p * 3) (hhi : p * 2 < 89 * q)
    (hlink : ∀ L ∈ ch89_3, L.covers q p → False) : False :=
  pair_excluded ok89_3 (by simpa using hlo) (by rw [end89_3]; simpa using hhi) hlink

/-- `(89,4)`: 8 links, `[22, 89/3)`. -/
def ch89_4 : List Link :=
  [recLink Recs.r454  -- closed 22..24
  , recLink Recs.r455  -- closed 24..101/4
  , recLink Recs.r456  -- closed 101/4..105/4
  , recLink Recs.r457  -- closed 105/4..27
  , recLink Recs.r458  -- closed 27..55/2
  , recLink Recs.r459  -- closed 55/2..111/4
  , recLink Recs.r460  -- closed 111/4..28
  , recLink Recs.r461  -- closed 28..89/3
  ]

theorem ok89_4 : ChainOK (22, 1, false) ch89_4 = true := by decide
theorem end89_4 : finish (22, 1, false) ch89_4 = (89, 3, false) := by decide
theorem excluded_89_4 {q p : Int} (hlo : 22 * q ≤ p * 1) (hhi : p * 3 < 89 * q)
    (hlink : ∀ L ∈ ch89_4, L.covers q p → False) : False :=
  pair_excluded ok89_4 (by simpa using hlo) (by rw [end89_4]; simpa using hhi) hlink

/-- `(90,3)`: 3 links, `[89/3, 45)`. -/
def ch90_3 : List Link :=
  [recLink Recs.r1303  -- closed 89/3..35
  , recLink Recs.r1304  -- closed 35..124/3
  , recLink Recs.r1305  -- closed 124/3..45
  ]

theorem ok90_3 : ChainOK (89, 3, false) ch90_3 = true := by decide
theorem end90_3 : finish (89, 3, false) ch90_3 = (45, 1, false) := by decide
theorem excluded_90_3 {q p : Int} (hlo : 89 * q ≤ p * 3) (hhi : p * 1 < 45 * q)
    (hlink : ∀ L ∈ ch90_3, L.covers q p → False) : False :=
  pair_excluded ok90_3 (by simpa using hlo) (by rw [end90_3]; simpa using hhi) hlink

/-- `(90,4)`: 7 links, `[89/4, 30)`. -/
def ch90_4 : List Link :=
  [recLink Recs.r462  -- closed 89/4..73/3
  , recLink Recs.r463  -- closed 73/3..77/3
  , recLink Recs.r464  -- closed 77/3..80/3
  , recLink Recs.r465  -- closed 80/3..82/3
  , recLink Recs.r466  -- closed 82/3..83/3
  , recLink Recs.r467  -- closed 83/3..28
  , recLink Recs.r468  -- closed 28..30
  ]

theorem ok90_4 : ChainOK (89, 4, false) ch90_4 = true := by decide
theorem end90_4 : finish (89, 4, false) ch90_4 = (30, 1, false) := by decide
theorem excluded_90_4 {q p : Int} (hlo : 89 * q ≤ p * 4) (hhi : p * 1 < 30 * q)
    (hlink : ∀ L ∈ ch90_4, L.covers q p → False) : False :=
  pair_excluded ok90_4 (by simpa using hlo) (by rw [end90_4]; simpa using hhi) hlink

/-- `(91,3)`: 3 links, `[30, 91/2)`. -/
def ch91_3 : List Link :=
  [recLink Recs.r1306  -- closed 30..106/3
  , recLink Recs.r1307  -- closed 106/3..127/3
  , recLink Recs.r1308  -- closed 127/3..91/2
  ]

theorem ok91_3 : ChainOK (30, 1, false) ch91_3 = true := by decide
theorem end91_3 : finish (30, 1, false) ch91_3 = (91, 2, false) := by decide
theorem excluded_91_3 {q p : Int} (hlo : 30 * q ≤ p * 1) (hhi : p * 2 < 91 * q)
    (hlink : ∀ L ∈ ch91_3, L.covers q p → False) : False :=
  pair_excluded ok91_3 (by simpa using hlo) (by rw [end91_3]; simpa using hhi) hlink

/-- `(91,4)`: 6 links, `[45/2, 91/3)`. -/
def ch91_4 : List Link :=
  [recLink Recs.r469  -- closed 45/2..49/2
  , recLink Recs.r470  -- closed 49/2..103/4
  , recLink Recs.r471  -- closed 103/4..107/4
  , recLink Recs.r472  -- closed 107/4..55/2
  , recLink Recs.r473  -- closed 55/2..28
  , recLink Recs.r474  -- closed 28..91/3
  ]

theorem ok91_4 : ChainOK (45, 2, false) ch91_4 = true := by decide
theorem end91_4 : finish (45, 2, false) ch91_4 = (91, 3, false) := by decide
theorem excluded_91_4 {q p : Int} (hlo : 45 * q ≤ p * 2) (hhi : p * 3 < 91 * q)
    (hlink : ∀ L ∈ ch91_4, L.covers q p → False) : False :=
  pair_excluded ok91_4 (by simpa using hlo) (by rw [end91_4]; simpa using hhi) hlink

/-- `(92,3)`: 3 links, `[91/3, 46)`. -/
def ch92_3 : List Link :=
  [recLink Recs.r1309  -- closed 91/3..36
  , recLink Recs.r1310  -- closed 36..128/3
  , recLink Recs.r1311  -- closed 128/3..46
  ]

theorem ok92_3 : ChainOK (91, 3, false) ch92_3 = true := by decide
theorem end92_3 : finish (91, 3, false) ch92_3 = (46, 1, false) := by decide
theorem excluded_92_3 {q p : Int} (hlo : 91 * q ≤ p * 3) (hhi : p * 1 < 46 * q)
    (hlink : ∀ L ∈ ch92_3, L.covers q p → False) : False :=
  pair_excluded ok92_3 (by simpa using hlo) (by rw [end92_3]; simpa using hhi) hlink

/-- `(92,4)`: 8 links, `[91/4, 92/3)`. -/
def ch92_4 : List Link :=
  [recLink Recs.r475  -- closed 91/4..25
  , recLink Recs.r476  -- closed 25..105/4
  , recLink Recs.r477  -- closed 105/4..109/4
  , recLink Recs.r478  -- closed 109/4..28
  , recLink Recs.r479  -- closed 28..57/2
  , recLink Recs.r480  -- closed 57/2..115/4
  , recLink Recs.r481  -- closed 115/4..29
  , recLink Recs.r482  -- closed 29..92/3
  ]

theorem ok92_4 : ChainOK (91, 4, false) ch92_4 = true := by decide
theorem end92_4 : finish (91, 4, false) ch92_4 = (92, 3, false) := by decide
theorem excluded_92_4 {q p : Int} (hlo : 91 * q ≤ p * 4) (hhi : p * 3 < 92 * q)
    (hlink : ∀ L ∈ ch92_4, L.covers q p → False) : False :=
  pair_excluded ok92_4 (by simpa using hlo) (by rw [end92_4]; simpa using hhi) hlink

/-- `(93,3)`: 3 links, `[92/3, 93/2)`. -/
def ch93_3 : List Link :=
  [recLink Recs.r1312  -- closed 92/3..73/2
  , recLink Recs.r1313  -- closed 73/2..44
  , recLink Recs.r1314  -- closed 44..93/2
  ]

theorem ok93_3 : ChainOK (92, 3, false) ch93_3 = true := by decide
theorem end93_3 : finish (92, 3, false) ch93_3 = (93, 2, false) := by decide
theorem excluded_93_3 {q p : Int} (hlo : 92 * q ≤ p * 3) (hhi : p * 2 < 93 * q)
    (hlink : ∀ L ∈ ch93_3, L.covers q p → False) : False :=
  pair_excluded ok93_3 (by simpa using hlo) (by rw [end93_3]; simpa using hhi) hlink

/-- `(93,4)`: 7 links, `[23, 31)`. -/
def ch93_4 : List Link :=
  [recLink Recs.r483  -- closed 23..25
  , recLink Recs.r484  -- closed 25..79/3
  , recLink Recs.r485  -- closed 79/3..82/3
  , recLink Recs.r486  -- closed 82/3..28
  , recLink Recs.r487  -- closed 28..57/2
  , recLink Recs.r488  -- closed 57/2..29
  , recLink Recs.r489  -- closed 29..31
  ]

theorem ok93_4 : ChainOK (23, 1, false) ch93_4 = true := by decide
theorem end93_4 : finish (23, 1, false) ch93_4 = (31, 1, false) := by decide
theorem excluded_93_4 {q p : Int} (hlo : 23 * q ≤ p * 1) (hhi : p * 1 < 31 * q)
    (hlink : ∀ L ∈ ch93_4, L.covers q p → False) : False :=
  pair_excluded ok93_4 (by simpa using hlo) (by rw [end93_4]; simpa using hhi) hlink

/-- `(94,3)`: 3 links, `[31, 47)`. -/
def ch94_3 : List Link :=
  [recLink Recs.r1315  -- closed 31..73/2
  , recLink Recs.r1316  -- closed 73/2..131/3
  , recLink Recs.r1317  -- closed 131/3..47
  ]

theorem ok94_3 : ChainOK (31, 1, false) ch94_3 = true := by decide
theorem end94_3 : finish (31, 1, false) ch94_3 = (47, 1, false) := by decide
theorem excluded_94_3 {q p : Int} (hlo : 31 * q ≤ p * 1) (hhi : p * 1 < 47 * q)
    (hlink : ∀ L ∈ ch94_3, L.covers q p → False) : False :=
  pair_excluded ok94_3 (by simpa using hlo) (by rw [end94_3]; simpa using hhi) hlink

/-- `(94,4)`: 6 links, `[93/4, 94/3)`. -/
def ch94_4 : List Link :=
  [recLink Recs.r490  -- closed 93/4..51/2
  , recLink Recs.r491  -- closed 51/2..107/4
  , recLink Recs.r492  -- closed 107/4..111/4
  , recLink Recs.r493  -- closed 111/4..57/2
  , recLink Recs.r494  -- closed 57/2..29
  , recLink Recs.r495  -- closed 29..94/3
  ]

theorem ok94_4 : ChainOK (93, 4, false) ch94_4 = true := by decide
theorem end94_4 : finish (93, 4, false) ch94_4 = (94, 3, false) := by decide
theorem excluded_94_4 {q p : Int} (hlo : 93 * q ≤ p * 4) (hhi : p * 3 < 94 * q)
    (hlink : ∀ L ∈ ch94_4, L.covers q p → False) : False :=
  pair_excluded ok94_4 (by simpa using hlo) (by rw [end94_4]; simpa using hhi) hlink

/-- `(95,3)`: 3 links, `[94/3, 95/2)`. -/
def ch95_3 : List Link :=
  [recLink Recs.r1318  -- closed 94/3..112/3
  , recLink Recs.r1319  -- closed 112/3..45
  , recLink Recs.r1320  -- closed 45..95/2
  ]

theorem ok95_3 : ChainOK (94, 3, false) ch95_3 = true := by decide
theorem end95_3 : finish (94, 3, false) ch95_3 = (95, 2, false) := by decide
theorem excluded_95_3 {q p : Int} (hlo : 94 * q ≤ p * 3) (hhi : p * 2 < 95 * q)
    (hlink : ∀ L ∈ ch95_3, L.covers q p → False) : False :=
  pair_excluded ok95_3 (by simpa using hlo) (by rw [end95_3]; simpa using hhi) hlink

/-- `(95,4)`: 8 links, `[47/2, 95/3)`. -/
def ch95_4 : List Link :=
  [recLink Recs.r496  -- closed 47/2..77/3
  , recLink Recs.r497  -- closed 77/3..109/4
  , recLink Recs.r498  -- closed 109/4..113/4
  , recLink Recs.r499  -- closed 113/4..29
  , recLink Recs.r500  -- closed 29..59/2
  , recLink Recs.r501  -- closed 59/2..119/4
  , recLink Recs.r502  -- closed 119/4..30
  , recLink Recs.r503  -- closed 30..95/3
  ]

theorem ok95_4 : ChainOK (47, 2, false) ch95_4 = true := by decide
theorem end95_4 : finish (47, 2, false) ch95_4 = (95, 3, false) := by decide
theorem excluded_95_4 {q p : Int} (hlo : 47 * q ≤ p * 2) (hhi : p * 3 < 95 * q)
    (hlink : ∀ L ∈ ch95_4, L.covers q p → False) : False :=
  pair_excluded ok95_4 (by simpa using hlo) (by rw [end95_4]; simpa using hhi) hlink

/-- `(96,3)`: 3 links, `[95/3, 48)`. -/
def ch96_3 : List Link :=
  [recLink Recs.r1321  -- closed 95/3..113/3
  , recLink Recs.r1322  -- closed 113/3..45
  , recLink Recs.r1323  -- closed 45..48
  ]

theorem ok96_3 : ChainOK (95, 3, false) ch96_3 = true := by decide
theorem end96_3 : finish (95, 3, false) ch96_3 = (48, 1, false) := by decide
theorem excluded_96_3 {q p : Int} (hlo : 95 * q ≤ p * 3) (hhi : p * 1 < 48 * q)
    (hlink : ∀ L ∈ ch96_3, L.covers q p → False) : False :=
  pair_excluded ok96_3 (by simpa using hlo) (by rw [end96_3]; simpa using hhi) hlink

/-- `(96,4)`: 7 links, `[95/4, 32)`. -/
def ch96_4 : List Link :=
  [recLink Recs.r504  -- closed 95/4..26
  , recLink Recs.r505  -- closed 26..82/3
  , recLink Recs.r506  -- closed 82/3..85/3
  , recLink Recs.r507  -- closed 85/3..29
  , recLink Recs.r508  -- closed 29..59/2
  , recLink Recs.r509  -- closed 59/2..30
  , recLink Recs.r510  -- closed 30..32
  ]

theorem ok96_4 : ChainOK (95, 4, false) ch96_4 = true := by decide
theorem end96_4 : finish (95, 4, false) ch96_4 = (32, 1, false) := by decide
theorem excluded_96_4 {q p : Int} (hlo : 95 * q ≤ p * 4) (hhi : p * 1 < 32 * q)
    (hlink : ∀ L ∈ ch96_4, L.covers q p → False) : False :=
  pair_excluded ok96_4 (by simpa using hlo) (by rw [end96_4]; simpa using hhi) hlink

/-- `(97,3)`: 3 links, `[32, 97/2)`. -/
def ch97_3 : List Link :=
  [recLink Recs.r1324  -- closed 32..38
  , recLink Recs.r1325  -- closed 38..45
  , recLink Recs.r1326  -- closed 45..97/2
  ]

theorem ok97_3 : ChainOK (32, 1, false) ch97_3 = true := by decide
theorem end97_3 : finish (32, 1, false) ch97_3 = (97, 2, false) := by decide
theorem excluded_97_3 {q p : Int} (hlo : 32 * q ≤ p * 1) (hhi : p * 2 < 97 * q)
    (hlink : ∀ L ∈ ch97_3, L.covers q p → False) : False :=
  pair_excluded ok97_3 (by simpa using hlo) (by rw [end97_3]; simpa using hhi) hlink

/-- `(97,4)`: 6 links, `[24, 97/3)`. -/
def ch97_4 : List Link :=
  [recLink Recs.r511  -- closed 24..105/4
  , recLink Recs.r512  -- closed 105/4..111/4
  , recLink Recs.r513  -- closed 111/4..115/4
  , recLink Recs.r514  -- closed 115/4..59/2
  , recLink Recs.r515  -- closed 59/2..30
  , recLink Recs.r516  -- closed 30..97/3
  ]

theorem ok97_4 : ChainOK (24, 1, false) ch97_4 = true := by decide
theorem end97_4 : finish (24, 1, false) ch97_4 = (97, 3, false) := by decide
theorem excluded_97_4 {q p : Int} (hlo : 24 * q ≤ p * 1) (hhi : p * 3 < 97 * q)
    (hlink : ∀ L ∈ ch97_4, L.covers q p → False) : False :=
  pair_excluded ok97_4 (by simpa using hlo) (by rw [end97_4]; simpa using hhi) hlink

/-- `(98,3)`: 3 links, `[97/3, 49)`. -/
def ch98_3 : List Link :=
  [recLink Recs.r1327  -- closed 97/3..77/2
  , recLink Recs.r1328  -- closed 77/2..46
  , recLink Recs.r1329  -- closed 46..49
  ]

theorem ok98_3 : ChainOK (97, 3, false) ch98_3 = true := by decide
theorem end98_3 : finish (97, 3, false) ch98_3 = (49, 1, false) := by decide
theorem excluded_98_3 {q p : Int} (hlo : 97 * q ≤ p * 3) (hhi : p * 1 < 49 * q)
    (hlink : ∀ L ∈ ch98_3, L.covers q p → False) : False :=
  pair_excluded ok98_3 (by simpa using hlo) (by rw [end98_3]; simpa using hhi) hlink

/-- `(98,4)`: 9 links, `[97/4, 98/3)`. -/
def ch98_4 : List Link :=
  [recLink Recs.r517  -- closed 97/4..53/2
  , recLink Recs.r518  -- closed 53/2..28
  , recLink Recs.r519  -- closed 28..29
  , recLink Recs.r520  -- closed 29..59/2
  , recLink Recs.r521  -- closed 59/2..30
  , recLink Recs.r522  -- closed 30..61/2
  , recLink Recs.r523  -- closed 61/2..123/4
  , recLink Recs.r524  -- closed 123/4..31
  , recLink Recs.r525  -- closed 31..98/3
  ]

theorem ok98_4 : ChainOK (97, 4, false) ch98_4 = true := by decide
theorem end98_4 : finish (97, 4, false) ch98_4 = (98, 3, false) := by decide
theorem excluded_98_4 {q p : Int} (hlo : 97 * q ≤ p * 4) (hhi : p * 3 < 98 * q)
    (hlink : ∀ L ∈ ch98_4, L.covers q p → False) : False :=
  pair_excluded ok98_4 (by simpa using hlo) (by rw [end98_4]; simpa using hhi) hlink

/-- `(99,3)`: 3 links, `[98/3, 99/2)`. -/
def ch99_3 : List Link :=
  [recLink Recs.r1330  -- closed 98/3..39
  , recLink Recs.r1331  -- closed 39..93/2
  , recLink Recs.r1332  -- closed 93/2..99/2
  ]

theorem ok99_3 : ChainOK (98, 3, false) ch99_3 = true := by decide
theorem end99_3 : finish (98, 3, false) ch99_3 = (99, 2, false) := by decide
theorem excluded_99_3 {q p : Int} (hlo : 98 * q ≤ p * 3) (hhi : p * 2 < 99 * q)
    (hlink : ∀ L ∈ ch99_3, L.covers q p → False) : False :=
  pair_excluded ok99_3 (by simpa using hlo) (by rw [end99_3]; simpa using hhi) hlink

/-- `(99,4)`: 7 links, `[49/2, 33)`. -/
def ch99_4 : List Link :=
  [recLink Recs.r526  -- closed 49/2..107/4
  , recLink Recs.r527  -- closed 107/4..85/3
  , recLink Recs.r528  -- closed 85/3..88/3
  , recLink Recs.r529  -- closed 88/3..30
  , recLink Recs.r530  -- closed 30..61/2
  , recLink Recs.r531  -- closed 61/2..31
  , recLink Recs.r532  -- closed 31..33
  ]

theorem ok99_4 : ChainOK (49, 2, false) ch99_4 = true := by decide
theorem end99_4 : finish (49, 2, false) ch99_4 = (33, 1, false) := by decide
theorem excluded_99_4 {q p : Int} (hlo : 49 * q ≤ p * 2) (hhi : p * 1 < 33 * q)
    (hlink : ∀ L ∈ ch99_4, L.covers q p → False) : False :=
  pair_excluded ok99_4 (by simpa using hlo) (by rw [end99_4]; simpa using hhi) hlink

/-- `(100,3)`: 3 links, `[33, 50)`. -/
def ch100_3 : List Link :=
  [recLink Recs.r1333  -- closed 33..39
  , recLink Recs.r1334  -- closed 39..139/3
  , recLink Recs.r1335  -- closed 139/3..50
  ]

theorem ok100_3 : ChainOK (33, 1, false) ch100_3 = true := by decide
theorem end100_3 : finish (33, 1, false) ch100_3 = (50, 1, false) := by decide
theorem excluded_100_3 {q p : Int} (hlo : 33 * q ≤ p * 1) (hhi : p * 1 < 50 * q)
    (hlink : ∀ L ∈ ch100_3, L.covers q p → False) : False :=
  pair_excluded ok100_3 (by simpa using hlo) (by rw [end100_3]; simpa using hhi) hlink

/-- `(100,4)`: 6 links, `[99/4, 100/3)`. -/
def ch100_4 : List Link :=
  [recLink Recs.r533  -- closed 99/4..109/4
  , recLink Recs.r534  -- closed 109/4..115/4
  , recLink Recs.r535  -- closed 115/4..119/4
  , recLink Recs.r536  -- closed 119/4..61/2
  , recLink Recs.r537  -- closed 61/2..31
  , recLink Recs.r538  -- closed 31..100/3
  ]

theorem ok100_4 : ChainOK (99, 4, false) ch100_4 = true := by decide
theorem end100_4 : finish (99, 4, false) ch100_4 = (100, 3, false) := by decide
theorem excluded_100_4 {q p : Int} (hlo : 99 * q ≤ p * 4) (hhi : p * 3 < 100 * q)
    (hlink : ∀ L ∈ ch100_4, L.covers q p → False) : False :=
  pair_excluded ok100_4 (by simpa using hlo) (by rw [end100_4]; simpa using hhi) hlink

/-- `(101,3)`: 3 links, `[100/3, 101/2)`. -/
def ch101_3 : List Link :=
  [recLink Recs.r1336  -- closed 100/3..40
  , recLink Recs.r1337  -- closed 40..143/3
  , recLink Recs.r1338  -- closed 143/3..101/2
  ]

theorem ok101_3 : ChainOK (100, 3, false) ch101_3 = true := by decide
theorem end101_3 : finish (100, 3, false) ch101_3 = (101, 2, false) := by decide
theorem excluded_101_3 {q p : Int} (hlo : 100 * q ≤ p * 3) (hhi : p * 2 < 101 * q)
    (hlink : ∀ L ∈ ch101_3, L.covers q p → False) : False :=
  pair_excluded ok101_3 (by simpa using hlo) (by rw [end101_3]; simpa using hhi) hlink

/-- `(101,4)`: 9 links, `[25, 101/3)`. -/
def ch101_4 : List Link :=
  [recLink Recs.r539  -- closed 25..82/3
  , recLink Recs.r540  -- closed 82/3..29
  , recLink Recs.r541  -- closed 29..30
  , recLink Recs.r542  -- closed 30..61/2
  , recLink Recs.r543  -- closed 61/2..31
  , recLink Recs.r544  -- closed 31..63/2
  , recLink Recs.r545  -- closed 63/2..127/4
  , recLink Recs.r546  -- closed 127/4..32
  , recLink Recs.r547  -- closed 32..101/3
  ]

theorem ok101_4 : ChainOK (25, 1, false) ch101_4 = true := by decide
theorem end101_4 : finish (25, 1, false) ch101_4 = (101, 3, false) := by decide
theorem excluded_101_4 {q p : Int} (hlo : 25 * q ≤ p * 1) (hhi : p * 3 < 101 * q)
    (hlink : ∀ L ∈ ch101_4, L.covers q p → False) : False :=
  pair_excluded ok101_4 (by simpa using hlo) (by rw [end101_4]; simpa using hhi) hlink

/-- `(102,3)`: 3 links, `[101/3, 51)`. -/
def ch102_3 : List Link :=
  [recLink Recs.r1339  -- closed 101/3..40
  , recLink Recs.r1340  -- closed 40..143/3
  , recLink Recs.r1341  -- closed 143/3..51
  ]

theorem ok102_3 : ChainOK (101, 3, false) ch102_3 = true := by decide
theorem end102_3 : finish (101, 3, false) ch102_3 = (51, 1, false) := by decide
theorem excluded_102_3 {q p : Int} (hlo : 101 * q ≤ p * 3) (hhi : p * 1 < 51 * q)
    (hlink : ∀ L ∈ ch102_3, L.covers q p → False) : False :=
  pair_excluded ok102_3 (by simpa using hlo) (by rw [end102_3]; simpa using hhi) hlink

/-- `(102,4)`: 7 links, `[101/4, 34)`. -/
def ch102_4 : List Link :=
  [recLink Recs.r548  -- closed 101/4..83/3
  , recLink Recs.r549  -- closed 83/3..88/3
  , recLink Recs.r550  -- closed 88/3..91/3
  , recLink Recs.r551  -- closed 91/3..31
  , recLink Recs.r552  -- closed 31..63/2
  , recLink Recs.r553  -- closed 63/2..32
  , recLink Recs.r554  -- closed 32..34
  ]

theorem ok102_4 : ChainOK (101, 4, false) ch102_4 = true := by decide
theorem end102_4 : finish (101, 4, false) ch102_4 = (34, 1, false) := by decide
theorem excluded_102_4 {q p : Int} (hlo : 101 * q ≤ p * 4) (hhi : p * 1 < 34 * q)
    (hlink : ∀ L ∈ ch102_4, L.covers q p → False) : False :=
  pair_excluded ok102_4 (by simpa using hlo) (by rw [end102_4]; simpa using hhi) hlink

/-- `(103,3)`: 3 links, `[34, 103/2)`. -/
def ch103_3 : List Link :=
  [recLink Recs.r1342  -- closed 34..161/4
  , recLink Recs.r1343  -- closed 161/4..146/3
  , recLink Recs.r1344  -- closed 146/3..103/2
  ]

theorem ok103_3 : ChainOK (34, 1, false) ch103_3 = true := by decide
theorem end103_3 : finish (34, 1, false) ch103_3 = (103, 2, false) := by decide
theorem excluded_103_3 {q p : Int} (hlo : 34 * q ≤ p * 1) (hhi : p * 2 < 103 * q)
    (hlink : ∀ L ∈ ch103_3, L.covers q p → False) : False :=
  pair_excluded ok103_3 (by simpa using hlo) (by rw [end103_3]; simpa using hhi) hlink

/-- `(103,4)`: 7 links, `[51/2, 103/3)`. -/
def ch103_4 : List Link :=
  [recLink Recs.r555  -- closed 51/2..28
  , recLink Recs.r556  -- closed 28..59/2
  , recLink Recs.r557  -- closed 59/2..61/2
  , recLink Recs.r558  -- closed 61/2..31
  , recLink Recs.r559  -- closed 31..63/2
  , recLink Recs.r560  -- closed 63/2..32
  , recLink Recs.r561  -- closed 32..103/3
  ]

theorem ok103_4 : ChainOK (51, 2, false) ch103_4 = true := by decide
theorem end103_4 : finish (51, 2, false) ch103_4 = (103, 3, false) := by decide
theorem excluded_103_4 {q p : Int} (hlo : 51 * q ≤ p * 2) (hhi : p * 3 < 103 * q)
    (hlink : ∀ L ∈ ch103_4, L.covers q p → False) : False :=
  pair_excluded ok103_4 (by simpa using hlo) (by rw [end103_4]; simpa using hhi) hlink

/-- `(104,3)`: 3 links, `[103/3, 52)`. -/
def ch104_3 : List Link :=
  [recLink Recs.r1345  -- closed 103/3..41
  , recLink Recs.r1346  -- closed 41..49
  , recLink Recs.r1347  -- closed 49..52
  ]

theorem ok104_3 : ChainOK (103, 3, false) ch104_3 = true := by decide
theorem end104_3 : finish (103, 3, false) ch104_3 = (52, 1, false) := by decide
theorem excluded_104_3 {q p : Int} (hlo : 103 * q ≤ p * 3) (hhi : p * 1 < 52 * q)
    (hlink : ∀ L ∈ ch104_3, L.covers q p → False) : False :=
  pair_excluded ok104_3 (by simpa using hlo) (by rw [end104_3]; simpa using hhi) hlink

/-- `(104,4)`: 9 links, `[103/4, 104/3)`. -/
def ch104_4 : List Link :=
  [recLink Recs.r562  -- closed 103/4..85/3
  , recLink Recs.r563  -- closed 85/3..30
  , recLink Recs.r564  -- closed 30..31
  , recLink Recs.r565  -- closed 31..63/2
  , recLink Recs.r566  -- closed 63/2..32
  , recLink Recs.r567  -- closed 32..65/2
  , recLink Recs.r568  -- closed 65/2..131/4
  , recLink Recs.r569  -- closed 131/4..33
  , recLink Recs.r570  -- closed 33..104/3
  ]

theorem ok104_4 : ChainOK (103, 4, false) ch104_4 = true := by decide
theorem end104_4 : finish (103, 4, false) ch104_4 = (104, 3, false) := by decide
theorem excluded_104_4 {q p : Int} (hlo : 103 * q ≤ p * 4) (hhi : p * 3 < 104 * q)
    (hlink : ∀ L ∈ ch104_4, L.covers q p → False) : False :=
  pair_excluded ok104_4 (by simpa using hlo) (by rw [end104_4]; simpa using hhi) hlink

/-- `(105,3)`: 3 links, `[104/3, 105/2)`. -/
def ch105_3 : List Link :=
  [recLink Recs.r1348  -- closed 104/3..124/3
  , recLink Recs.r1349  -- closed 124/3..50
  , recLink Recs.r1350  -- closed 50..105/2
  ]

theorem ok105_3 : ChainOK (104, 3, false) ch105_3 = true := by decide
theorem end105_3 : finish (104, 3, false) ch105_3 = (105, 2, false) := by decide
theorem excluded_105_3 {q p : Int} (hlo : 104 * q ≤ p * 3) (hhi : p * 2 < 105 * q)
    (hlink : ∀ L ∈ ch105_3, L.covers q p → False) : False :=
  pair_excluded ok105_3 (by simpa using hlo) (by rw [end105_3]; simpa using hhi) hlink

/-- `(105,4)`: 7 links, `[26, 35)`. -/
def ch105_4 : List Link :=
  [recLink Recs.r571  -- closed 26..57/2
  , recLink Recs.r572  -- closed 57/2..30
  , recLink Recs.r573  -- closed 30..31
  , recLink Recs.r574  -- closed 31..32
  , recLink Recs.r575  -- closed 32..65/2
  , recLink Recs.r576  -- closed 65/2..33
  , recLink Recs.r577  -- closed 33..35
  ]

theorem ok105_4 : ChainOK (26, 1, false) ch105_4 = true := by decide
theorem end105_4 : finish (26, 1, false) ch105_4 = (35, 1, false) := by decide
theorem excluded_105_4 {q p : Int} (hlo : 26 * q ≤ p * 1) (hhi : p * 1 < 35 * q)
    (hlink : ∀ L ∈ ch105_4, L.covers q p → False) : False :=
  pair_excluded ok105_4 (by simpa using hlo) (by rw [end105_4]; simpa using hhi) hlink

/-- `(106,3)`: 3 links, `[35, 53)`. -/
def ch106_3 : List Link :=
  [recLink Recs.r1351  -- closed 35..83/2
  , recLink Recs.r1352  -- closed 83/2..50
  , recLink Recs.r1353  -- closed 50..53
  ]

theorem ok106_3 : ChainOK (35, 1, false) ch106_3 = true := by decide
theorem end106_3 : finish (35, 1, false) ch106_3 = (53, 1, false) := by decide
theorem excluded_106_3 {q p : Int} (hlo : 35 * q ≤ p * 1) (hhi : p * 1 < 53 * q)
    (hlink : ∀ L ∈ ch106_3, L.covers q p → False) : False :=
  pair_excluded ok106_3 (by simpa using hlo) (by rw [end106_3]; simpa using hhi) hlink

/-- `(106,4)`: 7 links, `[105/4, 106/3)`. -/
def ch106_4 : List Link :=
  [recLink Recs.r578  -- closed 105/4..115/4
  , recLink Recs.r579  -- closed 115/4..61/2
  , recLink Recs.r580  -- closed 61/2..63/2
  , recLink Recs.r581  -- closed 63/2..32
  , recLink Recs.r582  -- closed 32..65/2
  , recLink Recs.r583  -- closed 65/2..33
  , recLink Recs.r584  -- closed 33..106/3
  ]

theorem ok106_4 : ChainOK (105, 4, false) ch106_4 = true := by decide
theorem end106_4 : finish (105, 4, false) ch106_4 = (106, 3, false) := by decide
theorem excluded_106_4 {q p : Int} (hlo : 105 * q ≤ p * 4) (hhi : p * 3 < 106 * q)
    (hlink : ∀ L ∈ ch106_4, L.covers q p → False) : False :=
  pair_excluded ok106_4 (by simpa using hlo) (by rw [end106_4]; simpa using hhi) hlink

/-- `(107,3)`: 3 links, `[106/3, 107/2)`. -/
def ch107_3 : List Link :=
  [recLink Recs.r1354  -- closed 106/3..169/4
  , recLink Recs.r1355  -- closed 169/4..51
  , recLink Recs.r1356  -- closed 51..107/2
  ]

theorem ok107_3 : ChainOK (106, 3, false) ch107_3 = true := by decide
theorem end107_3 : finish (106, 3, false) ch107_3 = (107, 2, false) := by decide
theorem excluded_107_3 {q p : Int} (hlo : 106 * q ≤ p * 3) (hhi : p * 2 < 107 * q)
    (hlink : ∀ L ∈ ch107_3, L.covers q p → False) : False :=
  pair_excluded ok107_3 (by simpa using hlo) (by rw [end107_3]; simpa using hhi) hlink

/-- `(107,4)`: 9 links, `[53/2, 107/3)`. -/
def ch107_4 : List Link :=
  [recLink Recs.r585  -- closed 53/2..29
  , recLink Recs.r586  -- closed 29..61/2
  , recLink Recs.r587  -- closed 61/2..63/2
  , recLink Recs.r588  -- closed 63/2..129/4
  , recLink Recs.r589  -- closed 129/4..33
  , recLink Recs.r590  -- closed 33..67/2
  , recLink Recs.r591  -- closed 67/2..135/4
  , recLink Recs.r592  -- closed 135/4..34
  , recLink Recs.r593  -- closed 34..107/3
  ]

theorem ok107_4 : ChainOK (53, 2, false) ch107_4 = true := by decide
theorem end107_4 : finish (53, 2, false) ch107_4 = (107, 3, false) := by decide
theorem excluded_107_4 {q p : Int} (hlo : 53 * q ≤ p * 2) (hhi : p * 3 < 107 * q)
    (hlink : ∀ L ∈ ch107_4, L.covers q p → False) : False :=
  pair_excluded ok107_4 (by simpa using hlo) (by rw [end107_4]; simpa using hhi) hlink

/-- `(108,3)`: 3 links, `[107/3, 54)`. -/
def ch108_3 : List Link :=
  [recLink Recs.r1357  -- closed 107/3..85/2
  , recLink Recs.r1358  -- closed 85/2..51
  , recLink Recs.r1359  -- closed 51..54
  ]

theorem ok108_3 : ChainOK (107, 3, false) ch108_3 = true := by decide
theorem end108_3 : finish (107, 3, false) ch108_3 = (54, 1, false) := by decide
theorem excluded_108_3 {q p : Int} (hlo : 107 * q ≤ p * 3) (hhi : p * 1 < 54 * q)
    (hlink : ∀ L ∈ ch108_3, L.covers q p → False) : False :=
  pair_excluded ok108_3 (by simpa using hlo) (by rw [end108_3]; simpa using hhi) hlink

/-- `(108,4)`: 7 links, `[107/4, 36)`. -/
def ch108_4 : List Link :=
  [recLink Recs.r594  -- closed 107/4..59/2
  , recLink Recs.r595  -- closed 59/2..31
  , recLink Recs.r596  -- closed 31..32
  , recLink Recs.r597  -- closed 32..33
  , recLink Recs.r598  -- closed 33..67/2
  , recLink Recs.r599  -- closed 67/2..34
  , recLink Recs.r600  -- closed 34..36
  ]

theorem ok108_4 : ChainOK (107, 4, false) ch108_4 = true := by decide
theorem end108_4 : finish (107, 4, false) ch108_4 = (36, 1, false) := by decide
theorem excluded_108_4 {q p : Int} (hlo : 107 * q ≤ p * 4) (hhi : p * 1 < 36 * q)
    (hlink : ∀ L ∈ ch108_4, L.covers q p → False) : False :=
  pair_excluded ok108_4 (by simpa using hlo) (by rw [end108_4]; simpa using hhi) hlink

/-- `(109,3)`: 3 links, `[36, 109/2)`. -/
def ch109_3 : List Link :=
  [recLink Recs.r1360  -- closed 36..171/4
  , recLink Recs.r1361  -- closed 171/4..48
  , recLink Recs.r1362  -- closed 48..109/2
  ]

theorem ok109_3 : ChainOK (36, 1, false) ch109_3 = true := by decide
theorem end109_3 : finish (36, 1, false) ch109_3 = (109, 2, false) := by decide
theorem excluded_109_3 {q p : Int} (hlo : 36 * q ≤ p * 1) (hhi : p * 2 < 109 * q)
    (hlink : ∀ L ∈ ch109_3, L.covers q p → False) : False :=
  pair_excluded ok109_3 (by simpa using hlo) (by rw [end109_3]; simpa using hhi) hlink

/-- `(109,4)`: 7 links, `[27, 109/3)`. -/
def ch109_4 : List Link :=
  [recLink Recs.r601  -- closed 27..59/2
  , recLink Recs.r602  -- closed 59/2..31
  , recLink Recs.r603  -- closed 31..32
  , recLink Recs.r604  -- closed 32..33
  , recLink Recs.r605  -- closed 33..67/2
  , recLink Recs.r606  -- closed 67/2..34
  , recLink Recs.r607  -- closed 34..109/3
  ]

theorem ok109_4 : ChainOK (27, 1, false) ch109_4 = true := by decide
theorem end109_4 : finish (27, 1, false) ch109_4 = (109, 3, false) := by decide
theorem excluded_109_4 {q p : Int} (hlo : 27 * q ≤ p * 1) (hhi : p * 3 < 109 * q)
    (hlink : ∀ L ∈ ch109_4, L.covers q p → False) : False :=
  pair_excluded ok109_4 (by simpa using hlo) (by rw [end109_4]; simpa using hhi) hlink

/-- `(110,3)`: 3 links, `[109/3, 55)`. -/
def ch110_3 : List Link :=
  [recLink Recs.r1363  -- closed 109/3..87/2
  , recLink Recs.r1364  -- closed 87/2..105/2
  , recLink Recs.r1365  -- closed 105/2..55
  ]

theorem ok110_3 : ChainOK (109, 3, false) ch110_3 = true := by decide
theorem end110_3 : finish (109, 3, false) ch110_3 = (55, 1, false) := by decide
theorem excluded_110_3 {q p : Int} (hlo : 109 * q ≤ p * 3) (hhi : p * 1 < 55 * q)
    (hlink : ∀ L ∈ ch110_3, L.covers q p → False) : False :=
  pair_excluded ok110_3 (by simpa using hlo) (by rw [end110_3]; simpa using hhi) hlink

/-- `(110,4)`: 9 links, `[109/4, 110/3)`. -/
def ch110_4 : List Link :=
  [recLink Recs.r608  -- closed 109/4..30
  , recLink Recs.r609  -- closed 30..63/2
  , recLink Recs.r610  -- closed 63/2..65/2
  , recLink Recs.r611  -- closed 65/2..133/4
  , recLink Recs.r612  -- closed 133/4..34
  , recLink Recs.r613  -- closed 34..69/2
  , recLink Recs.r614  -- closed 69/2..139/4
  , recLink Recs.r615  -- closed 139/4..35
  , recLink Recs.r616  -- closed 35..110/3
  ]

theorem ok110_4 : ChainOK (109, 4, false) ch110_4 = true := by decide
theorem end110_4 : finish (109, 4, false) ch110_4 = (110, 3, false) := by decide
theorem excluded_110_4 {q p : Int} (hlo : 109 * q ≤ p * 4) (hhi : p * 3 < 110 * q)
    (hlink : ∀ L ∈ ch110_4, L.covers q p → False) : False :=
  pair_excluded ok110_4 (by simpa using hlo) (by rw [end110_4]; simpa using hhi) hlink

/-- `(111,3)`: 3 links, `[110/3, 111/2)`. -/
def ch111_3 : List Link :=
  [recLink Recs.r1366  -- closed 110/3..44
  , recLink Recs.r1367  -- closed 44..158/3
  , recLink Recs.r1368  -- closed 158/3..111/2
  ]

theorem ok111_3 : ChainOK (110, 3, false) ch111_3 = true := by decide
theorem end111_3 : finish (110, 3, false) ch111_3 = (111, 2, false) := by decide
theorem excluded_111_3 {q p : Int} (hlo : 110 * q ≤ p * 3) (hhi : p * 2 < 111 * q)
    (hlink : ∀ L ∈ ch111_3, L.covers q p → False) : False :=
  pair_excluded ok111_3 (by simpa using hlo) (by rw [end111_3]; simpa using hhi) hlink

/-- `(111,4)`: 7 links, `[55/2, 37)`. -/
def ch111_4 : List Link :=
  [recLink Recs.r617  -- closed 55/2..30
  , recLink Recs.r618  -- closed 30..95/3
  , recLink Recs.r619  -- closed 95/3..33
  , recLink Recs.r620  -- closed 33..34
  , recLink Recs.r621  -- closed 34..69/2
  , recLink Recs.r622  -- closed 69/2..35
  , recLink Recs.r623  -- closed 35..37
  ]

theorem ok111_4 : ChainOK (55, 2, false) ch111_4 = true := by decide
theorem end111_4 : finish (55, 2, false) ch111_4 = (37, 1, false) := by decide
theorem excluded_111_4 {q p : Int} (hlo : 55 * q ≤ p * 2) (hhi : p * 1 < 37 * q)
    (hlink : ∀ L ∈ ch111_4, L.covers q p → False) : False :=
  pair_excluded ok111_4 (by simpa using hlo) (by rw [end111_4]; simpa using hhi) hlink

/-- `(112,3)`: 3 links, `[37, 56)`. -/
def ch112_3 : List Link :=
  [recLink Recs.r1369  -- closed 37..44
  , recLink Recs.r1370  -- closed 44..158/3
  , recLink Recs.r1371  -- closed 158/3..56
  ]

theorem ok112_3 : ChainOK (37, 1, false) ch112_3 = true := by decide
theorem end112_3 : finish (37, 1, false) ch112_3 = (56, 1, false) := by decide
theorem excluded_112_3 {q p : Int} (hlo : 37 * q ≤ p * 1) (hhi : p * 1 < 56 * q)
    (hlink : ∀ L ∈ ch112_3, L.covers q p → False) : False :=
  pair_excluded ok112_3 (by simpa using hlo) (by rw [end112_3]; simpa using hhi) hlink

/-- `(112,4)`: 7 links, `[111/4, 112/3)`. -/
def ch112_4 : List Link :=
  [recLink Recs.r624  -- closed 111/4..61/2
  , recLink Recs.r625  -- closed 61/2..32
  , recLink Recs.r626  -- closed 32..33
  , recLink Recs.r627  -- closed 33..34
  , recLink Recs.r628  -- closed 34..69/2
  , recLink Recs.r629  -- closed 69/2..35
  , recLink Recs.r630  -- closed 35..112/3
  ]

theorem ok112_4 : ChainOK (111, 4, false) ch112_4 = true := by decide
theorem end112_4 : finish (111, 4, false) ch112_4 = (112, 3, false) := by decide
theorem excluded_112_4 {q p : Int} (hlo : 111 * q ≤ p * 4) (hhi : p * 3 < 112 * q)
    (hlink : ∀ L ∈ ch112_4, L.covers q p → False) : False :=
  pair_excluded ok112_4 (by simpa using hlo) (by rw [end112_4]; simpa using hhi) hlink

/-- `(113,3)`: 3 links, `[112/3, 113/2)`. -/
def ch113_3 : List Link :=
  [recLink Recs.r1372  -- closed 112/3..179/4
  , recLink Recs.r1373  -- closed 179/4..50
  , recLink Recs.r1374  -- closed 50..113/2
  ]

theorem ok113_3 : ChainOK (112, 3, false) ch113_3 = true := by decide
theorem end113_3 : finish (112, 3, false) ch113_3 = (113, 2, false) := by decide
theorem excluded_113_3 {q p : Int} (hlo : 112 * q ≤ p * 3) (hhi : p * 2 < 113 * q)
    (hlink : ∀ L ∈ ch113_3, L.covers q p → False) : False :=
  pair_excluded ok113_3 (by simpa using hlo) (by rw [end113_3]; simpa using hhi) hlink

/-- `(113,4)`: 9 links, `[28, 113/3)`. -/
def ch113_4 : List Link :=
  [recLink Recs.r631  -- closed 28..92/3
  , recLink Recs.r632  -- closed 92/3..65/2
  , recLink Recs.r633  -- closed 65/2..67/2
  , recLink Recs.r634  -- closed 67/2..137/4
  , recLink Recs.r635  -- closed 137/4..35
  , recLink Recs.r636  -- closed 35..71/2
  , recLink Recs.r637  -- closed 71/2..143/4
  , recLink Recs.r638  -- closed 143/4..36
  , recLink Recs.r639  -- closed 36..113/3
  ]

theorem ok113_4 : ChainOK (28, 1, false) ch113_4 = true := by decide
theorem end113_4 : finish (28, 1, false) ch113_4 = (113, 3, false) := by decide
theorem excluded_113_4 {q p : Int} (hlo : 28 * q ≤ p * 1) (hhi : p * 3 < 113 * q)
    (hlink : ∀ L ∈ ch113_4, L.covers q p → False) : False :=
  pair_excluded ok113_4 (by simpa using hlo) (by rw [end113_4]; simpa using hhi) hlink

/-- `(114,3)`: 3 links, `[113/3, 57)`. -/
def ch114_3 : List Link :=
  [recLink Recs.r1375  -- closed 113/3..45
  , recLink Recs.r1376  -- closed 45..54
  , recLink Recs.r1377  -- closed 54..57
  ]

theorem ok114_3 : ChainOK (113, 3, false) ch114_3 = true := by decide
theorem end114_3 : finish (113, 3, false) ch114_3 = (57, 1, false) := by decide
theorem excluded_114_3 {q p : Int} (hlo : 113 * q ≤ p * 3) (hhi : p * 1 < 57 * q)
    (hlink : ∀ L ∈ ch114_3, L.covers q p → False) : False :=
  pair_excluded ok114_3 (by simpa using hlo) (by rw [end114_3]; simpa using hhi) hlink

/-- `(114,4)`: 7 links, `[113/4, 38)`. -/
def ch114_4 : List Link :=
  [recLink Recs.r640  -- closed 113/4..31
  , recLink Recs.r641  -- closed 31..98/3
  , recLink Recs.r642  -- closed 98/3..34
  , recLink Recs.r643  -- closed 34..35
  , recLink Recs.r644  -- closed 35..71/2
  , recLink Recs.r645  -- closed 71/2..36
  , recLink Recs.r646  -- closed 36..38
  ]

theorem ok114_4 : ChainOK (113, 4, false) ch114_4 = true := by decide
theorem end114_4 : finish (113, 4, false) ch114_4 = (38, 1, false) := by decide
theorem excluded_114_4 {q p : Int} (hlo : 113 * q ≤ p * 4) (hhi : p * 1 < 38 * q)
    (hlink : ∀ L ∈ ch114_4, L.covers q p → False) : False :=
  pair_excluded ok114_4 (by simpa using hlo) (by rw [end114_4]; simpa using hhi) hlink

/-- `(115,3)`: 3 links, `[38, 115/2)`. -/
def ch115_3 : List Link :=
  [recLink Recs.r1378  -- closed 38..45
  , recLink Recs.r1379  -- closed 45..54
  , recLink Recs.r1380  -- closed 54..115/2
  ]

theorem ok115_3 : ChainOK (38, 1, false) ch115_3 = true := by decide
theorem end115_3 : finish (38, 1, false) ch115_3 = (115, 2, false) := by decide
theorem excluded_115_3 {q p : Int} (hlo : 38 * q ≤ p * 1) (hhi : p * 2 < 115 * q)
    (hlink : ∀ L ∈ ch115_3, L.covers q p → False) : False :=
  pair_excluded ok115_3 (by simpa using hlo) (by rw [end115_3]; simpa using hhi) hlink

/-- `(115,4)`: 7 links, `[57/2, 115/3)`. -/
def ch115_4 : List Link :=
  [recLink Recs.r647  -- closed 57/2..125/4
  , recLink Recs.r648  -- closed 125/4..33
  , recLink Recs.r649  -- closed 33..34
  , recLink Recs.r650  -- closed 34..35
  , recLink Recs.r651  -- closed 35..71/2
  , recLink Recs.r652  -- closed 71/2..36
  , recLink Recs.r653  -- closed 36..115/3
  ]

theorem ok115_4 : ChainOK (57, 2, false) ch115_4 = true := by decide
theorem end115_4 : finish (57, 2, false) ch115_4 = (115, 3, false) := by decide
theorem excluded_115_4 {q p : Int} (hlo : 57 * q ≤ p * 2) (hhi : p * 3 < 115 * q)
    (hlink : ∀ L ∈ ch115_4, L.covers q p → False) : False :=
  pair_excluded ok115_4 (by simpa using hlo) (by rw [end115_4]; simpa using hhi) hlink

/-- `(116,3)`: 3 links, `[115/3, 58)`. -/
def ch116_3 : List Link :=
  [recLink Recs.r1381  -- closed 115/3..46
  , recLink Recs.r1382  -- closed 46..55
  , recLink Recs.r1383  -- closed 55..58
  ]

theorem ok116_3 : ChainOK (115, 3, false) ch116_3 = true := by decide
theorem end116_3 : finish (115, 3, false) ch116_3 = (58, 1, false) := by decide
theorem excluded_116_3 {q p : Int} (hlo : 115 * q ≤ p * 3) (hhi : p * 1 < 58 * q)
    (hlink : ∀ L ∈ ch116_3, L.covers q p → False) : False :=
  pair_excluded ok116_3 (by simpa using hlo) (by rw [end116_3]; simpa using hhi) hlink

/-- `(116,4)`: 9 links, `[115/4, 116/3)`. -/
def ch116_4 : List Link :=
  [recLink Recs.r654  -- closed 115/4..95/3
  , recLink Recs.r655  -- closed 95/3..67/2
  , recLink Recs.r656  -- closed 67/2..69/2
  , recLink Recs.r657  -- closed 69/2..141/4
  , recLink Recs.r658  -- closed 141/4..36
  , recLink Recs.r659  -- closed 36..73/2
  , recLink Recs.r660  -- closed 73/2..147/4
  , recLink Recs.r661  -- closed 147/4..37
  , recLink Recs.r662  -- closed 37..116/3
  ]

theorem ok116_4 : ChainOK (115, 4, false) ch116_4 = true := by decide
theorem end116_4 : finish (115, 4, false) ch116_4 = (116, 3, false) := by decide
theorem excluded_116_4 {q p : Int} (hlo : 115 * q ≤ p * 4) (hhi : p * 3 < 116 * q)
    (hlink : ∀ L ∈ ch116_4, L.covers q p → False) : False :=
  pair_excluded ok116_4 (by simpa using hlo) (by rw [end116_4]; simpa using hhi) hlink

/-- `(117,3)`: 3 links, `[116/3, 117/2)`. -/
def ch117_3 : List Link :=
  [recLink Recs.r1384  -- closed 116/3..185/4
  , recLink Recs.r1385  -- closed 185/4..56
  , recLink Recs.r1386  -- closed 56..117/2
  ]

theorem ok117_3 : ChainOK (116, 3, false) ch117_3 = true := by decide
theorem end117_3 : finish (116, 3, false) ch117_3 = (117, 2, false) := by decide
theorem excluded_117_3 {q p : Int} (hlo : 116 * q ≤ p * 3) (hhi : p * 2 < 117 * q)
    (hlink : ∀ L ∈ ch117_3, L.covers q p → False) : False :=
  pair_excluded ok117_3 (by simpa using hlo) (by rw [end117_3]; simpa using hhi) hlink

/-- `(117,4)`: 7 links, `[29, 39)`. -/
def ch117_4 : List Link :=
  [recLink Recs.r663  -- closed 29..127/4
  , recLink Recs.r664  -- closed 127/4..101/3
  , recLink Recs.r665  -- closed 101/3..35
  , recLink Recs.r666  -- closed 35..36
  , recLink Recs.r667  -- closed 36..73/2
  , recLink Recs.r668  -- closed 73/2..37
  , recLink Recs.r669  -- closed 37..39
  ]

theorem ok117_4 : ChainOK (29, 1, false) ch117_4 = true := by decide
theorem end117_4 : finish (29, 1, false) ch117_4 = (39, 1, false) := by decide
theorem excluded_117_4 {q p : Int} (hlo : 29 * q ≤ p * 1) (hhi : p * 1 < 39 * q)
    (hlink : ∀ L ∈ ch117_4, L.covers q p → False) : False :=
  pair_excluded ok117_4 (by simpa using hlo) (by rw [end117_4]; simpa using hhi) hlink

/-- `(118,3)`: 3 links, `[39, 59)`. -/
def ch118_3 : List Link :=
  [recLink Recs.r1387  -- closed 39..93/2
  , recLink Recs.r1388  -- closed 93/2..56
  , recLink Recs.r1389  -- closed 56..59
  ]

theorem ok118_3 : ChainOK (39, 1, false) ch118_3 = true := by decide
theorem end118_3 : finish (39, 1, false) ch118_3 = (59, 1, false) := by decide
theorem excluded_118_3 {q p : Int} (hlo : 39 * q ≤ p * 1) (hhi : p * 1 < 59 * q)
    (hlink : ∀ L ∈ ch118_3, L.covers q p → False) : False :=
  pair_excluded ok118_3 (by simpa using hlo) (by rw [end118_3]; simpa using hhi) hlink

/-- `(118,4)`: 7 links, `[117/4, 118/3)`. -/
def ch118_4 : List Link :=
  [recLink Recs.r670  -- closed 117/4..32
  , recLink Recs.r671  -- closed 32..135/4
  , recLink Recs.r672  -- closed 135/4..35
  , recLink Recs.r673  -- closed 35..36
  , recLink Recs.r674  -- closed 36..73/2
  , recLink Recs.r675  -- closed 73/2..37
  , recLink Recs.r676  -- closed 37..118/3
  ]

theorem ok118_4 : ChainOK (117, 4, false) ch118_4 = true := by decide
theorem end118_4 : finish (117, 4, false) ch118_4 = (118, 3, false) := by decide
theorem excluded_118_4 {q p : Int} (hlo : 117 * q ≤ p * 4) (hhi : p * 3 < 118 * q)
    (hlink : ∀ L ∈ ch118_4, L.covers q p → False) : False :=
  pair_excluded ok118_4 (by simpa using hlo) (by rw [end118_4]; simpa using hhi) hlink

/-- `(119,3)`: 3 links, `[118/3, 119/2)`. -/
def ch119_3 : List Link :=
  [recLink Recs.r1390  -- closed 118/3..47
  , recLink Recs.r1391  -- closed 47..113/2
  , recLink Recs.r1392  -- closed 113/2..119/2
  ]

theorem ok119_3 : ChainOK (118, 3, false) ch119_3 = true := by decide
theorem end119_3 : finish (118, 3, false) ch119_3 = (119, 2, false) := by decide
theorem excluded_119_3 {q p : Int} (hlo : 118 * q ≤ p * 3) (hhi : p * 2 < 119 * q)
    (hlink : ∀ L ∈ ch119_3, L.covers q p → False) : False :=
  pair_excluded ok119_3 (by simpa using hlo) (by rw [end119_3]; simpa using hhi) hlink

/-- `(119,4)`: 9 links, `[59/2, 119/3)`. -/
def ch119_4 : List Link :=
  [recLink Recs.r677  -- closed 59/2..97/3
  , recLink Recs.r678  -- closed 97/3..137/4
  , recLink Recs.r679  -- closed 137/4..71/2
  , recLink Recs.r680  -- closed 71/2..145/4
  , recLink Recs.r681  -- closed 145/4..37
  , recLink Recs.r682  -- closed 37..75/2
  , recLink Recs.r683  -- closed 75/2..151/4
  , recLink Recs.r684  -- closed 151/4..38
  , recLink Recs.r685  -- closed 38..119/3
  ]

theorem ok119_4 : ChainOK (59, 2, false) ch119_4 = true := by decide
theorem end119_4 : finish (59, 2, false) ch119_4 = (119, 3, false) := by decide
theorem excluded_119_4 {q p : Int} (hlo : 59 * q ≤ p * 2) (hhi : p * 3 < 119 * q)
    (hlink : ∀ L ∈ ch119_4, L.covers q p → False) : False :=
  pair_excluded ok119_4 (by simpa using hlo) (by rw [end119_4]; simpa using hhi) hlink

/-- `(120,3)`: 3 links, `[119/3, 60)`. -/
def ch120_3 : List Link :=
  [recLink Recs.r1393  -- closed 119/3..95/2
  , recLink Recs.r1394  -- closed 95/2..115/2
  , recLink Recs.r1395  -- closed 115/2..60
  ]

theorem ok120_3 : ChainOK (119, 3, false) ch120_3 = true := by decide
theorem end120_3 : finish (119, 3, false) ch120_3 = (60, 1, false) := by decide
theorem excluded_120_3 {q p : Int} (hlo : 119 * q ≤ p * 3) (hhi : p * 1 < 60 * q)
    (hlink : ∀ L ∈ ch120_3, L.covers q p → False) : False :=
  pair_excluded ok120_3 (by simpa using hlo) (by rw [end120_3]; simpa using hhi) hlink

/-- `(120,4)`: 7 links, `[119/4, 40)`. -/
def ch120_4 : List Link :=
  [recLink Recs.r686  -- closed 119/4..131/4
  , recLink Recs.r687  -- closed 131/4..104/3
  , recLink Recs.r688  -- closed 104/3..36
  , recLink Recs.r689  -- closed 36..37
  , recLink Recs.r690  -- closed 37..75/2
  , recLink Recs.r691  -- closed 75/2..38
  , recLink Recs.r692  -- closed 38..40
  ]

theorem ok120_4 : ChainOK (119, 4, false) ch120_4 = true := by decide
theorem end120_4 : finish (119, 4, false) ch120_4 = (40, 1, false) := by decide
theorem excluded_120_4 {q p : Int} (hlo : 119 * q ≤ p * 4) (hhi : p * 1 < 40 * q)
    (hlink : ∀ L ∈ ch120_4, L.covers q p → False) : False :=
  pair_excluded ok120_4 (by simpa using hlo) (by rw [end120_4]; simpa using hhi) hlink

/-- `(121,3)`: 3 links, `[40, 121/2)`. -/
def ch121_3 : List Link :=
  [recLink Recs.r1396  -- closed 40..143/3
  , recLink Recs.r1397  -- closed 143/3..115/2
  , recLink Recs.r1398  -- closed 115/2..121/2
  ]

theorem ok121_3 : ChainOK (40, 1, false) ch121_3 = true := by decide
theorem end121_3 : finish (40, 1, false) ch121_3 = (121, 2, false) := by decide
theorem excluded_121_3 {q p : Int} (hlo : 40 * q ≤ p * 1) (hhi : p * 2 < 121 * q)
    (hlink : ∀ L ∈ ch121_3, L.covers q p → False) : False :=
  pair_excluded ok121_3 (by simpa using hlo) (by rw [end121_3]; simpa using hhi) hlink

/-- `(121,4)`: 7 links, `[30, 121/3)`. -/
def ch121_4 : List Link :=
  [recLink Recs.r693  -- closed 30..33
  , recLink Recs.r694  -- closed 33..139/4
  , recLink Recs.r695  -- closed 139/4..36
  , recLink Recs.r696  -- closed 36..37
  , recLink Recs.r697  -- closed 37..75/2
  , recLink Recs.r698  -- closed 75/2..38
  , recLink Recs.r699  -- closed 38..121/3
  ]

theorem ok121_4 : ChainOK (30, 1, false) ch121_4 = true := by decide
theorem end121_4 : finish (30, 1, false) ch121_4 = (121, 3, false) := by decide
theorem excluded_121_4 {q p : Int} (hlo : 30 * q ≤ p * 1) (hhi : p * 3 < 121 * q)
    (hlink : ∀ L ∈ ch121_4, L.covers q p → False) : False :=
  pair_excluded ok121_4 (by simpa using hlo) (by rw [end121_4]; simpa using hhi) hlink

/-- `(122,3)`: 3 links, `[121/3, 61)`. -/
def ch122_3 : List Link :=
  [recLink Recs.r1399  -- closed 121/3..97/2
  , recLink Recs.r1400  -- closed 97/2..59
  , recLink Recs.r1401  -- closed 59..61
  ]

theorem ok122_3 : ChainOK (121, 3, false) ch122_3 = true := by decide
theorem end122_3 : finish (121, 3, false) ch122_3 = (61, 1, false) := by decide
theorem excluded_122_3 {q p : Int} (hlo : 121 * q ≤ p * 3) (hhi : p * 1 < 61 * q)
    (hlink : ∀ L ∈ ch122_3, L.covers q p → False) : False :=
  pair_excluded ok122_3 (by simpa using hlo) (by rw [end122_3]; simpa using hhi) hlink

/-- `(122,4)`: 9 links, `[121/4, 122/3)`. -/
def ch122_4 : List Link :=
  [recLink Recs.r700  -- closed 121/4..133/4
  , recLink Recs.r701  -- closed 133/4..141/4
  , recLink Recs.r702  -- closed 141/4..73/2
  , recLink Recs.r703  -- closed 73/2..149/4
  , recLink Recs.r704  -- closed 149/4..38
  , recLink Recs.r705  -- closed 38..77/2
  , recLink Recs.r706  -- closed 77/2..155/4
  , recLink Recs.r707  -- closed 155/4..39
  , recLink Recs.r708  -- closed 39..122/3
  ]

theorem ok122_4 : ChainOK (121, 4, false) ch122_4 = true := by decide
theorem end122_4 : finish (121, 4, false) ch122_4 = (122, 3, false) := by decide
theorem excluded_122_4 {q p : Int} (hlo : 121 * q ≤ p * 4) (hhi : p * 3 < 122 * q)
    (hlink : ∀ L ∈ ch122_4, L.covers q p → False) : False :=
  pair_excluded ok122_4 (by simpa using hlo) (by rw [end122_4]; simpa using hhi) hlink

/-- `(123,3)`: 3 links, `[122/3, 123/2)`. -/
def ch123_3 : List Link :=
  [recLink Recs.r1402  -- closed 122/3..195/4
  , recLink Recs.r1403  -- closed 195/4..164/3
  , recLink Recs.r1404  -- closed 164/3..123/2
  ]

theorem ok123_3 : ChainOK (122, 3, false) ch123_3 = true := by decide
theorem end123_3 : finish (122, 3, false) ch123_3 = (123, 2, false) := by decide
theorem excluded_123_3 {q p : Int} (hlo : 122 * q ≤ p * 3) (hhi : p * 2 < 123 * q)
    (hlink : ∀ L ∈ ch123_3, L.covers q p → False) : False :=
  pair_excluded ok123_3 (by simpa using hlo) (by rw [end123_3]; simpa using hhi) hlink

/-- `(123,4)`: 8 links, `[61/2, 41)`. -/
def ch123_4 : List Link :=
  [recLink Recs.r709  -- closed 61/2..67/2
  , recLink Recs.r710  -- closed 67/2..106/3
  , recLink Recs.r711  -- closed 106/3..110/3
  , recLink Recs.r712  -- closed 110/3..113/3
  , recLink Recs.r713  -- closed 113/3..115/3
  , recLink Recs.r714  -- closed 115/3..116/3
  , recLink Recs.r715  -- closed 116/3..39
  , recLink Recs.r716  -- closed 39..41
  ]

theorem ok123_4 : ChainOK (61, 2, false) ch123_4 = true := by decide
theorem end123_4 : finish (61, 2, false) ch123_4 = (41, 1, false) := by decide
theorem excluded_123_4 {q p : Int} (hlo : 61 * q ≤ p * 2) (hhi : p * 1 < 41 * q)
    (hlink : ∀ L ∈ ch123_4, L.covers q p → False) : False :=
  pair_excluded ok123_4 (by simpa using hlo) (by rw [end123_4]; simpa using hhi) hlink

/-- `(124,3)`: 3 links, `[41, 62)`. -/
def ch124_3 : List Link :=
  [recLink Recs.r1405  -- closed 41..49
  , recLink Recs.r1406  -- closed 49..59
  , recLink Recs.r1407  -- closed 59..62
  ]

theorem ok124_3 : ChainOK (41, 1, false) ch124_3 = true := by decide
theorem end124_3 : finish (41, 1, false) ch124_3 = (62, 1, false) := by decide
theorem excluded_124_3 {q p : Int} (hlo : 41 * q ≤ p * 1) (hhi : p * 1 < 62 * q)
    (hlink : ∀ L ∈ ch124_3, L.covers q p → False) : False :=
  pair_excluded ok124_3 (by simpa using hlo) (by rw [end124_3]; simpa using hhi) hlink

/-- `(124,4)`: 7 links, `[123/4, 124/3)`. -/
def ch124_4 : List Link :=
  [recLink Recs.r717  -- closed 123/4..34
  , recLink Recs.r718  -- closed 34..143/4
  , recLink Recs.r719  -- closed 143/4..37
  , recLink Recs.r720  -- closed 37..38
  , recLink Recs.r721  -- closed 38..77/2
  , recLink Recs.r722  -- closed 77/2..39
  , recLink Recs.r723  -- closed 39..124/3
  ]

theorem ok124_4 : ChainOK (123, 4, false) ch124_4 = true := by decide
theorem end124_4 : finish (123, 4, false) ch124_4 = (124, 3, false) := by decide
theorem excluded_124_4 {q p : Int} (hlo : 123 * q ≤ p * 4) (hhi : p * 3 < 124 * q)
    (hlink : ∀ L ∈ ch124_4, L.covers q p → False) : False :=
  pair_excluded ok124_4 (by simpa using hlo) (by rw [end124_4]; simpa using hhi) hlink

/-- `(125,3)`: 3 links, `[124/3, 125/2)`. -/
def ch125_3 : List Link :=
  [recLink Recs.r1408  -- closed 124/3..149/3
  , recLink Recs.r1409  -- closed 149/3..60
  , recLink Recs.r1410  -- closed 60..125/2
  ]

theorem ok125_3 : ChainOK (124, 3, false) ch125_3 = true := by decide
theorem end125_3 : finish (124, 3, false) ch125_3 = (125, 2, false) := by decide
theorem excluded_125_3 {q p : Int} (hlo : 124 * q ≤ p * 3) (hhi : p * 2 < 125 * q)
    (hlink : ∀ L ∈ ch125_3, L.covers q p → False) : False :=
  pair_excluded ok125_3 (by simpa using hlo) (by rw [end125_3]; simpa using hhi) hlink

/-- `(125,4)`: 9 links, `[31, 125/3)`. -/
def ch125_4 : List Link :=
  [recLink Recs.r724  -- closed 31..34
  , recLink Recs.r725  -- closed 34..36
  , recLink Recs.r726  -- closed 36..149/4
  , recLink Recs.r727  -- closed 149/4..153/4
  , recLink Recs.r728  -- closed 153/4..39
  , recLink Recs.r729  -- closed 39..79/2
  , recLink Recs.r730  -- closed 79/2..159/4
  , recLink Recs.r731  -- closed 159/4..40
  , recLink Recs.r732  -- closed 40..125/3
  ]

theorem ok125_4 : ChainOK (31, 1, false) ch125_4 = true := by decide
theorem end125_4 : finish (31, 1, false) ch125_4 = (125, 3, false) := by decide
theorem excluded_125_4 {q p : Int} (hlo : 31 * q ≤ p * 1) (hhi : p * 3 < 125 * q)
    (hlink : ∀ L ∈ ch125_4, L.covers q p → False) : False :=
  pair_excluded ok125_4 (by simpa using hlo) (by rw [end125_4]; simpa using hhi) hlink

/-- `(126,3)`: 3 links, `[125/3, 63)`. -/
def ch126_3 : List Link :=
  [recLink Recs.r1411  -- closed 125/3..50
  , recLink Recs.r1412  -- closed 50..60
  , recLink Recs.r1413  -- closed 60..63
  ]

theorem ok126_3 : ChainOK (125, 3, false) ch126_3 = true := by decide
theorem end126_3 : finish (125, 3, false) ch126_3 = (63, 1, false) := by decide
theorem excluded_126_3 {q p : Int} (hlo : 125 * q ≤ p * 3) (hhi : p * 1 < 63 * q)
    (hlink : ∀ L ∈ ch126_3, L.covers q p → False) : False :=
  pair_excluded ok126_3 (by simpa using hlo) (by rw [end126_3]; simpa using hhi) hlink

/-- `(126,4)`: 8 links, `[125/4, 42)`. -/
def ch126_4 : List Link :=
  [recLink Recs.r733  -- closed 125/4..103/3
  , recLink Recs.r734  -- closed 103/3..109/3
  , recLink Recs.r735  -- closed 109/3..113/3
  , recLink Recs.r736  -- closed 113/3..116/3
  , recLink Recs.r737  -- closed 116/3..118/3
  , recLink Recs.r738  -- closed 118/3..119/3
  , recLink Recs.r739  -- closed 119/3..40
  , recLink Recs.r740  -- closed 40..42
  ]

theorem ok126_4 : ChainOK (125, 4, false) ch126_4 = true := by decide
theorem end126_4 : finish (125, 4, false) ch126_4 = (42, 1, false) := by decide
theorem excluded_126_4 {q p : Int} (hlo : 125 * q ≤ p * 4) (hhi : p * 1 < 42 * q)
    (hlink : ∀ L ∈ ch126_4, L.covers q p → False) : False :=
  pair_excluded ok126_4 (by simpa using hlo) (by rw [end126_4]; simpa using hhi) hlink

/-- `(127,3)`: 3 links, `[42, 127/2)`. -/
def ch127_3 : List Link :=
  [recLink Recs.r1414  -- closed 42..50
  , recLink Recs.r1415  -- closed 50..60
  , recLink Recs.r1416  -- closed 60..127/2
  ]

theorem ok127_3 : ChainOK (42, 1, false) ch127_3 = true := by decide
theorem end127_3 : finish (42, 1, false) ch127_3 = (127, 2, false) := by decide
theorem excluded_127_3 {q p : Int} (hlo : 42 * q ≤ p * 1) (hhi : p * 2 < 127 * q)
    (hlink : ∀ L ∈ ch127_3, L.covers q p → False) : False :=
  pair_excluded ok127_3 (by simpa using hlo) (by rw [end127_3]; simpa using hhi) hlink

/-- `(127,4)`: 7 links, `[63/2, 127/3)`. -/
def ch127_4 : List Link :=
  [recLink Recs.r741  -- closed 63/2..69/2
  , recLink Recs.r742  -- closed 69/2..73/2
  , recLink Recs.r743  -- closed 73/2..151/4
  , recLink Recs.r744  -- closed 151/4..155/4
  , recLink Recs.r745  -- closed 155/4..79/2
  , recLink Recs.r746  -- closed 79/2..40
  , recLink Recs.r747  -- closed 40..127/3
  ]

theorem ok127_4 : ChainOK (63, 2, false) ch127_4 = true := by decide
theorem end127_4 : finish (63, 2, false) ch127_4 = (127, 3, false) := by decide
theorem excluded_127_4 {q p : Int} (hlo : 63 * q ≤ p * 2) (hhi : p * 3 < 127 * q)
    (hlink : ∀ L ∈ ch127_4, L.covers q p → False) : False :=
  pair_excluded ok127_4 (by simpa using hlo) (by rw [end127_4]; simpa using hhi) hlink

/-- `(128,3)`: 3 links, `[127/3, 64)`. -/
def ch128_3 : List Link :=
  [recLink Recs.r1417  -- closed 127/3..51
  , recLink Recs.r1418  -- closed 51..123/2
  , recLink Recs.r1419  -- closed 123/2..64
  ]

theorem ok128_3 : ChainOK (127, 3, false) ch128_3 = true := by decide
theorem end128_3 : finish (127, 3, false) ch128_3 = (64, 1, false) := by decide
theorem excluded_128_3 {q p : Int} (hlo : 127 * q ≤ p * 3) (hhi : p * 1 < 64 * q)
    (hlink : ∀ L ∈ ch128_3, L.covers q p → False) : False :=
  pair_excluded ok128_3 (by simpa using hlo) (by rw [end128_3]; simpa using hhi) hlink

/-- `(129,3)`: 3 links, `[128/3, 129/2)`. -/
def ch129_3 : List Link :=
  [recLink Recs.r1420  -- closed 128/3..51
  , recLink Recs.r1421  -- closed 51..123/2
  , recLink Recs.r1422  -- closed 123/2..129/2
  ]

theorem ok129_3 : ChainOK (128, 3, false) ch129_3 = true := by decide
theorem end129_3 : finish (128, 3, false) ch129_3 = (129, 2, false) := by decide
theorem excluded_129_3 {q p : Int} (hlo : 128 * q ≤ p * 3) (hhi : p * 2 < 129 * q)
    (hlink : ∀ L ∈ ch129_3, L.covers q p → False) : False :=
  pair_excluded ok129_3 (by simpa using hlo) (by rw [end129_3]; simpa using hhi) hlink

/-- `(130,3)`: 3 links, `[43, 65)`. -/
def ch130_3 : List Link :=
  [recLink Recs.r1423  -- closed 43..154/3
  , recLink Recs.r1424  -- closed 154/3..125/2
  , recLink Recs.r1425  -- closed 125/2..65
  ]

theorem ok130_3 : ChainOK (43, 1, false) ch130_3 = true := by decide
theorem end130_3 : finish (43, 1, false) ch130_3 = (65, 1, false) := by decide
theorem excluded_130_3 {q p : Int} (hlo : 43 * q ≤ p * 1) (hhi : p * 1 < 65 * q)
    (hlink : ∀ L ∈ ch130_3, L.covers q p → False) : False :=
  pair_excluded ok130_3 (by simpa using hlo) (by rw [end130_3]; simpa using hhi) hlink

/-- `(131,3)`: 3 links, `[130/3, 131/2)`. -/
def ch131_3 : List Link :=
  [recLink Recs.r1426  -- closed 130/3..52
  , recLink Recs.r1427  -- closed 52..188/3
  , recLink Recs.r1428  -- closed 188/3..131/2
  ]

theorem ok131_3 : ChainOK (130, 3, false) ch131_3 = true := by decide
theorem end131_3 : finish (130, 3, false) ch131_3 = (131, 2, false) := by decide
theorem excluded_131_3 {q p : Int} (hlo : 130 * q ≤ p * 3) (hhi : p * 2 < 131 * q)
    (hlink : ∀ L ∈ ch131_3, L.covers q p → False) : False :=
  pair_excluded ok131_3 (by simpa using hlo) (by rw [end131_3]; simpa using hhi) hlink

/-- `(132,3)`: 3 links, `[131/3, 66)`. -/
def ch132_3 : List Link :=
  [recLink Recs.r1429  -- closed 131/3..105/2
  , recLink Recs.r1430  -- closed 105/2..64
  , recLink Recs.r1431  -- closed 64..66
  ]

theorem ok132_3 : ChainOK (131, 3, false) ch132_3 = true := by decide
theorem end132_3 : finish (131, 3, false) ch132_3 = (66, 1, false) := by decide
theorem excluded_132_3 {q p : Int} (hlo : 131 * q ≤ p * 3) (hhi : p * 1 < 66 * q)
    (hlink : ∀ L ∈ ch132_3, L.covers q p → False) : False :=
  pair_excluded ok132_3 (by simpa using hlo) (by rw [end132_3]; simpa using hhi) hlink

/-- `(133,3)`: 3 links, `[44, 133/2)`. -/
def ch133_3 : List Link :=
  [recLink Recs.r1432  -- closed 44..105/2
  , recLink Recs.r1433  -- closed 105/2..64
  , recLink Recs.r1434  -- closed 64..133/2
  ]

theorem ok133_3 : ChainOK (44, 1, false) ch133_3 = true := by decide
theorem end133_3 : finish (44, 1, false) ch133_3 = (133, 2, false) := by decide
theorem excluded_133_3 {q p : Int} (hlo : 44 * q ≤ p * 1) (hhi : p * 2 < 133 * q)
    (hlink : ∀ L ∈ ch133_3, L.covers q p → False) : False :=
  pair_excluded ok133_3 (by simpa using hlo) (by rw [end133_3]; simpa using hhi) hlink

/-- `(134,3)`: 3 links, `[133/3, 67)`. -/
def ch134_3 : List Link :=
  [recLink Recs.r1435  -- closed 133/3..160/3
  , recLink Recs.r1436  -- closed 160/3..65
  , recLink Recs.r1437  -- closed 65..67
  ]

theorem ok134_3 : ChainOK (133, 3, false) ch134_3 = true := by decide
theorem end134_3 : finish (133, 3, false) ch134_3 = (67, 1, false) := by decide
theorem excluded_134_3 {q p : Int} (hlo : 133 * q ≤ p * 3) (hhi : p * 1 < 67 * q)
    (hlink : ∀ L ∈ ch134_3, L.covers q p → False) : False :=
  pair_excluded ok134_3 (by simpa using hlo) (by rw [end134_3]; simpa using hhi) hlink

/-- `(135,3)`: 3 links, `[134/3, 135/2)`. -/
def ch135_3 : List Link :=
  [recLink Recs.r1438  -- closed 134/3..161/3
  , recLink Recs.r1439  -- closed 161/3..65
  , recLink Recs.r1440  -- closed 65..135/2
  ]

theorem ok135_3 : ChainOK (134, 3, false) ch135_3 = true := by decide
theorem end135_3 : finish (134, 3, false) ch135_3 = (135, 2, false) := by decide
theorem excluded_135_3 {q p : Int} (hlo : 134 * q ≤ p * 3) (hhi : p * 2 < 135 * q)
    (hlink : ∀ L ∈ ch135_3, L.covers q p → False) : False :=
  pair_excluded ok135_3 (by simpa using hlo) (by rw [end135_3]; simpa using hhi) hlink

/-- `(136,3)`: 3 links, `[45, 68)`. -/
def ch136_3 : List Link :=
  [recLink Recs.r1441  -- closed 45..54
  , recLink Recs.r1442  -- closed 54..65
  , recLink Recs.r1443  -- closed 65..68
  ]

theorem ok136_3 : ChainOK (45, 1, false) ch136_3 = true := by decide
theorem end136_3 : finish (45, 1, false) ch136_3 = (68, 1, false) := by decide
theorem excluded_136_3 {q p : Int} (hlo : 45 * q ≤ p * 1) (hhi : p * 1 < 68 * q)
    (hlink : ∀ L ∈ ch136_3, L.covers q p → False) : False :=
  pair_excluded ok136_3 (by simpa using hlo) (by rw [end136_3]; simpa using hhi) hlink

/-- `(137,3)`: 3 links, `[136/3, 137/2)`. -/
def ch137_3 : List Link :=
  [recLink Recs.r1444  -- closed 136/3..109/2
  , recLink Recs.r1445  -- closed 109/2..199/3
  , recLink Recs.r1446  -- closed 199/3..137/2
  ]

theorem ok137_3 : ChainOK (136, 3, false) ch137_3 = true := by decide
theorem end137_3 : finish (136, 3, false) ch137_3 = (137, 2, false) := by decide
theorem excluded_137_3 {q p : Int} (hlo : 136 * q ≤ p * 3) (hhi : p * 2 < 137 * q)
    (hlink : ∀ L ∈ ch137_3, L.covers q p → False) : False :=
  pair_excluded ok137_3 (by simpa using hlo) (by rw [end137_3]; simpa using hhi) hlink

/-- `(138,3)`: 3 links, `[137/3, 69)`. -/
def ch138_3 : List Link :=
  [recLink Recs.r1447  -- closed 137/3..55
  , recLink Recs.r1448  -- closed 55..133/2
  , recLink Recs.r1449  -- closed 133/2..69
  ]

theorem ok138_3 : ChainOK (137, 3, false) ch138_3 = true := by decide
theorem end138_3 : finish (137, 3, false) ch138_3 = (69, 1, false) := by decide
theorem excluded_138_3 {q p : Int} (hlo : 137 * q ≤ p * 3) (hhi : p * 1 < 69 * q)
    (hlink : ∀ L ∈ ch138_3, L.covers q p → False) : False :=
  pair_excluded ok138_3 (by simpa using hlo) (by rw [end138_3]; simpa using hhi) hlink

/-- `(139,3)`: 3 links, `[46, 139/2)`. -/
def ch139_3 : List Link :=
  [recLink Recs.r1450  -- closed 46..55
  , recLink Recs.r1451  -- closed 55..133/2
  , recLink Recs.r1452  -- closed 133/2..139/2
  ]

theorem ok139_3 : ChainOK (46, 1, false) ch139_3 = true := by decide
theorem end139_3 : finish (46, 1, false) ch139_3 = (139, 2, false) := by decide
theorem excluded_139_3 {q p : Int} (hlo : 46 * q ≤ p * 1) (hhi : p * 2 < 139 * q)
    (hlink : ∀ L ∈ ch139_3, L.covers q p → False) : False :=
  pair_excluded ok139_3 (by simpa using hlo) (by rw [end139_3]; simpa using hhi) hlink

/-- `(140,3)`: 3 links, `[139/3, 70)`. -/
def ch140_3 : List Link :=
  [recLink Recs.r1453  -- closed 139/3..56
  , recLink Recs.r1454  -- closed 56..68
  , recLink Recs.r1455  -- closed 68..70
  ]

theorem ok140_3 : ChainOK (139, 3, false) ch140_3 = true := by decide
theorem end140_3 : finish (139, 3, false) ch140_3 = (70, 1, false) := by decide
theorem excluded_140_3 {q p : Int} (hlo : 139 * q ≤ p * 3) (hhi : p * 1 < 70 * q)
    (hlink : ∀ L ∈ ch140_3, L.covers q p → False) : False :=
  pair_excluded ok140_3 (by simpa using hlo) (by rw [end140_3]; simpa using hhi) hlink

/-- `(141,3)`: 3 links, `[140/3, 141/2)`. -/
def ch141_3 : List Link :=
  [recLink Recs.r1456  -- closed 140/3..56
  , recLink Recs.r1457  -- closed 56..203/3
  , recLink Recs.r1458  -- closed 203/3..141/2
  ]

theorem ok141_3 : ChainOK (140, 3, false) ch141_3 = true := by decide
theorem end141_3 : finish (140, 3, false) ch141_3 = (141, 2, false) := by decide
theorem excluded_141_3 {q p : Int} (hlo : 140 * q ≤ p * 3) (hhi : p * 2 < 141 * q)
    (hlink : ∀ L ∈ ch141_3, L.covers q p → False) : False :=
  pair_excluded ok141_3 (by simpa using hlo) (by rw [end141_3]; simpa using hhi) hlink

/-- `(142,3)`: 3 links, `[47, 71)`. -/
def ch142_3 : List Link :=
  [recLink Recs.r1459  -- closed 47..225/4
  , recLink Recs.r1460  -- closed 225/4..206/3
  , recLink Recs.r1461  -- closed 206/3..71
  ]

theorem ok142_3 : ChainOK (47, 1, false) ch142_3 = true := by decide
theorem end142_3 : finish (47, 1, false) ch142_3 = (71, 1, false) := by decide
theorem excluded_142_3 {q p : Int} (hlo : 47 * q ≤ p * 1) (hhi : p * 1 < 71 * q)
    (hlink : ∀ L ∈ ch142_3, L.covers q p → False) : False :=
  pair_excluded ok142_3 (by simpa using hlo) (by rw [end142_3]; simpa using hhi) hlink

/-- `(143,3)`: 3 links, `[142/3, 143/2)`. -/
def ch143_3 : List Link :=
  [recLink Recs.r1462  -- closed 142/3..57
  , recLink Recs.r1463  -- closed 57..69
  , recLink Recs.r1464  -- closed 69..143/2
  ]

theorem ok143_3 : ChainOK (142, 3, false) ch143_3 = true := by decide
theorem end143_3 : finish (142, 3, false) ch143_3 = (143, 2, false) := by decide
theorem excluded_143_3 {q p : Int} (hlo : 142 * q ≤ p * 3) (hhi : p * 2 < 143 * q)
    (hlink : ∀ L ∈ ch143_3, L.covers q p → False) : False :=
  pair_excluded ok143_3 (by simpa using hlo) (by rw [end143_3]; simpa using hhi) hlink

/-- `(144,3)`: 3 links, `[143/3, 72)`. -/
def ch144_3 : List Link :=
  [recLink Recs.r1465  -- closed 143/3..172/3
  , recLink Recs.r1466  -- closed 172/3..70
  , recLink Recs.r1467  -- closed 70..72
  ]

theorem ok144_3 : ChainOK (143, 3, false) ch144_3 = true := by decide
theorem end144_3 : finish (143, 3, false) ch144_3 = (72, 1, false) := by decide
theorem excluded_144_3 {q p : Int} (hlo : 143 * q ≤ p * 3) (hhi : p * 1 < 72 * q)
    (hlink : ∀ L ∈ ch144_3, L.covers q p → False) : False :=
  pair_excluded ok144_3 (by simpa using hlo) (by rw [end144_3]; simpa using hhi) hlink

/-- `(145,3)`: 3 links, `[48, 145/2)`. -/
def ch145_3 : List Link :=
  [recLink Recs.r1468  -- closed 48..115/2
  , recLink Recs.r1469  -- closed 115/2..70
  , recLink Recs.r1470  -- closed 70..145/2
  ]

theorem ok145_3 : ChainOK (48, 1, false) ch145_3 = true := by decide
theorem end145_3 : finish (48, 1, false) ch145_3 = (145, 2, false) := by decide
theorem excluded_145_3 {q p : Int} (hlo : 48 * q ≤ p * 1) (hhi : p * 2 < 145 * q)
    (hlink : ∀ L ∈ ch145_3, L.covers q p → False) : False :=
  pair_excluded ok145_3 (by simpa using hlo) (by rw [end145_3]; simpa using hhi) hlink

/-- `(146,3)`: 3 links, `[145/3, 73)`. -/
def ch146_3 : List Link :=
  [recLink Recs.r1471  -- closed 145/3..233/4
  , recLink Recs.r1472  -- closed 233/4..71
  , recLink Recs.r1473  -- closed 71..73
  ]

theorem ok146_3 : ChainOK (145, 3, false) ch146_3 = true := by decide
theorem end146_3 : finish (145, 3, false) ch146_3 = (73, 1, false) := by decide
theorem excluded_146_3 {q p : Int} (hlo : 145 * q ≤ p * 3) (hhi : p * 1 < 73 * q)
    (hlink : ∀ L ∈ ch146_3, L.covers q p → False) : False :=
  pair_excluded ok146_3 (by simpa using hlo) (by rw [end146_3]; simpa using hhi) hlink

/-- `(147,3)`: 3 links, `[146/3, 147/2)`. -/
def ch147_3 : List Link :=
  [recLink Recs.r1474  -- closed 146/3..117/2
  , recLink Recs.r1475  -- closed 117/2..214/3
  , recLink Recs.r1476  -- closed 214/3..147/2
  ]

theorem ok147_3 : ChainOK (146, 3, false) ch147_3 = true := by decide
theorem end147_3 : finish (146, 3, false) ch147_3 = (147, 2, false) := by decide
theorem excluded_147_3 {q p : Int} (hlo : 146 * q ≤ p * 3) (hhi : p * 2 < 147 * q)
    (hlink : ∀ L ∈ ch147_3, L.covers q p → False) : False :=
  pair_excluded ok147_3 (by simpa using hlo) (by rw [end147_3]; simpa using hhi) hlink

/-- `(148,3)`: 3 links, `[49, 74)`. -/
def ch148_3 : List Link :=
  [recLink Recs.r1477  -- closed 49..235/4
  , recLink Recs.r1478  -- closed 235/4..66
  , recLink Recs.r1479  -- closed 66..74
  ]

theorem ok148_3 : ChainOK (49, 1, false) ch148_3 = true := by decide
theorem end148_3 : finish (49, 1, false) ch148_3 = (74, 1, false) := by decide
theorem excluded_148_3 {q p : Int} (hlo : 49 * q ≤ p * 1) (hhi : p * 1 < 74 * q)
    (hlink : ∀ L ∈ ch148_3, L.covers q p → False) : False :=
  pair_excluded ok148_3 (by simpa using hlo) (by rw [end148_3]; simpa using hhi) hlink

/-- `(149,3)`: 3 links, `[148/3, 149/2)`. -/
def ch149_3 : List Link :=
  [recLink Recs.r1480  -- closed 148/3..119/2
  , recLink Recs.r1481  -- closed 119/2..145/2
  , recLink Recs.r1482  -- closed 145/2..149/2
  ]

theorem ok149_3 : ChainOK (148, 3, false) ch149_3 = true := by decide
theorem end149_3 : finish (148, 3, false) ch149_3 = (149, 2, false) := by decide
theorem excluded_149_3 {q p : Int} (hlo : 148 * q ≤ p * 3) (hhi : p * 2 < 149 * q)
    (hlink : ∀ L ∈ ch149_3, L.covers q p → False) : False :=
  pair_excluded ok149_3 (by simpa using hlo) (by rw [end149_3]; simpa using hhi) hlink

/-- `(150,3)`: 3 links, `[149/3, 75)`. -/
def ch150_3 : List Link :=
  [recLink Recs.r1483  -- closed 149/3..60
  , recLink Recs.r1484  -- closed 60..73
  , recLink Recs.r1485  -- closed 73..75
  ]

theorem ok150_3 : ChainOK (149, 3, false) ch150_3 = true := by decide
theorem end150_3 : finish (149, 3, false) ch150_3 = (75, 1, false) := by decide
theorem excluded_150_3 {q p : Int} (hlo : 149 * q ≤ p * 3) (hhi : p * 1 < 75 * q)
    (hlink : ∀ L ∈ ch150_3, L.covers q p → False) : False :=
  pair_excluded ok150_3 (by simpa using hlo) (by rw [end150_3]; simpa using hhi) hlink

/-- `(151,3)`: 3 links, `[50, 151/2)`. -/
def ch151_3 : List Link :=
  [recLink Recs.r1486  -- closed 50..60
  , recLink Recs.r1487  -- closed 60..218/3
  , recLink Recs.r1488  -- closed 218/3..151/2
  ]

theorem ok151_3 : ChainOK (50, 1, false) ch151_3 = true := by decide
theorem end151_3 : finish (50, 1, false) ch151_3 = (151, 2, false) := by decide
theorem excluded_151_3 {q p : Int} (hlo : 50 * q ≤ p * 1) (hhi : p * 2 < 151 * q)
    (hlink : ∀ L ∈ ch151_3, L.covers q p → False) : False :=
  pair_excluded ok151_3 (by simpa using hlo) (by rw [end151_3]; simpa using hhi) hlink

/-- `(152,3)`: 3 links, `[151/3, 76)`. -/
def ch152_3 : List Link :=
  [recLink Recs.r1489  -- closed 151/3..243/4
  , recLink Recs.r1490  -- closed 243/4..205/3
  , recLink Recs.r1491  -- closed 205/3..76
  ]

theorem ok152_3 : ChainOK (151, 3, false) ch152_3 = true := by decide
theorem end152_3 : finish (151, 3, false) ch152_3 = (76, 1, false) := by decide
theorem excluded_152_3 {q p : Int} (hlo : 151 * q ≤ p * 3) (hhi : p * 1 < 76 * q)
    (hlink : ∀ L ∈ ch152_3, L.covers q p → False) : False :=
  pair_excluded ok152_3 (by simpa using hlo) (by rw [end152_3]; simpa using hhi) hlink

/-- `(153,3)`: 3 links, `[152/3, 153/2)`. -/
def ch153_3 : List Link :=
  [recLink Recs.r1492  -- closed 152/3..61
  , recLink Recs.r1493  -- closed 61..74
  , recLink Recs.r1494  -- closed 74..153/2
  ]

theorem ok153_3 : ChainOK (152, 3, false) ch153_3 = true := by decide
theorem end153_3 : finish (152, 3, false) ch153_3 = (153, 2, false) := by decide
theorem excluded_153_3 {q p : Int} (hlo : 152 * q ≤ p * 3) (hhi : p * 2 < 153 * q)
    (hlink : ∀ L ∈ ch153_3, L.covers q p → False) : False :=
  pair_excluded ok153_3 (by simpa using hlo) (by rw [end153_3]; simpa using hhi) hlink

/-- `(154,3)`: 3 links, `[51, 77)`. -/
def ch154_3 : List Link :=
  [recLink Recs.r1495  -- closed 51..61
  , recLink Recs.r1496  -- closed 61..74
  , recLink Recs.r1497  -- closed 74..77
  ]

theorem ok154_3 : ChainOK (51, 1, false) ch154_3 = true := by decide
theorem end154_3 : finish (51, 1, false) ch154_3 = (77, 1, false) := by decide
theorem excluded_154_3 {q p : Int} (hlo : 51 * q ≤ p * 1) (hhi : p * 1 < 77 * q)
    (hlink : ∀ L ∈ ch154_3, L.covers q p → False) : False :=
  pair_excluded ok154_3 (by simpa using hlo) (by rw [end154_3]; simpa using hhi) hlink

/-- `(155,3)`: 3 links, `[154/3, 155/2)`. -/
def ch155_3 : List Link :=
  [recLink Recs.r1498  -- closed 154/3..62
  , recLink Recs.r1499  -- closed 62..75
  , recLink Recs.r1500  -- closed 75..155/2
  ]

theorem ok155_3 : ChainOK (154, 3, false) ch155_3 = true := by decide
theorem end155_3 : finish (154, 3, false) ch155_3 = (155, 2, false) := by decide
theorem excluded_155_3 {q p : Int} (hlo : 154 * q ≤ p * 3) (hhi : p * 2 < 155 * q)
    (hlink : ∀ L ∈ ch155_3, L.covers q p → False) : False :=
  pair_excluded ok155_3 (by simpa using hlo) (by rw [end155_3]; simpa using hhi) hlink

/-- `(156,3)`: 3 links, `[155/3, 78)`. -/
def ch156_3 : List Link :=
  [recLink Recs.r1501  -- closed 155/3..249/4
  , recLink Recs.r1502  -- closed 249/4..76
  , recLink Recs.r1503  -- closed 76..78
  ]

theorem ok156_3 : ChainOK (155, 3, false) ch156_3 = true := by decide
theorem end156_3 : finish (155, 3, false) ch156_3 = (78, 1, false) := by decide
theorem excluded_156_3 {q p : Int} (hlo : 155 * q ≤ p * 3) (hhi : p * 1 < 78 * q)
    (hlink : ∀ L ∈ ch156_3, L.covers q p → False) : False :=
  pair_excluded ok156_3 (by simpa using hlo) (by rw [end156_3]; simpa using hhi) hlink

/-- `(157,3)`: 3 links, `[52, 157/2)`. -/
def ch157_3 : List Link :=
  [recLink Recs.r1504  -- closed 52..125/2
  , recLink Recs.r1505  -- closed 125/2..229/3
  , recLink Recs.r1506  -- closed 229/3..157/2
  ]

theorem ok157_3 : ChainOK (52, 1, false) ch157_3 = true := by decide
theorem end157_3 : finish (52, 1, false) ch157_3 = (157, 2, false) := by decide
theorem excluded_157_3 {q p : Int} (hlo : 52 * q ≤ p * 1) (hhi : p * 2 < 157 * q)
    (hlink : ∀ L ∈ ch157_3, L.covers q p → False) : False :=
  pair_excluded ok157_3 (by simpa using hlo) (by rw [end157_3]; simpa using hhi) hlink

/-- `(158,3)`: 3 links, `[157/3, 79)`. -/
def ch158_3 : List Link :=
  [recLink Recs.r1507  -- closed 157/3..63
  , recLink Recs.r1508  -- closed 63..153/2
  , recLink Recs.r1509  -- closed 153/2..79
  ]

theorem ok158_3 : ChainOK (157, 3, false) ch158_3 = true := by decide
theorem end158_3 : finish (157, 3, false) ch158_3 = (79, 1, false) := by decide
theorem excluded_158_3 {q p : Int} (hlo : 157 * q ≤ p * 3) (hhi : p * 1 < 79 * q)
    (hlink : ∀ L ∈ ch158_3, L.covers q p → False) : False :=
  pair_excluded ok158_3 (by simpa using hlo) (by rw [end158_3]; simpa using hhi) hlink

/-- `(159,3)`: 3 links, `[158/3, 159/2)`. -/
def ch159_3 : List Link :=
  [recLink Recs.r1510  -- closed 158/3..127/2
  , recLink Recs.r1511  -- closed 127/2..155/2
  , recLink Recs.r1512  -- closed 155/2..159/2
  ]

theorem ok159_3 : ChainOK (158, 3, false) ch159_3 = true := by decide
theorem end159_3 : finish (158, 3, false) ch159_3 = (159, 2, false) := by decide
theorem excluded_159_3 {q p : Int} (hlo : 158 * q ≤ p * 3) (hhi : p * 2 < 159 * q)
    (hlink : ∀ L ∈ ch159_3, L.covers q p → False) : False :=
  pair_excluded ok159_3 (by simpa using hlo) (by rw [end159_3]; simpa using hhi) hlink

/-- `(160,3)`: 3 links, `[53, 80)`. -/
def ch160_3 : List Link :=
  [recLink Recs.r1513  -- closed 53..191/3
  , recLink Recs.r1514  -- closed 191/3..233/3
  , recLink Recs.r1515  -- closed 233/3..80
  ]

theorem ok160_3 : ChainOK (53, 1, false) ch160_3 = true := by decide
theorem end160_3 : finish (53, 1, false) ch160_3 = (80, 1, false) := by decide
theorem excluded_160_3 {q p : Int} (hlo : 53 * q ≤ p * 1) (hhi : p * 1 < 80 * q)
    (hlink : ∀ L ∈ ch160_3, L.covers q p → False) : False :=
  pair_excluded ok160_3 (by simpa using hlo) (by rw [end160_3]; simpa using hhi) hlink

/-- `(161,3)`: 3 links, `[160/3, 161/2)`. -/
def ch161_3 : List Link :=
  [recLink Recs.r1516  -- closed 160/3..129/2
  , recLink Recs.r1517  -- closed 129/2..79
  , recLink Recs.r1518  -- closed 79..161/2
  ]

theorem ok161_3 : ChainOK (160, 3, false) ch161_3 = true := by decide
theorem end161_3 : finish (160, 3, false) ch161_3 = (161, 2, false) := by decide
theorem excluded_161_3 {q p : Int} (hlo : 160 * q ≤ p * 3) (hhi : p * 2 < 161 * q)
    (hlink : ∀ L ∈ ch161_3, L.covers q p → False) : False :=
  pair_excluded ok161_3 (by simpa using hlo) (by rw [end161_3]; simpa using hhi) hlink

/-- `(162,3)`: 3 links, `[161/3, 81)`. -/
def ch162_3 : List Link :=
  [recLink Recs.r1519  -- closed 161/3..259/4
  , recLink Recs.r1520  -- closed 259/4..73
  , recLink Recs.r1521  -- closed 73..81
  ]

theorem ok162_3 : ChainOK (161, 3, false) ch162_3 = true := by decide
theorem end162_3 : finish (161, 3, false) ch162_3 = (81, 1, false) := by decide
theorem excluded_162_3 {q p : Int} (hlo : 161 * q ≤ p * 3) (hhi : p * 1 < 81 * q)
    (hlink : ∀ L ∈ ch162_3, L.covers q p → False) : False :=
  pair_excluded ok162_3 (by simpa using hlo) (by rw [end162_3]; simpa using hhi) hlink

/-- `(163,3)`: 3 links, `[54, 163/2)`. -/
def ch163_3 : List Link :=
  [recLink Recs.r1522  -- closed 54..65
  , recLink Recs.r1523  -- closed 65..79
  , recLink Recs.r1524  -- closed 79..163/2
  ]

theorem ok163_3 : ChainOK (54, 1, false) ch163_3 = true := by decide
theorem end163_3 : finish (54, 1, false) ch163_3 = (163, 2, false) := by decide
theorem excluded_163_3 {q p : Int} (hlo : 54 * q ≤ p * 1) (hhi : p * 2 < 163 * q)
    (hlink : ∀ L ∈ ch163_3, L.covers q p → False) : False :=
  pair_excluded ok163_3 (by simpa using hlo) (by rw [end163_3]; simpa using hhi) hlink

/-- `(164,3)`: 3 links, `[163/3, 82)`. -/
def ch164_3 : List Link :=
  [recLink Recs.r1525  -- closed 163/3..197/3
  , recLink Recs.r1526  -- closed 197/3..80
  , recLink Recs.r1527  -- closed 80..82
  ]

theorem ok164_3 : ChainOK (163, 3, false) ch164_3 = true := by decide
theorem end164_3 : finish (163, 3, false) ch164_3 = (82, 1, false) := by decide
theorem excluded_164_3 {q p : Int} (hlo : 163 * q ≤ p * 3) (hhi : p * 1 < 82 * q)
    (hlink : ∀ L ∈ ch164_3, L.covers q p → False) : False :=
  pair_excluded ok164_3 (by simpa using hlo) (by rw [end164_3]; simpa using hhi) hlink

/-- `(165,3)`: 3 links, `[164/3, 165/2)`. -/
def ch165_3 : List Link :=
  [recLink Recs.r1528  -- closed 164/3..66
  , recLink Recs.r1529  -- closed 66..80
  , recLink Recs.r1530  -- closed 80..165/2
  ]

theorem ok165_3 : ChainOK (164, 3, false) ch165_3 = true := by decide
theorem end165_3 : finish (164, 3, false) ch165_3 = (165, 2, false) := by decide
theorem excluded_165_3 {q p : Int} (hlo : 164 * q ≤ p * 3) (hhi : p * 2 < 165 * q)
    (hlink : ∀ L ∈ ch165_3, L.covers q p → False) : False :=
  pair_excluded ok165_3 (by simpa using hlo) (by rw [end165_3]; simpa using hhi) hlink

/-- `(166,3)`: 3 links, `[55, 83)`. -/
def ch166_3 : List Link :=
  [recLink Recs.r1531  -- closed 55..66
  , recLink Recs.r1532  -- closed 66..80
  , recLink Recs.r1533  -- closed 80..83
  ]

theorem ok166_3 : ChainOK (55, 1, false) ch166_3 = true := by decide
theorem end166_3 : finish (55, 1, false) ch166_3 = (83, 1, false) := by decide
theorem excluded_166_3 {q p : Int} (hlo : 55 * q ≤ p * 1) (hhi : p * 1 < 83 * q)
    (hlink : ∀ L ∈ ch166_3, L.covers q p → False) : False :=
  pair_excluded ok166_3 (by simpa using hlo) (by rw [end166_3]; simpa using hhi) hlink

/-- `(167,3)`: 3 links, `[166/3, 167/2)`. -/
def ch167_3 : List Link :=
  [recLink Recs.r1534  -- closed 166/3..67
  , recLink Recs.r1535  -- closed 67..163/2
  , recLink Recs.r1536  -- closed 163/2..167/2
  ]

theorem ok167_3 : ChainOK (166, 3, false) ch167_3 = true := by decide
theorem end167_3 : finish (166, 3, false) ch167_3 = (167, 2, false) := by decide
theorem excluded_167_3 {q p : Int} (hlo : 166 * q ≤ p * 3) (hhi : p * 2 < 167 * q)
    (hlink : ∀ L ∈ ch167_3, L.covers q p → False) : False :=
  pair_excluded ok167_3 (by simpa using hlo) (by rw [end167_3]; simpa using hhi) hlink

/-- `(168,3)`: 3 links, `[167/3, 84)`. -/
def ch168_3 : List Link :=
  [recLink Recs.r1537  -- closed 167/3..67
  , recLink Recs.r1538  -- closed 67..163/2
  , recLink Recs.r1539  -- closed 163/2..84
  ]

theorem ok168_3 : ChainOK (167, 3, false) ch168_3 = true := by decide
theorem end168_3 : finish (167, 3, false) ch168_3 = (84, 1, false) := by decide
theorem excluded_168_3 {q p : Int} (hlo : 167 * q ≤ p * 3) (hhi : p * 1 < 84 * q)
    (hlink : ∀ L ∈ ch168_3, L.covers q p → False) : False :=
  pair_excluded ok168_3 (by simpa using hlo) (by rw [end168_3]; simpa using hhi) hlink

/-- `(169,3)`: 3 links, `[56, 169/2)`. -/
def ch169_3 : List Link :=
  [recLink Recs.r1540  -- closed 56..202/3
  , recLink Recs.r1541  -- closed 202/3..165/2
  , recLink Recs.r1542  -- closed 165/2..169/2
  ]

theorem ok169_3 : ChainOK (56, 1, false) ch169_3 = true := by decide
theorem end169_3 : finish (56, 1, false) ch169_3 = (169, 2, false) := by decide
theorem excluded_169_3 {q p : Int} (hlo : 56 * q ≤ p * 1) (hhi : p * 2 < 169 * q)
    (hlink : ∀ L ∈ ch169_3, L.covers q p → False) : False :=
  pair_excluded ok169_3 (by simpa using hlo) (by rw [end169_3]; simpa using hhi) hlink

/-- `(170,3)`: 3 links, `[169/3, 85)`. -/
def ch170_3 : List Link :=
  [recLink Recs.r1543  -- closed 169/3..68
  , recLink Recs.r1544  -- closed 68..83
  , recLink Recs.r1545  -- closed 83..85
  ]

theorem ok170_3 : ChainOK (169, 3, false) ch170_3 = true := by decide
theorem end170_3 : finish (169, 3, false) ch170_3 = (85, 1, false) := by decide
theorem excluded_170_3 {q p : Int} (hlo : 169 * q ≤ p * 3) (hhi : p * 1 < 85 * q)
    (hlink : ∀ L ∈ ch170_3, L.covers q p → False) : False :=
  pair_excluded ok170_3 (by simpa using hlo) (by rw [end170_3]; simpa using hhi) hlink

/-- `(171,3)`: 3 links, `[170/3, 171/2)`. -/
def ch171_3 : List Link :=
  [recLink Recs.r1546  -- closed 170/3..137/2
  , recLink Recs.r1547  -- closed 137/2..84
  , recLink Recs.r1548  -- closed 84..171/2
  ]

theorem ok171_3 : ChainOK (170, 3, false) ch171_3 = true := by decide
theorem end171_3 : finish (170, 3, false) ch171_3 = (171, 2, false) := by decide
theorem excluded_171_3 {q p : Int} (hlo : 170 * q ≤ p * 3) (hhi : p * 2 < 171 * q)
    (hlink : ∀ L ∈ ch171_3, L.covers q p → False) : False :=
  pair_excluded ok171_3 (by simpa using hlo) (by rw [end171_3]; simpa using hhi) hlink

/-- `(172,3)`: 3 links, `[57, 86)`. -/
def ch172_3 : List Link :=
  [recLink Recs.r1549  -- closed 57..137/2
  , recLink Recs.r1550  -- closed 137/2..84
  , recLink Recs.r1551  -- closed 84..86
  ]

theorem ok172_3 : ChainOK (57, 1, false) ch172_3 = true := by decide
theorem end172_3 : finish (57, 1, false) ch172_3 = (86, 1, false) := by decide
theorem excluded_172_3 {q p : Int} (hlo : 57 * q ≤ p * 1) (hhi : p * 1 < 86 * q)
    (hlink : ∀ L ∈ ch172_3, L.covers q p → False) : False :=
  pair_excluded ok172_3 (by simpa using hlo) (by rw [end172_3]; simpa using hhi) hlink

/-- `(173,3)`: 3 links, `[172/3, 173/2)`. -/
def ch173_3 : List Link :=
  [recLink Recs.r1552  -- closed 172/3..208/3
  , recLink Recs.r1553  -- closed 208/3..85
  , recLink Recs.r1554  -- closed 85..173/2
  ]

theorem ok173_3 : ChainOK (172, 3, false) ch173_3 = true := by decide
theorem end173_3 : finish (172, 3, false) ch173_3 = (173, 2, false) := by decide
theorem excluded_173_3 {q p : Int} (hlo : 172 * q ≤ p * 3) (hhi : p * 2 < 173 * q)
    (hlink : ∀ L ∈ ch173_3, L.covers q p → False) : False :=
  pair_excluded ok173_3 (by simpa using hlo) (by rw [end173_3]; simpa using hhi) hlink

/-- `(174,3)`: 3 links, `[173/3, 87)`. -/
def ch174_3 : List Link :=
  [recLink Recs.r1555  -- closed 173/3..209/3
  , recLink Recs.r1556  -- closed 209/3..85
  , recLink Recs.r1557  -- closed 85..87
  ]

theorem ok174_3 : ChainOK (173, 3, false) ch174_3 = true := by decide
theorem end174_3 : finish (173, 3, false) ch174_3 = (87, 1, false) := by decide
theorem excluded_174_3 {q p : Int} (hlo : 173 * q ≤ p * 3) (hhi : p * 1 < 87 * q)
    (hlink : ∀ L ∈ ch174_3, L.covers q p → False) : False :=
  pair_excluded ok174_3 (by simpa using hlo) (by rw [end174_3]; simpa using hhi) hlink

/-- `(175,3)`: 3 links, `[58, 175/2)`. -/
def ch175_3 : List Link :=
  [recLink Recs.r1558  -- closed 58..70
  , recLink Recs.r1559  -- closed 70..85
  , recLink Recs.r1560  -- closed 85..175/2
  ]

theorem ok175_3 : ChainOK (58, 1, false) ch175_3 = true := by decide
theorem end175_3 : finish (58, 1, false) ch175_3 = (175, 2, false) := by decide
theorem excluded_175_3 {q p : Int} (hlo : 58 * q ≤ p * 1) (hhi : p * 2 < 175 * q)
    (hlink : ∀ L ∈ ch175_3, L.covers q p → False) : False :=
  pair_excluded ok175_3 (by simpa using hlo) (by rw [end175_3]; simpa using hhi) hlink

/-- `(176,3)`: 3 links, `[175/3, 88)`. -/
def ch176_3 : List Link :=
  [recLink Recs.r1561  -- closed 175/3..141/2
  , recLink Recs.r1562  -- closed 141/2..259/3
  , recLink Recs.r1563  -- closed 259/3..88
  ]

theorem ok176_3 : ChainOK (175, 3, false) ch176_3 = true := by decide
theorem end176_3 : finish (175, 3, false) ch176_3 = (88, 1, false) := by decide
theorem excluded_176_3 {q p : Int} (hlo : 175 * q ≤ p * 3) (hhi : p * 1 < 88 * q)
    (hlink : ∀ L ∈ ch176_3, L.covers q p → False) : False :=
  pair_excluded ok176_3 (by simpa using hlo) (by rw [end176_3]; simpa using hhi) hlink

/-- `(177,3)`: 3 links, `[176/3, 177/2)`. -/
def ch177_3 : List Link :=
  [recLink Recs.r1564  -- closed 176/3..71
  , recLink Recs.r1565  -- closed 71..173/2
  , recLink Recs.r1566  -- closed 173/2..177/2
  ]

theorem ok177_3 : ChainOK (176, 3, false) ch177_3 = true := by decide
theorem end177_3 : finish (176, 3, false) ch177_3 = (177, 2, false) := by decide
theorem excluded_177_3 {q p : Int} (hlo : 176 * q ≤ p * 3) (hhi : p * 2 < 177 * q)
    (hlink : ∀ L ∈ ch177_3, L.covers q p → False) : False :=
  pair_excluded ok177_3 (by simpa using hlo) (by rw [end177_3]; simpa using hhi) hlink

/-- `(178,3)`: 3 links, `[59, 89)`. -/
def ch178_3 : List Link :=
  [recLink Recs.r1567  -- closed 59..71
  , recLink Recs.r1568  -- closed 71..173/2
  , recLink Recs.r1569  -- closed 173/2..89
  ]

theorem ok178_3 : ChainOK (59, 1, false) ch178_3 = true := by decide
theorem end178_3 : finish (59, 1, false) ch178_3 = (89, 1, false) := by decide
theorem excluded_178_3 {q p : Int} (hlo : 59 * q ≤ p * 1) (hhi : p * 1 < 89 * q)
    (hlink : ∀ L ∈ ch178_3, L.covers q p → False) : False :=
  pair_excluded ok178_3 (by simpa using hlo) (by rw [end178_3]; simpa using hhi) hlink

/-- `(179,3)`: 3 links, `[178/3, 179/2)`. -/
def ch179_3 : List Link :=
  [recLink Recs.r1570  -- closed 178/3..72
  , recLink Recs.r1571  -- closed 72..88
  , recLink Recs.r1572  -- closed 88..179/2
  ]

theorem ok179_3 : ChainOK (178, 3, false) ch179_3 = true := by decide
theorem end179_3 : finish (178, 3, false) ch179_3 = (179, 2, false) := by decide
theorem excluded_179_3 {q p : Int} (hlo : 178 * q ≤ p * 3) (hhi : p * 2 < 179 * q)
    (hlink : ∀ L ∈ ch179_3, L.covers q p → False) : False :=
  pair_excluded ok179_3 (by simpa using hlo) (by rw [end179_3]; simpa using hhi) hlink

/-- `(180,3)`: 3 links, `[179/3, 90)`. -/
def ch180_3 : List Link :=
  [recLink Recs.r1573  -- closed 179/3..72
  , recLink Recs.r1574  -- closed 72..88
  , recLink Recs.r1575  -- closed 88..90
  ]

theorem ok180_3 : ChainOK (179, 3, false) ch180_3 = true := by decide
theorem end180_3 : finish (179, 3, false) ch180_3 = (90, 1, false) := by decide
theorem excluded_180_3 {q p : Int} (hlo : 179 * q ≤ p * 3) (hhi : p * 1 < 90 * q)
    (hlink : ∀ L ∈ ch180_3, L.covers q p → False) : False :=
  pair_excluded ok180_3 (by simpa using hlo) (by rw [end180_3]; simpa using hhi) hlink

/-- `(181,3)`: 3 links, `[60, 181/2)`. -/
def ch181_3 : List Link :=
  [recLink Recs.r1576  -- closed 60..289/4
  , recLink Recs.r1577  -- closed 289/4..89
  , recLink Recs.r1578  -- closed 89..181/2
  ]

theorem ok181_3 : ChainOK (60, 1, false) ch181_3 = true := by decide
theorem end181_3 : finish (60, 1, false) ch181_3 = (181, 2, false) := by decide
theorem excluded_181_3 {q p : Int} (hlo : 60 * q ≤ p * 1) (hhi : p * 2 < 181 * q)
    (hlink : ∀ L ∈ ch181_3, L.covers q p → False) : False :=
  pair_excluded ok181_3 (by simpa using hlo) (by rw [end181_3]; simpa using hhi) hlink

/-- `(182,3)`: 3 links, `[181/3, 91)`. -/
def ch182_3 : List Link :=
  [recLink Recs.r1579  -- closed 181/3..73
  , recLink Recs.r1580  -- closed 73..89
  , recLink Recs.r1581  -- closed 89..91
  ]

theorem ok182_3 : ChainOK (181, 3, false) ch182_3 = true := by decide
theorem end182_3 : finish (181, 3, false) ch182_3 = (91, 1, false) := by decide
theorem excluded_182_3 {q p : Int} (hlo : 181 * q ≤ p * 3) (hhi : p * 1 < 91 * q)
    (hlink : ∀ L ∈ ch182_3, L.covers q p → False) : False :=
  pair_excluded ok182_3 (by simpa using hlo) (by rw [end182_3]; simpa using hhi) hlink

/-- `(183,3)`: 3 links, `[182/3, 183/2)`. -/
def ch183_3 : List Link :=
  [recLink Recs.r1582  -- closed 182/3..220/3
  , recLink Recs.r1583  -- closed 220/3..90
  , recLink Recs.r1584  -- closed 90..183/2
  ]

theorem ok183_3 : ChainOK (182, 3, false) ch183_3 = true := by decide
theorem end183_3 : finish (182, 3, false) ch183_3 = (183, 2, false) := by decide
theorem excluded_183_3 {q p : Int} (hlo : 182 * q ≤ p * 3) (hhi : p * 2 < 183 * q)
    (hlink : ∀ L ∈ ch183_3, L.covers q p → False) : False :=
  pair_excluded ok183_3 (by simpa using hlo) (by rw [end183_3]; simpa using hhi) hlink

/-- `(184,3)`: 3 links, `[61, 92)`. -/
def ch184_3 : List Link :=
  [recLink Recs.r1585  -- closed 61..147/2
  , recLink Recs.r1586  -- closed 147/2..90
  , recLink Recs.r1587  -- closed 90..92
  ]

theorem ok184_3 : ChainOK (61, 1, false) ch184_3 = true := by decide
theorem end184_3 : finish (61, 1, false) ch184_3 = (92, 1, false) := by decide
theorem excluded_184_3 {q p : Int} (hlo : 61 * q ≤ p * 1) (hhi : p * 1 < 92 * q)
    (hlink : ∀ L ∈ ch184_3, L.covers q p → False) : False :=
  pair_excluded ok184_3 (by simpa using hlo) (by rw [end184_3]; simpa using hhi) hlink

/-- `(185,3)`: 3 links, `[184/3, 185/2)`. -/
def ch185_3 : List Link :=
  [recLink Recs.r1588  -- closed 184/3..297/4
  , recLink Recs.r1589  -- closed 297/4..183/2
  , recLink Recs.r1590  -- closed 183/2..185/2
  ]

theorem ok185_3 : ChainOK (184, 3, false) ch185_3 = true := by decide
theorem end185_3 : finish (184, 3, false) ch185_3 = (185, 2, false) := by decide
theorem excluded_185_3 {q p : Int} (hlo : 184 * q ≤ p * 3) (hhi : p * 2 < 185 * q)
    (hlink : ∀ L ∈ ch185_3, L.covers q p → False) : False :=
  pair_excluded ok185_3 (by simpa using hlo) (by rw [end185_3]; simpa using hhi) hlink

/-- `(186,3)`: 3 links, `[185/3, 93)`. -/
def ch186_3 : List Link :=
  [recLink Recs.r1591  -- closed 185/3..149/2
  , recLink Recs.r1592  -- closed 149/2..274/3
  , recLink Recs.r1593  -- closed 274/3..93
  ]

theorem ok186_3 : ChainOK (185, 3, false) ch186_3 = true := by decide
theorem end186_3 : finish (185, 3, false) ch186_3 = (93, 1, false) := by decide
theorem excluded_186_3 {q p : Int} (hlo : 185 * q ≤ p * 3) (hhi : p * 1 < 93 * q)
    (hlink : ∀ L ∈ ch186_3, L.covers q p → False) : False :=
  pair_excluded ok186_3 (by simpa using hlo) (by rw [end186_3]; simpa using hhi) hlink

/-- `(187,3)`: 3 links, `[62, 187/2)`. -/
def ch187_3 : List Link :=
  [recLink Recs.r1594  -- closed 62..299/4
  , recLink Recs.r1595  -- closed 299/4..253/3
  , recLink Recs.r1596  -- closed 253/3..187/2
  ]

theorem ok187_3 : ChainOK (62, 1, false) ch187_3 = true := by decide
theorem end187_3 : finish (62, 1, false) ch187_3 = (187, 2, false) := by decide
theorem excluded_187_3 {q p : Int} (hlo : 62 * q ≤ p * 1) (hhi : p * 2 < 187 * q)
    (hlink : ∀ L ∈ ch187_3, L.covers q p → False) : False :=
  pair_excluded ok187_3 (by simpa using hlo) (by rw [end187_3]; simpa using hhi) hlink

/-- `(188,3)`: 3 links, `[187/3, 94)`. -/
def ch188_3 : List Link :=
  [recLink Recs.r1597  -- closed 187/3..151/2
  , recLink Recs.r1598  -- closed 151/2..278/3
  , recLink Recs.r1599  -- closed 278/3..94
  ]

theorem ok188_3 : ChainOK (187, 3, false) ch188_3 = true := by decide
theorem end188_3 : finish (187, 3, false) ch188_3 = (94, 1, false) := by decide
theorem excluded_188_3 {q p : Int} (hlo : 187 * q ≤ p * 3) (hhi : p * 1 < 94 * q)
    (hlink : ∀ L ∈ ch188_3, L.covers q p → False) : False :=
  pair_excluded ok188_3 (by simpa using hlo) (by rw [end188_3]; simpa using hhi) hlink

/-- `(189,3)`: 3 links, `[188/3, 189/2)`. -/
def ch189_3 : List Link :=
  [recLink Recs.r1600  -- closed 188/3..76
  , recLink Recs.r1601  -- closed 76..93
  , recLink Recs.r1602  -- closed 93..189/2
  ]

theorem ok189_3 : ChainOK (188, 3, false) ch189_3 = true := by decide
theorem end189_3 : finish (188, 3, false) ch189_3 = (189, 2, false) := by decide
theorem excluded_189_3 {q p : Int} (hlo : 188 * q ≤ p * 3) (hhi : p * 2 < 189 * q)
    (hlink : ∀ L ∈ ch189_3, L.covers q p → False) : False :=
  pair_excluded ok189_3 (by simpa using hlo) (by rw [end189_3]; simpa using hhi) hlink

/-- `(190,3)`: 3 links, `[63, 95)`. -/
def ch190_3 : List Link :=
  [recLink Recs.r1603  -- closed 63..76
  , recLink Recs.r1604  -- closed 76..93
  , recLink Recs.r1605  -- closed 93..95
  ]

theorem ok190_3 : ChainOK (63, 1, false) ch190_3 = true := by decide
theorem end190_3 : finish (63, 1, false) ch190_3 = (95, 1, false) := by decide
theorem excluded_190_3 {q p : Int} (hlo : 63 * q ≤ p * 1) (hhi : p * 1 < 95 * q)
    (hlink : ∀ L ∈ ch190_3, L.covers q p → False) : False :=
  pair_excluded ok190_3 (by simpa using hlo) (by rw [end190_3]; simpa using hhi) hlink

/-- `(191,3)`: 3 links, `[190/3, 191/2)`. -/
def ch191_3 : List Link :=
  [recLink Recs.r1606  -- closed 190/3..307/4
  , recLink Recs.r1607  -- closed 307/4..347/4
  , recLink Recs.r1608  -- closed 347/4..191/2
  ]

theorem ok191_3 : ChainOK (190, 3, false) ch191_3 = true := by decide
theorem end191_3 : finish (190, 3, false) ch191_3 = (191, 2, false) := by decide
theorem excluded_191_3 {q p : Int} (hlo : 190 * q ≤ p * 3) (hhi : p * 2 < 191 * q)
    (hlink : ∀ L ∈ ch191_3, L.covers q p → False) : False :=
  pair_excluded ok191_3 (by simpa using hlo) (by rw [end191_3]; simpa using hhi) hlink

/-- `(192,3)`: 3 links, `[191/3, 96)`. -/
def ch192_3 : List Link :=
  [recLink Recs.r1609  -- closed 191/3..77
  , recLink Recs.r1610  -- closed 77..94
  , recLink Recs.r1611  -- closed 94..96
  ]

theorem ok192_3 : ChainOK (191, 3, false) ch192_3 = true := by decide
theorem end192_3 : finish (191, 3, false) ch192_3 = (96, 1, false) := by decide
theorem excluded_192_3 {q p : Int} (hlo : 191 * q ≤ p * 3) (hhi : p * 1 < 96 * q)
    (hlink : ∀ L ∈ ch192_3, L.covers q p → False) : False :=
  pair_excluded ok192_3 (by simpa using hlo) (by rw [end192_3]; simpa using hhi) hlink

/-- `(193,3)`: 3 links, `[64, 193/2)`. -/
def ch193_3 : List Link :=
  [recLink Recs.r1612  -- closed 64..77
  , recLink Recs.r1613  -- closed 77..94
  , recLink Recs.r1614  -- closed 94..193/2
  ]

theorem ok193_3 : ChainOK (64, 1, false) ch193_3 = true := by decide
theorem end193_3 : finish (64, 1, false) ch193_3 = (193, 2, false) := by decide
theorem excluded_193_3 {q p : Int} (hlo : 64 * q ≤ p * 1) (hhi : p * 2 < 193 * q)
    (hlink : ∀ L ∈ ch193_3, L.covers q p → False) : False :=
  pair_excluded ok193_3 (by simpa using hlo) (by rw [end193_3]; simpa using hhi) hlink

/-- `(194,3)`: 3 links, `[193/3, 97)`. -/
def ch194_3 : List Link :=
  [recLink Recs.r1615  -- closed 193/3..78
  , recLink Recs.r1616  -- closed 78..286/3
  , recLink Recs.r1617  -- closed 286/3..97
  ]

theorem ok194_3 : ChainOK (193, 3, false) ch194_3 = true := by decide
theorem end194_3 : finish (193, 3, false) ch194_3 = (97, 1, false) := by decide
theorem excluded_194_3 {q p : Int} (hlo : 193 * q ≤ p * 3) (hhi : p * 1 < 97 * q)
    (hlink : ∀ L ∈ ch194_3, L.covers q p → False) : False :=
  pair_excluded ok194_3 (by simpa using hlo) (by rw [end194_3]; simpa using hhi) hlink

/-- `(195,3)`: 3 links, `[194/3, 195/2)`. -/
def ch195_3 : List Link :=
  [recLink Recs.r1618  -- closed 194/3..313/4
  , recLink Recs.r1619  -- closed 313/4..193/2
  , recLink Recs.r1620  -- closed 193/2..195/2
  ]

theorem ok195_3 : ChainOK (194, 3, false) ch195_3 = true := by decide
theorem end195_3 : finish (194, 3, false) ch195_3 = (195, 2, false) := by decide
theorem excluded_195_3 {q p : Int} (hlo : 194 * q ≤ p * 3) (hhi : p * 2 < 195 * q)
    (hlink : ∀ L ∈ ch195_3, L.covers q p → False) : False :=
  pair_excluded ok195_3 (by simpa using hlo) (by rw [end195_3]; simpa using hhi) hlink

/-- `(196,3)`: 3 links, `[65, 98)`. -/
def ch196_3 : List Link :=
  [recLink Recs.r1621  -- closed 65..157/2
  , recLink Recs.r1622  -- closed 157/2..289/3
  , recLink Recs.r1623  -- closed 289/3..98
  ]

theorem ok196_3 : ChainOK (65, 1, false) ch196_3 = true := by decide
theorem end196_3 : finish (65, 1, false) ch196_3 = (98, 1, false) := by decide
theorem excluded_196_3 {q p : Int} (hlo : 65 * q ≤ p * 1) (hhi : p * 1 < 98 * q)
    (hlink : ∀ L ∈ ch196_3, L.covers q p → False) : False :=
  pair_excluded ok196_3 (by simpa using hlo) (by rw [end196_3]; simpa using hhi) hlink

-- 410 pairs, 1768 links.

end JSP773.DChain.Data