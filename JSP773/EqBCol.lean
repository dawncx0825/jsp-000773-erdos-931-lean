import JSP773.EqBTerm
import JSP773.DBridge

/-!
# Appendix B §§2–4: the cubic-differential columns

Definition layer for the combinatorial half of Appendix B (`w = 3`, `e = 0`).

A *column* is a triple `x = (r, a, b)` with `0 ≤ r ≤ 3`; it indexes the term
`J_{rab} = P(f) P(g) f^a g^b U^r W^{3-r}`, i.e. the `Term` `(c, d, e, a, b) = (r, 3-r, 0, a, b)`
(`colTerm`).  Its *slack* at the reduced ratio `n/m = p/q` is

  `dslack k q p (r,a,b) = A((r-1)q + (2-r)p) - q - p - a q - b p`,  `A = k - 1`,

and its value at the pair of levels `(i, j)` is
`colCQ k (r,a,b) i j = w_i^r v_i^a w_j^{3-r} v_j^b` (`C_{rab}(i,j)` of B §2).

Three bundled predicates feed the three stages of B §§3–4:

* `ColFam k q p` — a family of columns in one reflection parity class, with positive and pairwise
  distinct slacks, more numerous than the dimension `nrep k u * nrep k v` of that class
  (the input of the pigeonhole lemma, B §3);
* `ColRelRep k q p` — an actual relation, valid at the *representative* level pairs only, with a
  unique least-slack nonzero coefficient (the output of the pigeonhole lemma and of the five
  exceptional cases of B §4);
* `ColRel k q p` — the same relation at *all* level pairs (needed for the two-pole route, which
  goes through Theorem X rather than through `DSec1.no_relation_peilin`).

All of this is over `ℚ`; the cast into `𝕜` happens in `colCQ_entryG`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- A column `(r, a, b)` of the cubic differential. -/
abbrev Col := ℕ × ℕ × ℕ

/-- The `Term` of a column: `(c, d, e, a, b) = (r, 3 - r, 0, a, b)`. -/
def colTerm (x : Col) : Term := ⟨x.1, 3 - x.1, 0, x.2.1, x.2.2⟩

/-- Peilin's slack `d_{rab} = A((r-1)q + (2-r)p) - q - p - aq - bp`, `A = k - 1`. -/
def dslack (k q p : ℕ) (x : Col) : ℤ :=
  ((k : ℤ) - 1) * (((x.1 : ℤ) - 1) * (q : ℤ) + (2 - (x.1 : ℤ)) * (p : ℤ))
    - (q : ℤ) - (p : ℤ) - (x.2.1 : ℤ) * (q : ℤ) - (x.2.2 : ℤ) * (p : ℤ)

/-- The column vector entry `C_{rab}(i, j) = w_i^r v_i^a w_j^{3-r} v_j^b`. -/
def colCQ (k : ℕ) (x : Col) (i j : ℕ) : ℚ :=
  gw ℚ k i ^ x.1 * gv ℚ k i ^ x.2.1 * (gw ℚ k j ^ (3 - x.1) * gv ℚ k j ^ x.2.2)

/-- The grid level as an integer. -/
def gvZ (k i : ℕ) : ℤ := 2 * (i : ℤ) - ((k : ℤ) - 1)

/-- The residue weight as an integer. -/
def gwZ (k i : ℕ) : ℤ := (-1) ^ i * (((k - 1).choose i : ℕ) : ℤ)

/-- The column vector entry as an integer: everything in sight is integral on the centred grid.
This is the form the finite checkers use, so that `decide +kernel` only ever sees `Int`
arithmetic (no `Rat.normalize`, no `Nat.gcd`). -/
def colCZ (k : ℕ) (x : Col) (i j : ℕ) : ℤ :=
  gwZ k i ^ x.1 * gvZ k i ^ x.2.1 * (gwZ k j ^ (3 - x.1) * gvZ k j ^ x.2.2)

/-- The five cases of B §4 that counting distinct slacks does **not** settle (plan_B §1.4). -/
def exc : List (ℕ × ℕ) := [(7, 7), (7, 8), (7, 9), (8, 8), (9, 9)]

/-- The number of representative levels for parity `u`: `⌊(k + 1 - u)/2⌋`.  This is both the
dimension of the space of even (`u = 0`) or odd (`u = 1`) functions on the grid and the range of
representatives used by `DSec1.rowsOK_all`. -/
def nrep (k u : ℕ) : ℕ := (k + 1 - u) / 2

/-- The reflection parity class of a column: `(a + A r, b + A(3-r)) mod 2`. -/
def cpar (k : ℕ) (x : Col) : ℕ × ℕ :=
  ((x.2.1 + (k - 1) * x.1) % 2, (x.2.2 + (k - 1) * (3 - x.1)) % 2)

/-- **Input of the pigeonhole lemma** (B §3): more columns of one parity class than the dimension
of that class, with positive, pairwise distinct slacks. -/
structure ColFam (k q p : ℕ) where
  /-- the chosen columns -/
  Cols : Finset Col
  /-- first parity -/
  u : ℕ
  /-- second parity -/
  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hpos : ∀ x ∈ Cols, 0 < dslack k q p x
  hinj : ∀ x ∈ Cols, ∀ y ∈ Cols, dslack k q p x = dslack k q p y → x = y
  hcard : nrep k u * nrep k v < Cols.card

/-- **A relation at the representative levels** with a unique least-slack nonzero coefficient.
This is what the pigeonhole lemma and the five exceptional cases of B §4 produce, and exactly what
`DSec1.no_relation_peilin` consumes (its `hrep` only asks for representative levels). -/
structure ColRelRep (k q p : ℕ) where
  /-- the support -/
  Cols : Finset Col
  /-- the coefficients -/
  c : Col → ℚ
  /-- first parity -/
  u : ℕ
  /-- second parity -/
  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hvanish : ∀ i < nrep k u, ∀ j < nrep k v, ∑ x ∈ Cols, c x * colCQ k x i j = 0
  /-- the least-slack column -/
  x₀ : Col
  hx₀ : x₀ ∈ Cols
  hc₀ : c x₀ ≠ 0
  hpos : ∀ x ∈ Cols, c x ≠ 0 → 0 < dslack k q p x
  huniq : ∀ x ∈ Cols, x ≠ x₀ → c x ≠ 0 → dslack k q p x₀ < dslack k q p x

/-- **A relation at every level pair**, obtained from `ColRelRep` by reflection. -/
structure ColRel (k q p : ℕ) where
  /-- the support -/
  Cols : Finset Col
  /-- the coefficients -/
  c : Col → ℚ
  /-- first parity -/
  u : ℕ
  /-- second parity -/
  v : ℕ
  hu : u < 2
  hv : v < 2
  hr : ∀ x ∈ Cols, x.1 ≤ 3
  ha : ∀ x ∈ Cols, x.2.1 < k
  hb : ∀ x ∈ Cols, x.2.2 < k
  hparX : ∀ x ∈ Cols, (x.2.1 + (k - 1) * x.1) % 2 = u % 2
  hparY : ∀ x ∈ Cols, (x.2.2 + (k - 1) * (3 - x.1)) % 2 = v % 2
  hvanish : ∀ i < k, ∀ j < k, ∑ x ∈ Cols, c x * colCQ k x i j = 0
  /-- the least-slack column -/
  x₀ : Col
  hx₀ : x₀ ∈ Cols
  hc₀ : c x₀ ≠ 0
  hpos : ∀ x ∈ Cols, c x ≠ 0 → 0 < dslack k q p x
  huniq : ∀ x ∈ Cols, x ≠ x₀ → c x ≠ 0 → dslack k q p x₀ < dslack k q p x

/-! ### Bridges to the cloud layer and to `Term`

The three lemmas below are the only places where the column conventions of this file have to be
matched with Peilin's Appendix D layer (`DSec1`).  They are routine but fiddly.
-/

/-- **Leaf (easy).** The column value is the cloud's matrix entry `entryG` at Taylor order
`(i, j) = (0, 0)` and derivative row `(e, d) = (1, 1)`, `hh = 0`.
Proof: unfold `entryG`, `consK`, `Nat.choose_zero_right`, `one_pow`, then `gv_pg`, `gw_Wg` and
`Rat.cast` pushing. -/
lemma colCQ_entryG {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {k i j : ℕ} {x : Col}
    (hk : 1 ≤ k) (hi : i < k) (hj : j < k) :
    ((colCQ k x i j : ℚ) : 𝕜) =
      DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i) (DSec1.Wg (k - 1) j)
        (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x := by
  have h1 : ((colCQ k x i j : ℚ) : 𝕜) =
      gw 𝕜 k i ^ x.1 * gv 𝕜 k i ^ x.2.1 * (gw 𝕜 k j ^ (3 - x.1) * gv 𝕜 k j ^ x.2.2) := by
    simp only [colCQ, Rat.cast_mul, Rat.cast_pow, gv_cast, gw_cast]
  rw [h1, gw_Wg hk hi, gw_Wg hk hj, gv_pg hk i, gv_pg hk j, DSec1.entryG, DSec1.consK]
  simp

/-- **Leaf (easy).** The rational column value is the integer one.  `push_cast [colCQ, colCZ, gv,
gw, gvZ, gwZ]`. -/
lemma colCQ_eq_colCZ (k : ℕ) (x : Col) (i j : ℕ) : colCQ k x i j = ((colCZ k x i j : ℤ) : ℚ) := by
  simp only [colCQ, colCZ, gv, gw, gvZ, gwZ]
  push_cast
  ring

/-- **Leaf (easy).** The cast into `𝕜` of one vanishing column relation, in the shape that
`DSec1.rowsOK` wants.  Proof: `Rat.cast_sum`, `Rat.cast_mul` and `colCQ_entryG`. -/
lemma colRel_cast_vanish {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i < k) (hj : j < k) {Cols : Finset Col} {c : Col → ℚ}
    (hvan : ∑ x ∈ Cols, c x * colCQ k x i j = 0) :
    ∑ x ∈ Cols, ((c x : ℚ) : 𝕜) *
        DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i) (DSec1.Wg (k - 1) j)
          (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x = 0 := by
  have h : ((∑ x ∈ Cols, c x * colCQ k x i j : ℚ) : 𝕜) = 0 := by rw [hvan]; exact Rat.cast_zero
  push_cast at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
  rw [colCQ_entryG hk hi hj]

/-- **Leaf (easy).** The `Term` slack of a column is Peilin's `slackT` on the grids `K = L = k-1`
with `w = 3`, `x = y = 1`.  Both sides expand to
`m((k-1)r - k - a) + n((k-1)(3-r) - k - b)`; `push_cast` plus `Nat.cast_sub hk`,
`Nat.cast_sub hx` and `ring` should do it.  (`1 ≤ k` is needed: `slackT` uses the ℕ-subtraction
`k - 1` while `Term.Iv` uses `(k : ℤ) - 1`, and at `k = 0` the two sides differ.) -/
lemma slack_colTerm {k m n : ℕ} (hk : 1 ≤ k) {x : Col} (hx : x.1 ≤ 3) :
    (colTerm x).slack k m n = DSec1.slackT (k - 1) (k - 1) m n 3 1 1 x := by
  simp only [Term.slack, Term.Iv, Term.Lv, colTerm, DSec1.slackT]
  push_cast [Nat.cast_sub hk, Nat.cast_sub hx]
  ring

/-- **Leaf (easy).** With `m = s q` and `n = s p` the slack scales by `s`:
`slackT (k-1) (k-1) (s*q) (s*p) 3 1 1 x = s * dslack k q p x`.  Pure `push_cast; ring` after
`Nat.cast_sub hk`. -/
lemma slackT_eq_smul_dslack {k s q p : ℕ} (hk : 1 ≤ k) (x : Col) :
    DSec1.slackT (k - 1) (k - 1) (s * q) (s * p) 3 1 1 x = (s : ℤ) * dslack k q p x := by
  simp only [DSec1.slackT, dslack]
  push_cast [Nat.cast_sub hk]
  ring

end JSP773.EqB
