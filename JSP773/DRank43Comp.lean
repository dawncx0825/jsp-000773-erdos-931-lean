import JSP773.Comp

/-!
# Appendix D §4.3: the computational side of the structured rank test (no Mathlib)

Two kinds of checks, both on natural numbers mod `P`:

* `sideOk` — once per grid side `(K, parity)`: a basis change `Φ` with a certified inverse `Φ'`,
  in which the low-weight columns of exponents `π + 2i` are lower-triangular and the high-weight
  columns of exponents `K - π - 2i` are upper-triangular.
* `tupleOk` — once per slope `p/q` and length pair: the cut, the cells left after the two
  triangular eliminations, the chosen columns and a packed inverse of the projected square matrix.

Products `Φ · v` for many vectors `v` at once are done with packed big integers: `v` is stored as
the base-`2^S` digits of one number per grid point, so one dot product per row of `Φ` gives every
entry of that row at once (`xiPack`). Soundness is in `JSP773.DRank43`.
-/

namespace JSP773.Comp43

open JSP773.Comp

/-- Digit width for every packed number here. -/
def S : Nat := 48

/-- `∑_{i < f} (c x^i mod P) 2^{S (a + i)}` added to `acc`, by a running power. -/
def packLoop (x : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, cur, a, acc => packLoop x f (cur * x % P) (a + 1) (acc + (cur <<< (S * a)))

/-- `∑_{a < amax} (w x^a mod P) 2^{S a}`. -/
def packRange (w x amax : Nat) : Nat := packLoop x amax (w % P) 0 0

/-- For each row of `Phi`, one number whose `a`-th digit is `∑_t Φ_{αt} W_t^e X_t^a` (exact). -/
def xiPack (K e n amax : Nat) (Phi : List (List Nat)) : List Nat :=
  let packs := (List.range n).map fun t => packRange (pw (Wn K t) e) (Xn K t) amax
  Phi.map fun row => dot row packs

/-- An entry of `Φ · v` mod `P`, read off a packed row. -/
def xiv (B a : Nat) : Nat := dig S B a % P

/-- `∑_j row_j 2^{S j}`. -/
def packRow (row : List Nat) : Nat := row.foldr (fun x acc => x + (acc <<< S)) 0

def matOk (n c : Nat) (M : List (List Nat)) : Bool :=
  M.length == n && M.all fun row => row.length == c && row.all fun x => decide (x < P)

/-- `rows · N ≡ I (mod P)` with `N_{kj} = dig(np_k, j)`, `rows` being `r × c`. -/
def invOk (r : Nat) (rows : List (List Nat)) (np qp : List Nat) : Bool :=
  matOk r np.length rows && decide (np.length * 2 ^ (17 + 17) ≤ 2 ^ S) &&
    decide (P * 2 ^ (S - 17) < 2 ^ S) && np.all (digOk S 17 r) && chk2 S (S - 17) r np qp rows 0

/-- Indexed `all` over a list. -/
def allIdx {α : Type} (l : List α) (f : Nat → α → Bool) : Bool :=
  (List.range l.length).all fun i => match l[i]? with
    | some x => f i x
    | none => true

/-- Digits `j, j+1, .., j+n-1` of `x` are `δ_{· i}` mod `P`, read by peeling `S` bits at a time.
This is the `qp`-free form of the packed row check: the kernel divides by `P` itself instead of
being handed the quotient, which halves the certificate. -/
def digsEq (i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, j, x => (x % 2 ^ S % P == (if j == i then 1 else 0)) && digsEq i n (j + 1) (x >>> S)

/-- `rows · N ≡ I (mod P)` with `N_{kj} = dig(np_k, j)`, `rows` being `r × c`, without `qp`. -/
def invOk2 (r : Nat) (rows : List (List Nat)) (np : List Nat) : Bool :=
  matOk r np.length rows && decide (np.length * 2 ^ (17 + 17) ≤ 2 ^ S) &&
    np.all (digOk S 17 r) && allIdx rows (fun i row => digsEq i r 0 (dot row np))

/-- The side certificate. -/
def sideOk (K π e1 e2 n : Nat) (Phi Phi' : List (List Nat)) (qp : List Nat) : Bool :=
  decide (0 < n) && decide (π + 2 * (n - 1) ≤ K) && decide (K ≤ P) &&
    decide (n * P * P ≤ 2 ^ S) && matOk n n Phi &&
    invOk n Phi' (Phi.map packRow) qp &&
    allIdx (xiPack K e1 n (K + 1) Phi) (fun α B => (List.range n).all fun i =>
      if i < α then xiv B (π + 2 * i) == 0 else if i = α then xiv B (π + 2 * i) != 0 else true) &&
    allIdx (xiPack K e2 n (K + 1) Phi) (fun α B => (List.range n).all fun i =>
      if α < i then xiv B (K - π - 2 * i) == 0 else if i = α then xiv B (K - π - 2 * i) != 0
      else true)

/-- Scaled slack of the term `T^r X^a Y^b` at slope `p/q` (grid sizes `K + 1`, `L + 1`,
`w = 3`, `x = y = 1`). -/
def slk (K L q p r a b : Nat) : Int :=
  ((r : Int) - 1) * K * q + (2 - (r : Int)) * L * p - q - p - (a : Int) * q - (b : Int) * p

/-- Cells `(α, β)` killed by neither triangular family. -/
def cells (K L u v q p : Nat) (s0 : Int) : List (Nat × Nat) :=
  let nx := (K + 2 - u % 2) / 2
  let ny := (L + 2 - v % 2) / 2
  let πx := (u + K) % 2
  let πy := v % 2
  (List.range nx).flatMap fun α => (List.range ny).filterMap fun β =>
    if decide (slk K L q p 1 (πx + 2 * α) (πy + 2 * β) ≤ s0) &&
        decide (slk K L q p 2 (K - πx - 2 * α) (L - πy - 2 * β) ≤ s0)
    then some (α, β) else none

/-- A column of the projected family is admissible. -/
def g3Ok (K L u v q p : Nat) (s0 : Int) (g : Nat × Nat × Nat) : Bool :=
  (g.1 == 0 || g.1 == 3) && (g.2.1 + K * g.1) % 2 == u % 2 &&
    (g.2.2 + L * (3 - g.1)) % 2 == v % 2 && decide (s0 < slk K L q p g.1 g.2.1 g.2.2)

/-- The projected square matrix: rows are cells, columns the chosen terms. -/
def projRows (K L u v q p : Nat) (s0 : Int) (PhiX PhiY : List (List Nat))
    (g3 : List (Nat × Nat × Nat)) : List (List Nat) :=
  let nx := (K + 2 - u % 2) / 2
  let ny := (L + 2 - v % 2) / 2
  let amx := (g3.map fun g => g.2.1).foldl max 0 + 1
  let amy := (g3.map fun g => g.2.2).foldl max 0 + 1
  let BX0 := xiPack K 0 nx amx PhiX
  let BX3 := xiPack K 3 nx amx PhiX
  let BY3 := xiPack L 3 ny amy PhiY
  let BY0 := xiPack L 0 ny amy PhiY
  (cells K L u v q p s0).map fun c =>
    let x0 := BX0.getD c.1 0
    let x3 := BX3.getD c.1 0
    let y3 := BY3.getD c.2 0
    let y0 := BY0.getD c.2 0
    g3.map fun g => if g.1 == 0 then xiv x0 g.2.1 * xiv y3 g.2.2 % P
      else xiv x3 g.2.1 * xiv y0 g.2.2 % P

/-- The tuple certificate. -/
def tupleOk (K L u v q p r0 a0 b0 : Nat) (PhiX PhiY : List (List Nat))
    (g3 : List (Nat × Nat × Nat)) (np qp : List Nat) : Bool :=
  let s0 := slk K L q p r0 a0 b0
  decide (r0 ≤ 3) && decide (0 < s0) && (a0 + K * r0) % 2 == u % 2 &&
    (b0 + L * (3 - r0)) % 2 == v % 2 && g3.all (g3Ok K L u v q p s0) &&
    g3.length == (cells K L u v q p s0).length && decide (cells K L u v q p s0).Nodup &&
    invOk g3.length (projRows K L u v q p s0 PhiX PhiY g3) np qp

end JSP773.Comp43
