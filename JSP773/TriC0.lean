/-!
# Appendix C (k = ℓ = 3): kernel-feasibility prototype for the `marks` certificate (task T0)

No `import Mathlib`: the `decide +kernel` evaluations of `blockOK` must run with a small heap,
exactly as `JSP773.Comp` does for the Appendix D §4.1 certificates.

The certificate files `src/data/triple-{low,middle,high}.txt` give a header `(w, o, s, t₀, A, B)`
and rows `(a, b, k, C)` with `C` a ~5000–9000 bit integer.  With
`J = f^s g^{t₀} (f²−1)^A (g²−1)^B · Σ C_{abk} f^{2a} g^{2b} B_k(F, G)`
the regularity of `J` at a common marked point reduces (plan_C §1.4) to: for each level pair
`(r, h) ∈ {1, −2}²`, each `(X, Y)`, each `p, q ≥ 1` and each label multiset pair `(D₁, D₂)` with
`pX + qY + ΣD₁ + ΣD₂ < w`, a linear combination of the `C`'s with small integer coefficients
vanishes.  `blockOK two cert centF centG X Y` checks all of these for one `(r, h, X, Y)`.

`two = false` is the paper's one-sided route (local coordinate at the marked point, `F̃_i` exactly
`rp(−1)^{i−1}`), `two = true` the two-sided route of plan_C §1.4 (no coordinate change, both sides
carry label terms).  Both are checked against the same data.

Conventions.  Every integer is carried as a pair of `Nat`s `(p, n)` standing for `p − n`
(sign flips are then swaps and cost nothing).  A label multiset pair `(D₁, D₂)` is encoded as the
`Nat` `grp = Σ_i e_i β^{i−1} + Σ_i e'_i β^{o+i−1}`, `β = w + 1`; entries are kept sorted by
`key = grp * 1024 + u₂ * 32 + v₂`, so that a scan sees all entries of one `grp` consecutively.
-/

namespace JSP773.TriC0

/-! ## Certificate data -/

/-- One certificate row `C · f^{2a} g^{2b} B_k`, with `C = cp − cn`. -/
structure Row where
  a : Nat
  b : Nat
  cp : Nat
  cn : Nat

/-- One monomial `z ∏_{i ∈ c} F_i ∏_{i ∈ d} G_i` of `B_k`, with `z = zp − zn`. -/
structure Mono where
  c : List Nat
  d : List Nat
  zp : Nat
  zn : Nat

/-- `B_k`: homogeneous of degree `u` in `F`, `v` in `G`. -/
structure Jet where
  u : Nat
  v : Nat
  ms : List Mono

/-- A whole certificate.  `rows` is grouped by `k` and aligned with `jets`; `shF`, `shG` are the
label-code place values `β^{i−1}` and `β^{o+i−1}` for `i = 1, …, o`. -/
structure Cert where
  w : Nat
  o : Nat
  s : Nat
  t0 : Nat
  A : Nat
  B : Nat
  shF : List Nat
  shG : List Nat
  jets : List Jet
  rows : List (List Row)

/-! ## Labelled monomials -/

/-- A labelled monomial `S^{D₁} T^{D₂}` with coefficient `p − n`, exponent of `p` equal to `u2`
and of `q` equal to `v2`, total label weight `sp = ΣD₁ + ΣD₂`. -/
structure Ent where
  key : Nat
  grp : Nat
  sp : Nat
  u2 : Nat
  v2 : Nat
  p : Nat
  n : Nat
  deriving DecidableEq

/-- Split a sorted list at the first key `≥ k`.  Structural, so the kernel can run it. -/
def splitLt (k : Nat) : List Ent → List Ent × List Ent
  | [] => ([], [])
  | y :: ys =>
    if y.key < k then
      let r := splitLt k ys
      (y :: r.1, r.2)
    else ([], y :: ys)

/-- Add two sorted entry lists, coefficientwise on equal keys.  Recursion is structural in the
first argument (`splitLt` consumes the second), so no well-founded recursion reaches the kernel. -/
def mergeAdd : List Ent → List Ent → List Ent
  | [], ys => ys
  | x :: xs, ys =>
    let r := splitLt x.key ys
    r.1 ++
      (match r.2 with
        | [] => x :: xs
        | y :: ys' =>
          if y.key == x.key then
            { x with p := x.p + y.p, n := x.n + y.n } :: mergeAdd xs ys'
          else x :: mergeAdd xs (y :: ys'))

def negEnts : List Ent → List Ent
  | [] => []
  | e :: es => { e with p := e.n, n := e.p } :: negEnts es

/-- Multiply by `ε_i = (−1)^{i−1}`. -/
def epsEnts (i : Nat) (L : List Ent) : List Ent :=
  if i % 2 == 0 then negEnts L else L

/-- Append the label `i` on the `G`-side (`sideG = true`) or the `F`-side, dropping everything of
label weight above `cap`.  Monotone in `key`, so sortedness is preserved. -/
def shiftEnts (sideG : Bool) (sh i cap : Nat) : List Ent → List Ent
  | [] => []
  | e :: es =>
    if e.sp + i ≤ cap then
      let g := e.grp + sh
      let u2 := if sideG then e.u2 else e.u2 - 1
      let v2 := if sideG then e.v2 - 1 else e.v2
      { key := g * 1024 + u2 * 32 + v2, grp := g, sp := e.sp + i, u2 := u2, v2 := v2,
        p := e.p, n := e.n } :: shiftEnts sideG sh i cap es
    else shiftEnts sideG sh i cap es

/-- One factor `(p ε_i + S_i)` resp. `(q ε_i + T_i)`. -/
def stepIdx (shL : List Nat) (sideG : Bool) (cap i : Nat) (L : List Ent) : List Ent :=
  let sh := shL.getD (i - 1) 0
  mergeAdd (epsEnts i L) (shiftEnts sideG sh i cap L)

def foldIdx (shL : List Nat) (sideG : Bool) (cap : Nat) : List Nat → List Ent → List Ent
  | [], L => L
  | i :: is, L => foldIdx shL sideG cap is (stepIdx shL sideG cap i L)

/-- The expansion of one monomial of `B_k`, truncated to label weight `≤ cap`. -/
def expandMono (two : Bool) (shF shG : List Nat) (cap u v : Nat) (m : Mono) : List Ent :=
  let e0 : Ent := { key := u * 32 + v, grp := 0, sp := 0, u2 := u, v2 := v, p := m.zp, n := m.zn }
  if two then
    foldIdx shF false cap m.c (foldIdx shG true cap m.d [e0])
  else
    -- one-sided route: `F̃_i = p ε_i` exactly, so the `F`-side only contributes `∏ ε_i`
    let sgn := (m.c.foldl (fun acc i => acc + i + 1) 0) % 2
    let e1 : Ent := if sgn == 0 then e0 else { e0 with p := m.zn, n := m.zp }
    foldIdx shG true cap m.d [e1]

def expandMonos (two : Bool) (shF shG : List Nat) (cap u v : Nat) :
    List Mono → List (List Ent)
  | [] => []
  | m :: ms => expandMono two shF shG cap u v m :: expandMonos two shF shG cap u v ms

def mergeRound : List (List Ent) → List (List Ent)
  | a :: b :: rest => mergeAdd a b :: mergeRound rest
  | l => l

/-- Merge a family of sorted lists in a balanced tree: `|result| · log₂ n` merge steps instead of
the `n · |result|` of a left fold.  Both the per-monomial sum inside a `B_k` and the sum over `k`
inside a block go through this; with a left fold the ten sample blocks of `triple-high` took over
six minutes, with the tree 20 s. -/
def mergeFuel : Nat → List (List Ent) → List Ent
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | f + 1, l => mergeFuel f (mergeRound l)

/-- The fuel is `|l| + 1`, so the `0` case (which would silently return `[]`, and a block check
against an empty `E` passes vacuously) is unreachable: `T8` discharges that with
`mergeRound` halving the length. -/
def mergeAll (l : List (List Ent)) : List Ent := mergeFuel (l.length + 1) l

/-- The expansion of `B_k`, truncated to label weight `≤ cap`. -/
def expandPoly (two : Bool) (shF shG : List Nat) (cap u v : Nat) (ms : List Mono) : List Ent :=
  mergeAll (expandMonos two shF shG cap u v ms)

/-- Drop zero entries and put every coefficient on one side, so that scaling by the aggregate
costs one multiplication. -/
def normEnts : List Ent → List Ent
  | [] => []
  | e :: es =>
    if e.p == e.n then normEnts es
    else if e.n ≤ e.p then { e with p := e.p - e.n, n := 0 } :: normEnts es
    else { e with p := 0, n := e.n - e.p } :: normEnts es

/-! ## Aggregating the big coefficients -/

def binom (n k : Nat) : Nat := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- The factor a row with exponent `a` contributes at level `X`.  Outer level (`center = false`,
`f(τ) = ±1`): `X = A + i` and the factor is `binom a i`.  Centre level (`f(τ) = 0`): `X = s + 2a`
and the factor is `1`, the `(−2)^u` being pulled out in `zOf`. -/
def facTab (center : Bool) (sBase aBase X bound : Nat) : List Nat :=
  (List.range (bound + 1)).map fun a =>
    if center then (if sBase + 2 * a == X then 1 else 0)
    else if X < aBase then 0 else binom a (X - aBase)

/-- `Σ_rows C · facF(a) · facG(b)` over the rows of one `k`. -/
def aggK (fTab gTab : List Nat) : List Row → Nat → Nat → Nat × Nat
  | [], P, N => (P, N)
  | r :: rs, P, N =>
    let c := (fTab.getD r.a 0) * (gTab.getD r.b 0)
    if c == 0 then aggK fTab gTab rs P N
    else aggK fTab gTab rs (P + r.cp * c) (N + r.cn * c)

/-- The aggregate of one `k` as (sign, magnitude). -/
def zOf (centF centG : Bool) (fTab gTab : List Nat) (j : Jet) (rs : List Row) : Bool × Nat :=
  let s := aggK fTab gTab rs 0 0
  let mag := if s.2 ≤ s.1 then s.1 - s.2 else s.2 - s.1
  let mul := (if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1)
  let par := ((if centF then j.u else 0) + (if centG then j.v else 0)) % 2
  (xor (decide (s.1 < s.2)) (par == 1), mag * mul)

/-- Scale a normalised expansion by the aggregate: one big multiplication per entry. -/
def scaleEnts (sgn : Bool) (mag : Nat) : List Ent → List Ent
  | [] => []
  | e :: es =>
    let val := (if e.n == 0 then e.p else e.n) * mag
    let neg := xor sgn (!(e.n == 0))
    { e with p := if neg then 0 else val, n := if neg then val else 0 } :: scaleEnts sgn mag es

/-- Stage 1: `E[(D₁, D₂, u₂, v₂)] = Σ_k z_k · c_k(D₁, D₂)`. -/
def rowsE (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) : List Jet → List (List Row) → List (List Ent)
  | j :: js, rs :: rss =>
    let z := zOf centF centG fTab gTab j rs
    if z.2 == 0 then rowsE two shF shG centF centG fTab gTab cap js rss
    else
      let L := normEnts (expandPoly two shF shG cap j.u j.v j.ms)
      scaleEnts z.1 z.2 L :: rowsE two shF shG centF centG fTab gTab cap js rss
  | _, _ => []

def buildE (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) (js : List Jet) (rss : List (List Row)) : List Ent :=
  mergeAll (rowsE two shF shG centF centG fTab gTab cap js rss)

/-! ## The hoisted expansion table

The expansion of `B_k` does not depend on the block, only on the truncation `cap = w − X − Y − 1`,
and a smaller `cap` only *removes* entries (labels are never destroyed by a later factor), so
`filterCap cap (expandAll … capMax) = expandAll … cap`.  The whole table is therefore computed once
per certificate instead of once per block, which is what makes the check affordable. -/

def expandAll (two : Bool) (shF shG : List Nat) (cap : Nat) : List Jet → List (List Ent)
  | [] => []
  | j :: js =>
    normEnts (expandPoly two shF shG cap j.u j.v j.ms) :: expandAll two shF shG cap js

def filterCap (cap : Nat) : List Ent → List Ent
  | [] => []
  | e :: es => if e.sp ≤ cap then e :: filterCap cap es else filterCap cap es

/-- Stage 1 against a precomputed table: the scaled contribution of every `k`, unmerged. -/
def rowsET (centF centG : Bool) (fTab gTab : List Nat) (cap : Nat) :
    List Jet → List (List Row) → List (List Ent) → List (List Ent)
  | j :: js, rs :: rss, L :: Ls =>
    let z := zOf centF centG fTab gTab j rs
    if z.2 == 0 then rowsET centF centG fTab gTab cap js rss Ls
    else scaleEnts z.1 z.2 (filterCap cap L) :: rowsET centF centG fTab gTab cap js rss Ls
  | _, _, _ => []

/-- Stage 1 against a precomputed table. -/
def buildET (centF centG : Bool) (fTab gTab : List Nat) (cap : Nat)
    (js : List Jet) (rss : List (List Row)) (Ls : List (List Ent)) : List Ent :=
  mergeAll (rowsET centF centG fTab gTab cap js rss Ls)

/-! ## Evaluating at `(p, q)` -/

def powList (b : Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => let L := powList b n; L ++ [(L.getD n 1) * b]

/-- Stage 2: one scan of `E` per `(p, q)`; entries of equal `grp` are adjacent, so the sum over
each label class is checked as the scan leaves it. -/
def checkScan (w lim : Nat) (pT qT : List Nat) : List Ent → Nat → Nat → Nat → Bool
  | [], _, P, N => P == N
  | e :: es, g, P, N =>
    if e.grp == g then
      if lim + e.sp < w then
        let m := (pT.getD e.u2 0) * (qT.getD e.v2 0)
        if e.n == 0 then checkScan w lim pT qT es g (P + e.p * m) N
        else checkScan w lim pT qT es g P (N + e.n * m)
      else checkScan w lim pT qT es g P N
    else if P == N then
      if lim + e.sp < w then
        let m := (pT.getD e.u2 0) * (qT.getD e.v2 0)
        if e.n == 0 then checkScan w lim pT qT es e.grp (e.p * m) 0
        else checkScan w lim pT qT es e.grp 0 (e.n * m)
      else checkScan w lim pT qT es e.grp 0 0
    else false

/-- The `(p, q)` with `p, q ≥ 1` and `pX + qY < w`. -/
def pqList (w X Y : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun p0 =>
    (List.range w).filterMap fun q0 =>
      if X * (p0 + 1) + Y * (q0 + 1) < w then some (p0 + 1, q0 + 1) else none

/-- **One block of the marked-point check.**  `centF`/`centG` select the level `r`/`h`
(`false` = outer, `r = 1`; `true` = centre, `r = −2`). -/
def blockOK (two : Bool) (cert : Cert) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildE two cert.shF cert.shG centF centG fTab gTab cap cert.jets cert.rows)
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

/-- **One block, against the hoisted table.**  Together with
`Ltab = expandAll two cert.shF cert.shG capMax cert.jets` (one `decide +kernel` per certificate)
this says exactly what `blockOK` says. -/
def blockOKT (cert : Cert) (Ltab : List (List Ent)) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildET centF centG fTab gTab cap cert.jets cert.rows Ltab)
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

/-- Keep only the label classes `g0 ≤ grp < g1`. -/
def filterGrp (g0 g1 : Nat) : List Ent → List Ent
  | [] => []
  | e :: es => if g0 ≤ e.grp && e.grp < g1 then e :: filterGrp g0 g1 es else filterGrp g0 g1 es

/-- **One block, restricted to the label classes `g0 ≤ grp < g1`.**  The equations of a block are
indexed by `(p, q, grp)`, so a block splits along `grp` into independent declarations; only the row
aggregation (cheap) is repeated.  This is the knob that keeps one `decide +kernel` inside a memory
budget when a whole block would not fit. -/
def blockOKG (cert : Cert) (Ltab : List (List Ent)) (centF centG : Bool) (X Y g0 g1 : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := filterGrp g0 g1
      (normEnts (buildET centF centG fTab gTab cap cert.jets cert.rows Ltab))
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

/-- All blocks of one level pair that carry a row, as a chunk for one declaration. -/
def chunkOKT (cert : Cert) (Ltab : List (List Ent)) (bs : List (Bool × Bool × Nat × Nat)) : Bool :=
  bs.all fun b => blockOKT cert Ltab b.1 b.2.1 b.2.2.1 b.2.2.2

/-! ## The specification

`specCoef` is the coefficient the maths layer (plan_C §1.4 step 4) needs, written as a plain double
sum with no sorting, merging, aggregation or truncation — nothing a reader has to trust.  `T8` has
to prove `blockOKT … = true → specCoef … = 0` for every label pair in range; `blockOK`,
`blockOKT`, `blockOKG` above are the same quantity rearranged for the kernel. -/

/-- `subCoef l D` = `Σ` over the ways of choosing the sub-multiset `D` of the index list `l`, of
`∏_{i ∈ l \ D} ε_i` with `ε_i = (−1)^{i−1}`: the coefficient of `S^D` in `∏_{i ∈ l} (ε_i + S_i)`. -/
def subCoef : List Nat → List Nat → Int
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: l, D =>
    (if D.contains i then subCoef l (D.erase i) else 0) +
      (if i % 2 == 0 then -1 else 1) * subCoef l D

/-- `Σ_rows C · facF(a) · facG(b)`, times `r^u h^v`: the aggregate of one `k`, as an `Int`. -/
def rowAgg (cert : Cert) (centF centG : Bool) (X Y k : Nat) : Int :=
  let j := cert.jets.getD k ⟨0, 0, []⟩
  let fac (center : Bool) (sBase aBase Z a : Nat) : Int :=
    if center then (if sBase + 2 * a == Z then 1 else 0)
    else if Z < aBase then 0 else (binom a (Z - aBase) : Int)
  let sum := (cert.rows.getD k []).foldl
    (fun acc r => acc + ((r.cp : Int) - r.cn) * fac centF cert.s cert.A X r.a *
      fac centG cert.t0 cert.B Y r.b) 0
  sum * (if centF then (-2) ^ j.u else 1) * (if centG then (-2) ^ j.v else 1)

/-- **The specification.**  The coefficient of `ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `x^w J` at the level
pair `(r, h)` and multiplicities `(p, q)`.  For the one-sided route `D₁ = []`. -/
def specCoef (cert : Cert) (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat) : Int :=
  (List.range cert.jets.length).foldl (fun acc k =>
    let j := cert.jets.getD k ⟨0, 0, []⟩
    acc + rowAgg cert centF centG X Y k *
      (j.ms.foldl (fun a m =>
        a + ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) 0) *
      (p : Int) ^ (j.u - D₁.length) * (q : Int) ^ (j.v - D₂.length)) 0

/-! ## A naive variant, for comparing the cost of the `T8` bridge

`blockOKNaive` does no aggregation by `k` at all: every row is expanded on its own.  It is the
shape a soundness proof would have if the checker *were* the specification. -/
def buildENaive (two : Bool) (shF shG : List Nat) (centF centG : Bool) (fTab gTab : List Nat)
    (cap : Nat) : List Jet → List (List Row) → List Ent → List Ent
  | j :: js, rs :: rss, acc =>
    let L := normEnts (expandPoly two shF shG cap j.u j.v j.ms)
    let acc' := rs.foldl (fun acc r =>
      let c := (fTab.getD r.a 0) * (gTab.getD r.b 0)
      if c == 0 then acc
      else
        let mul := (if centF then 1 <<< j.u else 1) * (if centG then 1 <<< j.v else 1)
        let par := ((if centF then j.u else 0) + (if centG then j.v else 0)) % 2
        let P := r.cp * c * mul
        let N := r.cn * c * mul
        let mag := if N ≤ P then P - N else N - P
        mergeAdd (scaleEnts (xor (decide (P < N)) (par == 1)) mag L) acc) acc
    buildENaive two shF shG centF centG fTab gTab cap js rss acc'
  | _, _, acc => acc

def blockOKNaive (two : Bool) (cert : Cert) (centF centG : Bool) (X Y : Nat) : Bool :=
  if X == 0 || Y == 0 || decide (cert.w ≤ X + Y) then false
  else
    let fTab := facTab centF cert.s cert.A X cert.w
    let gTab := facTab centG cert.t0 cert.B Y cert.w
    let cap := cert.w - X - Y - 1
    let E := normEnts (buildENaive two cert.shF cert.shG centF centG fTab gTab cap cert.jets cert.rows [])
    (pqList cert.w X Y).all fun pq =>
      match E with
      | [] => true
      | e :: _ =>
        checkScan cert.w (X * pq.1 + Y * pq.2) (powList pq.1 cert.w) (powList pq.2 cert.w) E
          e.grp 0 0

end JSP773.TriC0
