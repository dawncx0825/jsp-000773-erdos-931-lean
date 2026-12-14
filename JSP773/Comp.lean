/-!
# Appendix D §4.1: the computational side of the rank certificate (no Mathlib)

Kept free of `import Mathlib` so that the kernel evaluations of `certOk` for one record of
`rank-intervals.json` run with a small heap. Soundness lives in `JSP773.DPack` / `JSP773.DCheck`.
-/

namespace JSP773.Comp

/-- Bits `T ≤ b < S` set. -/
def slotMask (S T : Nat) : Nat := (2 ^ (S - T) - 1) <<< T

/-- Bits `S j + T ≤ b < S j + S` set, for `j < r`. -/
def mask (S T : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => mask S T r ||| (slotMask S T <<< (S * r))

/-- The `j`-th base-`2^S` digit. -/
def dig (S n j : Nat) : Nat := (n >>> (S * j)) % 2 ^ S

/-- `n < 2^{S r}` and every digit `< 2^T`. -/
def digOk (S T r n : Nat) : Bool := (n >>> (S * r) == 0) && (n &&& mask S T r == 0)

def P : Nat := 100003
def binom (n k : Nat) : Nat := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1
def pw (b e : Nat) : Nat := b ^ e % P

structure Rec where
  k : Nat
  l : Nat
  Ln : Nat
  Ld : Nat
  op : Bool
  Hn : Nat
  Hd : Nat
  w : Nat
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  I : Int
  J : Int

def stepList (s : Nat) (hi : Int) : List Nat :=
  if hi < (s : Int) then [] else (List.range ((hi - s).toNat / 2 + 1)).map (fun t => s + 2 * t)

/-- Columns `(d, g, h)` = `T^d X^g Y^h`: same parity class, slack weakly above the specified term at
both endpoints, strictly at an included left endpoint and in the interior. -/
def cols (R : Rec) : List (Nat × Nat × Nat) :=
  let A : Int := (R.k : Int) - 1
  let B : Int := (R.l : Int) - 1
  (List.range (R.w + 1)).flatMap fun (d : Nat) =>
    let c : Int := ((d : Int) - R.x) * A - R.x - R.I
    let e : Int := ((R.w : Int) - d - R.y) * B - R.y - R.J
    let h0 : Nat := (((R.v : Int) - B * ((R.w : Int) - d)) % 2).toNat
    (stepList h0 (e + max c 0)).flatMap fun (h : Nat) =>
      let eh : Int := e - h
      let gmax : Int := min (c + (eh * R.Ln) / R.Ld) (c + (eh * R.Hn) / R.Hd)
      let g0 : Nat := (((R.u : Int) - A * d) % 2).toNat
      (stepList g0 gmax).filterMap fun (g : Nat) =>
        let lf : Int := (c - g) * R.Ld + eh * R.Ln
        let rt : Int := (c - g) * R.Hd + eh * R.Hn
        if decide (0 ≤ lf) && decide (0 ≤ rt) && decide (0 < lf * R.Hd + rt * R.Ld) && (R.op || decide (0 < lf))
        then some (d, g, h) else none

def coprimePairs (w : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun a => (List.range w).filterMap fun b =>
    if 1 ≤ a ∧ 1 ≤ b ∧ Nat.gcd a b = 1 then some (a, b) else none

/-- A row of the last factor of (6): derivative row `(e, d, s)` or identity row `r`. -/
inductive Kind
  | cons (uu vv hh : Nat)
  | cap (r : Nat)

def consRows (w x y i j : Nat) : List Kind :=
  let t := (coprimePairs w).flatMap fun pr =>
    (List.range (w - (x + i) * pr.1 - (y + j) * pr.2)).map fun hh => Kind.cons pr.1 pr.2 hh
  if w < t.length then (List.range (w + 1)).map Kind.cap else t

def kap (w : Nat) : Kind → Nat → Nat
  | .cons uu vv hh, d => binom d hh * pw uu d * pw vv (w - d) % P
  | .cap r, d => if d = r then 1 else 0

/-- `X_t = 2t - K` and `W_t = (-1)^t binom(K, t)` mod `P`. -/
def Xn (K t : Nat) : Nat := (2 * t + P - K) % P
def Wn (K t : Nat) : Nat := if t % 2 = 1 then (P - binom K t % P) % P else binom K t % P

/-- First-grid factor of (6) at level `t`, Taylor order `i`, for every column. -/
def sideX (K i t : Nat) (cl : List (Nat × Nat × Nat)) : List Nat :=
  cl.map fun p => pw (Wn K t) p.1 * pw (Xn K t) (p.2.1 - i) * binom p.2.1 i % P

def sideY (L w j s : Nat) (cl : List (Nat × Nat × Nat)) : List Nat :=
  cl.map fun p => pw (Wn L s) (w - p.1) * pw (Xn L s) (p.2.2 - j) * binom p.2.2 j % P

def zip3 : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, c :: cs => (a * b % P * c % P) :: zip3 as bs cs
  | _, _, _ => []

/-- The rows at representative levels, in the order of `verify_ranks.py`. -/
def rowsFlat (R : Rec) : List (List Nat) :=
  let cl := cols R
  let K := R.k - 1
  let L := R.l - 1
  let n := R.w - R.x - R.y
  (List.range n).flatMap fun i =>
    let Rs := (List.range ((K + 2 - (R.u + i) % 2) / 2)).map fun t => sideX K i t cl
    (List.range (n - i)).flatMap fun j =>
      let Ss := (List.range ((L + 2 - (R.v + j) % 2) / 2)).map fun s => sideY L R.w j s cl
      (consRows R.w R.x R.y i j).flatMap fun κ =>
        let cd := cl.map fun p => kap R.w κ p.1
        Rs.flatMap fun ra => Ss.map fun sb => zip3 ra sb cd

def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def chk (S U r : Nat) (np : List Nat) : List (List Nat) → List Nat → Nat → Bool
  | row :: rs, q :: qs, i =>
      (dot row np == 2 ^ (S * i) + P * q) && digOk S U r q && chk S U r np rs qs (i + 1)
  | [], [], _ => true
  | _, _, _ => false

/-- The whole certificate check for one record. -/
def certOk (R : Rec) (S : Nat) (np qp : List Nat) : Bool :=
  let rows := rowsFlat R
  let r := qp.length
  let c := (cols R).length
  decide (c * 2 ^ (17 + 17) ≤ 2 ^ S) && decide (P * 2 ^ (S - 17) < 2 ^ S) &&
    np.length == c && np.all (digOk S 17 r) && chk S (S - 17) r np rows qp 0


/-- Row descriptors `(i, j, κ, t, s)`: Taylor order, last factor, representative levels. -/
def descs (R : Rec) : List (Nat × Nat × Kind × Nat × Nat) :=
  let K := R.k - 1
  let L := R.l - 1
  let n := R.w - R.x - R.y
  (List.range n).flatMap fun i =>
    (List.range (n - i)).flatMap fun j =>
      (consRows R.w R.x R.y i j).flatMap fun κ =>
        (List.range ((K + 2 - (R.u + i) % 2) / 2)).flatMap fun t =>
          (List.range ((L + 2 - (R.v + j) % 2) / 2)).map fun s => (i, j, κ, t, s)

/-- The entry of (6) mod `P` for a descriptor and a column. -/
def entN (R : Rec) (D : Nat × Nat × Kind × Nat × Nat) (p : Nat × Nat × Nat) : Nat :=
  (pw (Wn (R.k - 1) D.2.2.2.1) p.1 * pw (Xn (R.k - 1) D.2.2.2.1) (p.2.1 - D.1) * binom p.2.1 D.1 % P) *
    (pw (Wn (R.l - 1) D.2.2.2.2) (R.w - p.1) * pw (Xn (R.l - 1) D.2.2.2.2) (p.2.2 - D.2.1) *
      binom p.2.2 D.2.1 % P) % P * kap R.w D.2.2.1 p.1 % P

/-- Default descriptor (for `getD`). -/
def dD : Nat × Nat × Kind × Nat × Nat := (0, 0, .cap 0, 0, 0)


/-- The `idx`-th row of (6) mod `P`. -/
def rowAt (R : Rec) (idx : Nat) : List Nat := (cols R).map (entN R ((descs R).getD idx dD))

/-- The packed check for one row. -/
def rowChk (R : Rec) (S U r : Nat) (np : List Nat) (qp : List Nat) (i : Nat) : Bool :=
  (dot (rowAt R i) np == 2 ^ (S * i) + P * qp.getD i 0) && digOk S U r (qp.getD i 0)

/-- The packed check for the rows `lo, .., lo + n - 1`: one small kernel evaluation. -/
def blockChk (R : Rec) (S U r : Nat) (np qp : List Nat) (lo n : Nat) : Bool :=
  (List.range' lo n).all (rowChk R S U r np qp)

/-- The bounds and digit checks, once per record. -/
def headChk (R : Rec) (S : Nat) (np qp : List Nat) : Bool :=
  let r := qp.length
  let c := (cols R).length
  decide (c * 2 ^ (17 + 17) ≤ 2 ^ S) && decide (P * 2 ^ (S - 17) < 2 ^ S) &&
    np.length == c && np.all (digOk S 17 r) && (descs R).length == r


/-- One row of (6) in factorized form: the two grid sides are shared between the rows of a block
that agree on `(i, t)` resp. `(j, s)`, which is what makes the kernel evaluation cheap. -/
def rowOf (R : Rec) (D : Nat × Nat × Kind × Nat × Nat) : List Nat :=
  let cl := cols R
  zip3 (sideX (R.k - 1) D.1 D.2.2.2.1 cl) (sideY (R.l - 1) R.w D.2.1 D.2.2.2.2 cl)
    (cl.map fun p => kap R.w D.2.2.1 p.1)

/-- The rows `lo, .., lo + n - 1` of (6). -/
def blockRows (R : Rec) (lo n : Nat) : List (List Nat) :=
  (((descs R).drop lo).take n).map (rowOf R)

/-- The packed check for a list of consecutive rows starting at index `i0`. -/
def chk2 (S U r : Nat) (np qp : List Nat) : List (List Nat) → Nat → Bool
  | row :: rs, i =>
      (dot row np == 2 ^ (S * i) + P * qp.getD i 0) && digOk S U r (qp.getD i 0) &&
        chk2 S U r np qp rs (i + 1)
  | [], _ => true

/-- The packed check for the rows `lo, .., lo + n - 1`, as a slice of `rowsFlat`: the grid sides are
built once per declaration and the skipped rows cost only list-spine steps. -/
def blockChk2 (R : Rec) (S U r : Nat) (np qp : List Nat) (lo n : Nat) : Bool :=
  chk2 S U r np qp (((rowsFlat R).drop lo).take n) lo


end JSP773.Comp
