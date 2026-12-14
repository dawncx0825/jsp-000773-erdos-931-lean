import JSP773.TriC0

/-!
# Appendix C (k = ℓ = 3): the `infinity` / `ends` / `noroot` checkers (tasks T11–T13), data layer

This file carries the *computable* side of the three auxiliary steps of plan_C §1.6 / §3.5, i.e.
of the three functions `infinity`, `ends`, `noroot` of `src/data/verify_931_triples.py`.  The
soundness statements live in `JSP773.TriC3Sound`; no `import Mathlib` here, so that these can be
evaluated by `decide +kernel` next to the certificate data modules (`JSP773.Cert.TriC0*Data`).

## What the three steps are

With `J = f^s g^{t₀} (f²−1)^A (g²−1)^B · Σ C_{abk} f^{2a} g^{2b} B_k(F, G)` and `ρ = n/m` the slope,
every certificate row `(a, b, k, C)` contributes to `J` a term whose degree at `∞` is governed by

* `i = 2u_k − 2a − s − 2A` and `j = 2v_k − 2b − t₀ − 2B`  (`rowI`, `rowJ`),

the term being `O(t^{−m·i − n·j − w})`.  plan_C §1.6:

1. **`slackOK` (plan_C's `infinity`, task T11).** Every row satisfies `i + j·ρ ≥ I + J·ρ` at the two
   ends `ρ = lo, hi` of the slope range, with `(I, J) = (−1, 1)`; by linearity this then holds on
   the whole range, and at an *interior* `ρ` equality forces `(i, j) = (I, J)` — so the main class
   alone produces the leading term.  The same inequality is what bounds `ord₀ ≥ (n−m) − w` at the
   second pole in the two-pole configuration.
2. **`classPoly` (the leading coefficient).** The coefficient of `t^{−w−(n−m)}` in `J` is
   `λ μ⁻¹ (−2m)^w P(ρ)/w!` with `P` the integer polynomial built here: exactly the list `poly` of
   `verify_931_triples.py:infinity`, **raw** (length `w + 1`, no powers of `X` stripped and no
   content divided out), indexed by `Σd`, so that `ph (classPoly c (-1) 1) m n` is `P` evaluated
   homogeneously at `ρ = n/m`.
3. **`norootOK` (plan_C's `noroot`, task T13).**  `P` has no zero on the *closed* slope range.  The
   route taken is the Bernstein one of plan_C §3.5 (second bullet), not the rational-root/mod-`p`
   one: with `Δ = hn·ld − ln·hd`, `U = ld·N − ln·M`, `V = hn·M − hd·N` one has `Δ·M = hd·U + ld·V`
   and `Δ·N = hn·U + ln·V`, hence `Δ^w · P^h(M, N) = Σ_k A_k V^k U^{w−k}` where the `A_k` are the
   coefficients computed by `bern`.  On the closed range `U, V ≥ 0`, so all `A_k` of one strict sign
   already give `P^h(M, N) ≠ 0`.  This needs no content division (the content of `P` is divisible by
   `7` for all three ranges) and covers the two closed endpoints of `triple-middle` for free.
4. **`endsOK` (plan_C's `ends`, task T13).**  At a closed endpoint several `(i, j)` classes tie for
   the leading degree; the non-main ones must sum to zero there, which is
   `ph (classPoly c i j) xd xn = 0` for `x = xn/xd` the endpoint.

Conventions: the slope range is `[ln/ld, hn/hd]`; a slope is carried homogeneously as a pair
`(M, N)` with `M > 0`, standing for `ρ = N/M`, so that nothing but integer arithmetic occurs.
-/

namespace JSP773.TriC3

open JSP773.TriC0

/-! ## Integer binary forms -/

/-- `natSum [i₁, …, i_r] = i₁ + ⋯ + i_r` (kept local: `JSP773.TriC0` is `Mathlib`-free). -/
def natSum : List Nat → Nat
  | [] => 0
  | i :: l => i + natSum l

/-- `ph P M N = Σ_j P_j N^j M^{d−j}`, `d = P.length − 1`: the degree-`d` binary form whose
coefficient list is `P`, indexed by the power of `N`. -/
def ph (P : List Int) (M N : Int) : Int :=
  match P with
  | [] => 0
  | p :: Q => p * M ^ Q.length + N * ph Q M N

/-- Multiply a binary form by the linear form `cU·U + cV·V` (the degree goes up by one). -/
def mulLin (cU cV : Int) (A : List Int) : List Int :=
  List.zipWith (· + ·) (A.map (fun a => cU * a) ++ [0]) (0 :: A.map (fun a => cV * a))

/-- The binary form `(cU·U + cV·V)^e`. -/
def powForm (cU cV : Int) : Nat → List Int
  | 0 => [1]
  | e + 1 => mulLin cU cV (powForm cU cV e)

/-- **The Bernstein transform.**  `bern hd ld hn ln P` is the coefficient list of the binary form
`P^h(hd·U + ld·V, hn·U + ln·V)`; see `JSP773.TriC3Sound.ph_bern`. -/
def bern (hd ld hn ln : Int) : List Int → List Int
  | [] => []
  | p :: Q =>
      List.zipWith (· + ·) ((powForm hd ld Q.length).map (fun x => p * x))
        (mulLin hn ln (bern hd ld hn ln Q))

/-- All coefficients strictly negative. -/
def allNeg (A : List Int) : Bool := A.all (fun a => decide (a < 0))

/-- All coefficients strictly positive. -/
def allPos (A : List Int) : Bool := A.all (fun a => decide (0 < a))

/-- A nonempty coefficient list all of whose entries have one and the same strict sign. -/
def sameSign (A : List Int) : Bool := !A.isEmpty && (allNeg A || allPos A)

/-- `[ln/ld, hn/hd]` is a genuine nondegenerate range of slopes. -/
def intervalOK (ln ld hn hd : Int) : Bool :=
  decide (0 < ld) && decide (0 < hd) && decide (ln * hd < hn * ld)

/-! ## The classes of the certificate rows -/

/-- `i = 2u − 2a − s − 2A`: the exponent of `λ⁻¹` of a row, i.e. its `I`. -/
def rowI (c : Cert) (u a : Nat) : Int := 2 * (u : Int) - 2 * (a : Int) - (c.s : Int) - 2 * (c.A : Int)

/-- `j = 2v − 2b − t₀ − 2B`: the exponent of `μ⁻¹` of a row, i.e. its `J′`. -/
def rowJ (c : Cert) (v b : Nat) : Int :=
  2 * (v : Int) - 2 * (b : Int) - (c.t0 : Int) - 2 * (c.B : Int)

/-- The classes `(i, j)` of the certificate's rows, with multiplicity, in the order the rows are
stored.  `rows` is grouped by `k` and aligned with `jets` (`certWF3` checks the lengths). -/
def classesGo (c : Cert) : List Jet → List (List Row) → List (Int × Int)
  | jt :: js, rs :: rss =>
      rs.map (fun r => (rowI c jt.u r.a, rowJ c jt.v r.b)) ++ classesGo c js rss
  | _, _ => []

/-- The classes `(i, j)` of the certificate's rows, with multiplicity. -/
def rowClasses (c : Cert) : List (Int × Int) := classesGo c c.jets c.rows

/-! ## The class polynomial -/

/-- `facN n = n!`. -/
def facN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * facN n

/-- `facProd [ν₁, …, ν_r] = ∏ (ν_i − 1)!`, the `D` of `verify_931_triples.py`. -/
def facProd : List Nat → Nat
  | [] => 1
  | i :: l => facN (i - 1) * facProd l

/-- `zeros n` is the zero coefficient list of length `n`. -/
def zeros : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- Add `v` to the entry at index `i` (out-of-range: no change). -/
def addAt : Nat → Int → List Int → List Int
  | _, _, [] => []
  | 0, v, x :: xs => (x + v) :: xs
  | i + 1, v, x :: xs => x :: addAt i v xs

/-- The coefficient `C · z · (w!/D) · (−1)^{u+v}` contributed by one monomial of a `B_k`;
`neg` is `(−1)^{u+v} = −1`. -/
def monoCoef (fw : Nat) (neg : Bool) (C : Int) (m : Mono) : Int :=
  if neg then -(C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int))
  else C * ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)

/-- Accumulate the monomials of one `B_k`, each placed at index `Σd`. -/
def monoAdd (fw : Nat) (neg : Bool) (C : Int) : List Mono → List Int → List Int
  | [], acc => acc
  | m :: ms, acc => monoAdd fw neg C ms (addAt (natSum m.d) (monoCoef fw neg C m) acc)

/-- Accumulate every row of class `(I, J)` over the groups of the certificate. -/
def classGo (c : Cert) (fw : Nat) (I J : Int) :
    List Jet → List (List Row) → List Int → List Int
  | jt :: js, rs :: rss, acc =>
      classGo c fw I J js rss
        (rs.foldl
          (fun ac r =>
            if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
              monoAdd fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : Int) - (r.cn : Int)) jt.ms ac
            else ac)
          acc)
  | _, _, acc => acc

/-- **The class polynomial.**  `classPoly c I J` is the coefficient list, of length `c.w + 1` and
indexed by the power `Σd` of the slope, of
`Σ_{rows of class (I,J)} C · (−1)^{u+v} · Σ_{(c,d,z) ∈ B_k} z · (w!/∏(ν−1)!) · X^{Σd}`.
For `(I, J) = (−1, 1)` this is the `P` of plan_C §1.6, raw (`verify_931_triples.py:infinity`). -/
def classPoly (c : Cert) (I J : Int) : List Int :=
  classGo c (facN c.w) I J c.jets c.rows (zeros (c.w + 1))

/-! ### The denotation of `classPoly`

`classVal` is `classPoly` evaluated homogeneously at `(M, N)`, written directly as the sum over the
rows of the class that plan_C §1.6 displays.  `JSP773.TriC3Sound.ph_classPoly` proves
`ph (classPoly c I J) M N = classVal c I J M N` whenever `certWF3 c` holds; this is the statement
that gives `classPoly` its meaning, and it is where `Σc + Σd = w` is used. -/

/-- One `B_k`'s contribution, as a value rather than as a coefficient list. -/
def monoSpec (fw : Nat) (neg : Bool) (C M N : Int) : List Mono → Int
  | [] => 0
  | m :: ms => monoCoef fw neg C m * N ^ natSum m.d * M ^ natSum m.c + monoSpec fw neg C M N ms

/-- The contribution of the rows of one group that lie in the class `(I, J)`. -/
def rowsSpec (c : Cert) (fw : Nat) (I J M N : Int) (jt : Jet) : List Row → Int
  | [] => 0
  | r :: rs =>
      (if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
        monoSpec fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : Int) - (r.cn : Int)) M N jt.ms
      else 0) + rowsSpec c fw I J M N jt rs

/-- The contribution of all groups. -/
def classSpec (c : Cert) (fw : Nat) (I J M N : Int) : List Jet → List (List Row) → Int
  | jt :: js, rs :: rss => rowsSpec c fw I J M N jt rs + classSpec c fw I J M N js rss
  | _, _ => 0

/-- **The value of the class polynomial at the slope `N/M`**, as a sum over the certificate's rows:
`Σ_{rows of class (I,J)} C · (−1)^{u+v} · Σ_{(c,d,z) ∈ B_k} z · (w!/∏(ν−1)!) · N^{Σd} M^{Σc}`. -/
def classVal (c : Cert) (I J M N : Int) : Int :=
  classSpec c (facN c.w) I J M N c.jets c.rows

/-! ## The three checks -/

/-- Well-formedness of one monomial of a `B_k` of bidegree `(u, v)`: bidegree `(u, v)` exactly,
weight `w` exactly, labels in `[1, o]`, and `∏(ν−1)! ∣ w!` (so that `w!/∏(ν−1)!` is exact).
`JSP773.TriC1.certWF` checks neither the bidegree nor the weight, and both are needed here: the
first for `rowI`/`rowJ`, the second for `Σd ≤ w`, i.e. for `classPoly` to lose no term. -/
def monoWF (w o u v fw : Nat) (m : Mono) : Bool :=
  decide (m.c.length = u) && decide (m.d.length = v) &&
    decide (natSum m.c + natSum m.d = w) &&
    m.c.all (fun i => decide (1 ≤ i) && decide (i ≤ o)) &&
    m.d.all (fun i => decide (1 ≤ i) && decide (i ≤ o)) &&
    decide (facProd (m.c ++ m.d) * (fw / facProd (m.c ++ m.d)) = fw)

/-- Well-formedness of a list of `B_k`'s.  Split out so that the kernel replay can be chunked
along the `jets` blocks of the generated data module and glued with `jetsWF_append`. -/
def jetsWF (w o : Nat) (js : List Jet) : Bool :=
  js.all (fun jt => jt.ms.all (monoWF w o jt.u jt.v (facN w)))

/-- **Gluing lemma** for the chunked kernel replay of `jetsWF` (Cloud ruling of 2026-12-14: chunks
must be joined back by a lemma).  No monomial is examined by it. -/
theorem jetsWF_append (w o : Nat) (a b : List Jet) :
    jetsWF w o (a ++ b) = (jetsWF w o a && jetsWF w o b) :=
  List.all_append

/-- Well-formedness of a certificate for the purposes of T11–T13: the prefactor exponents are
positive (plan_C §1.4/§1.5 use `min (s, t₀, A, B) ≥ 1`), the row grouping is aligned with the jet
list, and every monomial is well-formed. -/
def certWF3 (c : Cert) : Bool :=
  decide (1 ≤ c.w) && decide (1 ≤ c.o) && decide (1 ≤ c.s) && decide (1 ≤ c.t0) &&
    decide (1 ≤ c.A) && decide (1 ≤ c.B) &&
    decide (c.rows.length = c.jets.length) &&
    jetsWF c.w c.o c.jets

/-- One class satisfies the slack inequality at both ends of the slope range. -/
def pairSlackOK (ln ld hn hd I J : Int) (x : Int × Int) : Bool :=
  decide (0 ≤ ld * (x.1 - I) + ln * (x.2 - J)) && decide (0 ≤ hd * (x.1 - I) + hn * (x.2 - J))

/-- **`infinity`'s slack check (T11).**  Every row's class satisfies `i + j·ρ ≥ I + J·ρ` at both
ends of `[ln/ld, hn/hd]`. -/
def slackOK (c : Cert) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && (rowClasses c).all (pairSlackOK ln ld hn hd I J)

/-- **`noroot` (T13).**  The class polynomial of `(I, J)` has no zero on the closed slope range. -/
def norootOK (c : Cert) (ln ld hn hd I J : Int) : Bool :=
  intervalOK ln ld hn hd && sameSign (bern hd ld hn ln (classPoly c I J))

/-- The class `x` ties with `(I, J)` at the slope `xn/xd`. -/
def tiesAt (xn xd I J : Int) (x : Int × Int) : Bool :=
  decide (xd * (x.1 - I) + xn * (x.2 - J) = 0)

/-- Equality of classes (no `BEq (Int × Int)` is assumed). -/
def eqPair (x y : Int × Int) : Bool := (x.1 == y.1) && (x.2 == y.2)

/-- **`ends` (T13).**  At the closed endpoint `xn/xd`, `others` lists every class other than
`(I, J)` that ties for the leading degree, and each of them sums to zero there. -/
def endsOK (c : Cert) (I J xn xd : Int) (others : List (Int × Int)) : Bool :=
  (rowClasses c).all
      (fun x => !tiesAt xn xd I J x || eqPair x (I, J) || others.any (eqPair x)) &&
    others.all (fun x => decide (ph (classPoly c x.1 x.2) xd xn = 0))

end JSP773.TriC3
