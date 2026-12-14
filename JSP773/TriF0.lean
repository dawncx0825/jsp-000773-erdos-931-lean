import JSP773.TriD0

/-!
# `noroot`'s rational-root / mod-`p` fallback: the computable layer

`JSP773.TriD.norootOKG` is a **sign test**: it passes only when the class polynomial `P` has no
*real* zero on the closed slope range.  Six of the 48 §5 identities of the five length pairs
`(4,3)`, `(5,3)`, `(5,4)`, `(6,3)`, `(7,3)` cannot be covered by any sign test, because `P` takes
opposite signs at the two ends of the range and a real zero genuinely lies inside:

| `(k, ℓ)` | range | `(I, J)` | `deg P` | content | `sign P` at the ends |
|---|---|---|---|---|---|
| `(4, 3)` | `[4/3, 7/5)`  | `(7, -5)`  | 13 | `2^57 3^20 5^3 · 7 · 11 · 13` | `-, +` |
| `(4, 3)` | `[7/5, 3/2)`  | `(-4, 3)`  | 13 | `2^54 3^18 5^3 · 7 · 11 · 13` | `+, -` |
| `(5, 3)` | `[3/2, 8/5)`  | `(8, -5)`  |  9 | `2^65 3^12 5^4 · 7`            | `-, +` |
| `(6, 3)` | `[2, 11/5)`   | `(11, -5)` | 11 | `2^84 3^14 5^14 7^2 · 11`      | `-, +` |
| `(6, 3)` | `[5/2, 3)`    | `(3, -1)`  |  9 | `2^76 3^12 5^12 · 7`           | `+, -` |
| `(7, 3)` | `(5/2, 8/3)`  | `(3, -1)`  |  9 | `2^81 3^19 5^11 7^3`           | `-, +` |

What the mathematics needs is less than real nonvanishing: the slope is `ρ = n/m` with `m, n`
the pole orders, so only the **rational** points of the range matter.  `src/data/verify_small.py`
reaches the same conclusion through `verify_931_triples.py:noroot`, which

1. divides out the linear factors at the rational points *outside* the range (for all six this is
   exactly `trim`: a power of `X` and a power of the variable at infinity),
2. divides out the content, and
3. exhibits a prime `p` such that the remaining factor has no root in `𝔽_p` and a leading
   coefficient prime to `p`, which rules out every rational root at once.

This file is that route, as a `Bool` checker in the style of `JSP773/TriD0.lean` (no
`import Mathlib`, so the data layer can discharge it by `decide +kernel`).  Soundness is in
`JSP773/TriF1.lean`, the two capstones in `JSP773/TriF2.lean`.

Two deviations from the Python, both simplifications:

* step 3 is run **projectively** — over all pairs `(a, b) ∈ [0, p)² ∖ {(0, 0)}` rather than over
  `𝔽_p ∪ {∞}` — which needs no modular inverse, and, because the only use of `p` is that
  `p ∣ m ∧ p ∣ n` contradicts `gcd(m, n) = 1`, **no primality** either: `1 < p` suffices, and the
  checker is free to be handed a composite (it will simply fail).  `modPairsOK` evaluates `ph` on
  the *unreduced* coefficients, so no coefficient reduction has to be justified;
* step 1's candidate root is not searched for but supplied, and the certificate that it lies
  outside the closed range is `JSP773.TriC3.sameSign` applied to the Bernstein transform of the
  linear form itself — the same test `norootOKG` uses, so one soundness lemma serves both.
-/

namespace JSP773.TriF

open JSP773.TriC0 JSP773.TriC3 JSP773.TriD

/-! ## The linear factor attached to a candidate rational root -/

/-- The binary form `l·N − h·M` of the candidate root `ρ = h/l`, as a coefficient list.
`(h, l) = (0, 1)` is the root `ρ = 0` (the factor `N`) and `(1, 0)` the root at infinity (the
factor `−M`), which is how `verify_931_triples.py:trim` strips a leading and a trailing zero. -/
def linForm (r : Int × Int) : List Int := [-r.1, r.2]

/-- The value `l·N − h·M` of that form at the slope `N/M`. -/
def linVal (r : Int × Int) (M N : Int) : Int := r.2 * N - r.1 * M

/-- Multiply a binary form by `∏ (l_i·N − h_i·M)`, the roots innermost first. -/
def mulRoots : List (Int × Int) → List Int → List Int
  | [], A => A
  | r :: rs, A => mulLin (-r.1) r.2 (mulRoots rs A)

/-- The value `∏ (l_i·n − h_i·m)` of that product of linear forms. -/
def rootsVal : List (Int × Int) → Int → Int → Int
  | [], _, _ => 1
  | r :: rs, M, N => linVal r M N * rootsVal rs M N

/-- **The candidate root `h/l` lies outside the closed range** `[ln/ld, hn/hd]`: the Bernstein sign
test of `JSP773.TriC3.norootOK`, applied to the linear form itself.  Explicitly, the two Bernstein
coefficients are `l·hn − h·hd` and `l·ln − h·ld`, so the test says that `h/l` is on one and the
same side of both ends; `l = 0` (the root at infinity) passes because `ld, hd > 0`. -/
def linOutside (ln ld hn hd : Int) (r : Int × Int) : Bool :=
  sameSign (bern hd ld hn ln (linForm r))

/-! ## The mod-`p` test -/

/-- The form does not vanish mod `p` at the projective point `(a : b)`; the point `(0 : 0)` is not
a point and is skipped. -/
def modPairOK (p : Int) (Q : List Int) (a b : Int) : Bool :=
  ((a == 0) && (b == 0)) || !(ph Q a b % p == 0)

/-- One row `a` of the `p × p` scan. -/
def modRowOK (p : Int) (Q : List Int) (a : Int) : Bool :=
  (List.range p.toNat).all (fun j => modPairOK p Q a (j : Int))

/-- **`Q` has no projective zero mod `p`.**  Together with `1 < p` this rules out every rational
zero of `Q`: a zero `n/m` in lowest terms would give a projective zero at `(m mod p : n mod p)`,
and that point is `(0 : 0)` only if `p` divides `gcd(m, n) = 1`. -/
def modPairsOK (p : Int) (Q : List Int) : Bool :=
  (List.range p.toNat).all (fun i => modRowOK p Q (i : Int))

/-! ## The checker -/

/-- **`noroot`'s rational-root / mod-`p` fallback.**  `P` is the class polynomial, `cont` its
content, `roots` the candidate rational roots to be divided out, `Qc` the remaining factor and `p`
the modulus: the checker verifies the exact factorisation `P = cont · ∏(l_i·N − h_i·M) · Qc`, that
every `h_i/l_i` lies outside the closed range `[ln/ld, hn/hd]`, and that `Qc` has no projective
zero mod `p`.  Conclusion (`JSP773.TriF.ph_ne_zero_of_norootRatOK`): `P` has no zero at any
**rational** slope of the closed range — which is all that `JSP773.TriD.JvalG_ne_zero_ends` needs,
the slope being `n/m`. -/
def norootRatOK (ln ld hn hd : Int) (cont : Int) (roots : List (Int × Int)) (Qc : List Int)
    (p : Int) (P : List Int) : Bool :=
  intervalOK ln ld hn hd && decide (cont ≠ 0) && decide (1 < p) &&
    roots.all (linOutside ln ld hn hd) &&
    decide (P = (mulRoots roots Qc).map (fun z => cont * z)) &&
    modPairsOK p Qc

/-- The same check on a certificate's main class polynomial: the drop-in alternative to
`JSP773.TriD.norootOKG`, with the four extra data arguments the fallback needs. -/
def norootRatOKG (c : Cert) (S T : SideG) (ln ld hn hd I J : Int)
    (cont : Int) (roots : List (Int × Int)) (Qc : List Int) (p : Int) : Bool :=
  norootRatOK ln ld hn hd cont roots Qc p (classPolyG c S T I J)

/-! ## Gluing lemmas for chunked kernel replays

(Cloud ruling of 2026-12-14: a chunked replay must be joined back by a lemma.) -/

/-- **Gluing lemma** for a chunked replay of the candidate-root scan. -/
theorem all_linOutside_append (ln ld hn hd : Int) (a b : List (Int × Int)) :
    (a ++ b).all (linOutside ln ld hn hd)
      = (a.all (linOutside ln ld hn hd) && b.all (linOutside ln ld hn hd)) :=
  List.all_append

/-- **Gluing lemma** for a chunked replay of the `p × p` scan along its rows. -/
theorem modRows_append (p : Int) (Q : List Int) (a b : List Nat) :
    (a ++ b).all (fun i => modRowOK p Q (i : Int))
      = ((a.all (fun i => modRowOK p Q (i : Int))) && b.all (fun i => modRowOK p Q (i : Int))) :=
  List.all_append

/-- **Gluing lemma** for a chunked replay of one row of the `p × p` scan. -/
theorem modPairs_append (p : Int) (Q : List Int) (a : Int) (u v : List Nat) :
    (u ++ v).all (fun j => modPairOK p Q a (j : Int))
      = ((u.all (fun j => modPairOK p Q a (j : Int))) && v.all (fun j => modPairOK p Q a (j : Int))) :=
  List.all_append

end JSP773.TriF
