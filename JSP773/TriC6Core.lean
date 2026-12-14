import JSP773.TriC3Core

/-!
# Appendix C (k = ℓ = 3): the falling-factorial checker (plan_C §1.6 bullet 2, §3.2 item 6)

plan_C §1.6 replaces the paper's `ξ = log t` coordinate change at infinity by a *finite check* on
each `B_k`: with `(x)_ν := x(x−1)⋯(x−ν+1)` the falling factorial,

  `Σ_{(c,d,z) ∈ B_k} z·(w!/∏(ν−1)!)·∏_{ν∈c}(x)_ν ∏_{ν∈d}(y)_ν`
    `= Σ_{(c,d,z) ∈ B_k} z·(w!/∏(ν−1)!)·x^{Σc} y^{Σd}`                                        (†)

as an identity in `ℤ[x, y]`.  Substituting `x = −2m`, `y = −2n` and using `Σc + Σd = w` turns the
right-hand side into `(−2)^w Σ z (w!/∏(ν−1)!) m^{Σc} n^{Σd}`, i.e. into `(−2)^w` times exactly the
sum that `JSP773.TriC3.monoSpec` / `classVal` / `classPoly` carry; the left-hand side is what the
jets `F_i ~ −λ^{−2}(−2m)_i t^{−2m−i}/(i−1)!` of `JSP773.TriC6.jet_leadInf` actually produce.  This
is the step plan_C assigns to T12 and which the paper gets from invariance (`D_h B_k = 0`); here it
is a certificate check, verified in Python first for all 388 / 238 / 203 `B_k` of
`src/data/jets-{19-5,18-4,17-4}.json` (0 failures).

This module is `Mathlib`-free (like `JSP773.TriC0` and `JSP773.TriC3Core`) so that the replays can
run with `decide +kernel` next to the generated data modules.  Soundness is in
`JSP773.TriC6Fact` (`descJet_sound`).

Representation: a univariate integer polynomial is a coefficient list indexed by the power
(`eval1` in `JSP773.TriC6Fact`); a bivariate one is a list of such lists, the outer index being the
power of `x` and the inner one the power of `y`.  `addU`/`addP` pad rather than truncate, so no
term is ever silently dropped.
-/

namespace JSP773.TriC6

open JSP773.TriC0 JSP773.TriC3

/-! ## Univariate integer polynomials -/

/-- Coefficientwise sum; the shorter list is padded, never truncated. -/
def addU : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addU p q

/-- Multiply every coefficient by `k`. -/
def scaleU (k : Int) : List Int → List Int
  | [] => []
  | a :: p => k * a :: scaleU k p

/-- Product of two univariate polynomials. -/
def mulU : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addU (scaleU a q) (0 :: mulU p q)

/-- `n` zero coefficients. -/
def zerosU : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosU n

/-- The monomial `k · x^j`. -/
def monoU (j : Nat) (k : Int) : List Int := zerosU j ++ [k]

/-- **The falling factorial** `(x)_ν = x(x−1)⋯(x−ν+1)`, as a coefficient list. -/
def dfU : Nat → List Int
  | 0 => [1]
  | n + 1 => mulU (dfU n) [-(n : Int), 1]

/-- `∏_{ν ∈ l} (x)_ν`. -/
def ffU : List Nat → List Int
  | [] => [1]
  | i :: l => mulU (dfU i) (ffU l)

/-! ## Bivariate integer polynomials -/

/-- Coefficientwise sum, padding. -/
def addP : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => addU p q :: addP P Q

/-- `a(x) · b(y)`, the outer product. -/
def outerP (a b : List Int) : List (List Int) := a.map (fun z => scaleU z b)

/-- Multiply by `x^i`. -/
def shiftP : Nat → List (List Int) → List (List Int)
  | 0, P => P
  | n + 1, P => [] :: shiftP n P

/-- The monomial `k · x^i y^j`. -/
def monoP (i j : Nat) (k : Int) : List (List Int) := shiftP i [monoU j k]

/-! ## The check -/

/-- The coefficient `z · (w!/∏(ν−1)!)` of one monomial of a `B_k`; the same quantity that
`JSP773.TriC3.monoCoef` carries (there with the extra `(−1)^{u+v}` and the row's `C`). -/
def kappa (fw : Nat) (m : Mono) : Int :=
  ((m.zp : Int) - (m.zn : Int)) * ((fw / facProd (m.c ++ m.d) : Nat) : Int)

/-- The contribution of one monomial to the difference of the two sides of `(†)`. -/
def descMono (fw : Nat) (m : Mono) : List (List Int) :=
  addP (outerP (scaleU (kappa fw m) (ffU m.c)) (ffU m.d))
    (monoP (natSum m.c) (natSum m.d) (-(kappa fw m)))

/-- The difference of the two sides of `(†)` for one `B_k`, as a bivariate coefficient table. -/
def descJet (fw : Nat) : List Mono → List (List Int)
  | [] => []
  | m :: ms => addP (descMono fw m) (descJet fw ms)

def isZeroU (p : List Int) : Bool := p.all (fun a => a == 0)

def isZeroP (P : List (List Int)) : Bool := P.all isZeroU

/-- **The falling-factorial check for one `B_k`.** -/
def descJetOK (w : Nat) (jt : Jet) : Bool := isZeroP (descJet (facN w) jt.ms)

/-- **The falling-factorial check for a list of `B_k`'s** (plan_C §3.2 item 6).  Split off from
`certDescOK` so that the kernel replay can be chunked along the `jets` blocks of a generated data
module, exactly as `JSP773.TriC3.jetsWF` is. -/
def descOK (w : Nat) (js : List Jet) : Bool := js.all (descJetOK w)

/-- **Gluing lemma** for the chunked replay (Cloud ruling of 2026-12-14: chunks must be joined back
by a lemma).  No monomial is examined by it. -/
theorem descOK_append (w : Nat) (a b : List Jet) :
    descOK w (a ++ b) = (descOK w a && descOK w b) :=
  List.all_append

/-- **The falling-factorial check for a whole certificate.** -/
def certDescOK (c : Cert) : Bool := descOK c.w c.jets

end JSP773.TriC6
