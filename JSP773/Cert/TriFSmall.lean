import JSP773.TriF0
import JSP773.Cert.TriDSmall

/-!
# Acceptance test: the fallback on the one real certificate in the tree

`JSP773/Cert/TriDSmall.lean` carries the `(7, 3)` identity of `src/data/small-identities.json` with
`w = 5`, slope range `(2, 17/8)` and main class `(I, J) = (17, −8)`, and replays
`classPolyG cert sideF sideG' 17 (−8) = [0, 1560672284889207452514452926940131098624000000000, 0,
0, 0, 0]`.  That polynomial is `cont · N · M⁴`, i.e. nothing but the two `trim` factors of
`verify_931_triples.py:noroot` and a content; so it is the smallest possible test of
`JSP773.TriF.norootRatOK` — the remaining factor is the constant `1` and any modulus `> 1` does.

The point of the test is that the checker is run **on the certificate**, not on a literal: the
`classPolyG` replay is `JSP773.Cert.TriDSmall.classPolyG_eq` and the two are joined by
`JSP773.TriF.norootRatOKG_of_classPolyG_eq` in `JSP773/TriF2.lean`.
-/

set_option maxRecDepth 10000

namespace JSP773.Cert.TriFSmall

open JSP773.TriC0 JSP773.TriD JSP773.TriF

/-- The content `cont` of the class polynomial of `JSP773.Cert.TriDSmall.cert`. -/
def cont : Int := 1560672284889207452514452926940131098624000000000

/-- The divided-out rational roots: `ρ = ∞` four times (the factor `−M`, i.e. a trailing zero of
the coefficient list) and `ρ = 0` once (the factor `N`, i.e. a leading zero). -/
def roots : List (Int × Int) := [(1, 0), (1, 0), (1, 0), (1, 0), (0, 1)]

/-- The remaining factor: a constant. -/
def Qc : List Int := [1]

/-- **The fallback passes on the class polynomial of `JSP773.Cert.TriDSmall.cert`**, over the
closed range `[2, 17/8]` — a fortiori over the open range `(2, 17/8)` of the identity. -/
theorem norootRat :
    norootRatOK 2 1 17 8 cont roots Qc 2
      (classPolyG TriDSmall.cert TriDSmall.sideF TriDSmall.sideG' 17 (-8)) = true := by
  decide +kernel

#print axioms norootRat

end JSP773.Cert.TriFSmall
