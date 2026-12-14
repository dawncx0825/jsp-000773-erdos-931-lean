import JSP773.TriD6
import JSP773.Cert.TriDI119

/-!
# The consumer faces of the `(k, ℓ) = (18, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (1 of them),
each applying the capstone its slope shape calls for — `JSP773.TriD.JvalG_ne_zero_interior`,
`_atPoint` or `_leftClosed`, or the `JSP773.TriF` twins `_interiorRat` / `_leftClosedRat` where no
sign test can reach the range — to the `decide +kernel` replays of the corresponding
`JSP773/Cert/TriDI*.lean`.  Each is stated at **every** admissible slope `ρ = n/m` of its range, not
at one sample slope: the only hypotheses are `1 ≤ m`, `1 ≤ n`, the two slope inequalities and the
pole orders of `f` and `g`.

These nonvanishing results are used by TriLink96 and TriAll96.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriG183

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 119** (`w = 7`, `ρ = 8`, `(I, J) = (25, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i119 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI119.sideF TriDI119.sideG' TriDI119.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI119.cert TriDI119.sideF TriDI119.sideG' 25 (-3) 8 1 TriDI119.others
    TriDI119.sideOK_F TriDI119.sideOK_G TriDI119.certWF TriDI119.desc (by decide) TriDI119.ptSlack TriDI119.ends TriDI119.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i119

end JSP773.TriG183

end
