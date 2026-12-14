import JSP773.TriD6
import JSP773.Cert.TriDI110
import JSP773.Cert.TriDI111
import JSP773.Cert.TriDI112
import JSP773.Cert.TriDI113

/-!
# The consumer faces of the `(k, ℓ) = (14, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (4 of them),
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

namespace JSP773.TriG143

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 110** (`w = 8`, `ρ = 5`, `(I, J) = (6, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i110 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI110.sideF TriDI110.sideG' TriDI110.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI110.cert TriDI110.sideF TriDI110.sideG' 6 (-1) 5 1 TriDI110.others
    TriDI110.sideOK_F TriDI110.sideOK_G TriDI110.certWF TriDI110.desc (by decide) TriDI110.ptSlack TriDI110.ends TriDI110.main_ne hm hn hr hf hg

/-- **Identity 111** (`w = 5`, `ρ = 11/2`, `(I, J) = (-16, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i111 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI111.sideF TriDI111.sideG' TriDI111.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI111.cert TriDI111.sideF TriDI111.sideG' (-16) 3 11 2 TriDI111.others
    TriDI111.sideOK_F TriDI111.sideOK_G TriDI111.certWF TriDI111.desc (by decide) TriDI111.ptSlack TriDI111.ends TriDI111.main_ne hm hn hr hf hg

/-- **Identity 112** (`w = 5`, `ρ = 23/4`, `(I, J) = (6, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i112 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (23 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI112.sideF TriDI112.sideG' TriDI112.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI112.cert TriDI112.sideF TriDI112.sideG' 6 (-1) 23 4 TriDI112.others
    TriDI112.sideOK_F TriDI112.sideOK_G TriDI112.certWF TriDI112.desc (by decide) TriDI112.ptSlack TriDI112.ends TriDI112.main_ne hm hn hr hf hg

/-- **Identity 113** (`w = 5`, `ρ = 6`, `(I, J) = (-5, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i113 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI113.sideF TriDI113.sideG' TriDI113.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI113.cert TriDI113.sideF TriDI113.sideG' (-5) 1 6 1 TriDI113.others
    TriDI113.sideOK_F TriDI113.sideOK_G TriDI113.certWF TriDI113.desc (by decide) TriDI113.ptSlack TriDI113.ends TriDI113.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i110
#print axioms JvalG_ne_zero_i111
#print axioms JvalG_ne_zero_i112
#print axioms JvalG_ne_zero_i113

end JSP773.TriG143

end
