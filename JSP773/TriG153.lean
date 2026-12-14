import JSP773.TriD6
import JSP773.Cert.TriDI114
import JSP773.Cert.TriDI115
import JSP773.Cert.TriDI116

/-!
# The consumer faces of the `(k, ℓ) = (15, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (3 of them),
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

namespace JSP773.TriG153

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 114** (`w = 6`, `ρ = 5`, `(I, J) = (51, -10)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i114 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI114.sideF TriDI114.sideG' TriDI114.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI114.cert TriDI114.sideF TriDI114.sideG' 51 (-10) 5 1 TriDI114.others
    TriDI114.sideOK_F TriDI114.sideOK_G TriDI114.certWF TriDI114.desc (by decide) TriDI114.ptSlack TriDI114.ends TriDI114.main_ne hm hn hr hf hg

/-- **Identity 115** (`w = 5`, `ρ = 6`, `(I, J) = (19, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i115 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI115.sideF TriDI115.sideG' TriDI115.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI115.cert TriDI115.sideF TriDI115.sideG' 19 (-3) 6 1 TriDI115.others
    TriDI115.sideOK_F TriDI115.sideOK_G TriDI115.certWF TriDI115.desc (by decide) TriDI115.ptSlack TriDI115.ends TriDI115.main_ne hm hn hr hf hg

/-- **Identity 116** (`w = 8`, `ρ = 7`, `(I, J) = (22, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i116 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI116.sideF TriDI116.sideG' TriDI116.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI116.cert TriDI116.sideF TriDI116.sideG' 22 (-3) 7 1 TriDI116.others
    TriDI116.sideOK_F TriDI116.sideOK_G TriDI116.certWF TriDI116.desc (by decide) TriDI116.ptSlack TriDI116.ends TriDI116.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i114
#print axioms JvalG_ne_zero_i115
#print axioms JvalG_ne_zero_i116

end JSP773.TriG153

end
