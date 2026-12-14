import JSP773.TriD6
import JSP773.Cert.TriDI138
import JSP773.Cert.TriDI139
import JSP773.Cert.TriDI140
import JSP773.Cert.TriDI141

/-!
# The consumer faces of the `(k, ℓ) = (7, 4)` §5 identities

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

namespace JSP773.TriG74

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 138** (`w = 6`, `ρ = 3/2`, `(I, J) = (14, -9)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i138 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI138.sideF TriDI138.sideG' TriDI138.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI138.cert TriDI138.sideF TriDI138.sideG' 14 (-9) 3 2 TriDI138.others
    TriDI138.sideOK_F TriDI138.sideOK_G TriDI138.certWF TriDI138.desc (by decide) TriDI138.ptSlack TriDI138.ends TriDI138.main_ne hm hn hr hf hg

/-- **Identity 139** (`w = 6`, `ρ = 8/5`, `(I, J) = (10, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i139 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI139.sideF TriDI139.sideG' TriDI139.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI139.cert TriDI139.sideF TriDI139.sideG' 10 (-6) 8 5 TriDI139.others
    TriDI139.sideOK_F TriDI139.sideOK_G TriDI139.certWF TriDI139.desc (by decide) TriDI139.ptSlack TriDI139.ends TriDI139.main_ne hm hn hr hf hg

/-- **Identity 140** (`w = 8`, `ρ = 5/3`, `(I, J) = (27, -16)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i140 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI140.sideF TriDI140.sideG' TriDI140.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI140.cert TriDI140.sideF TriDI140.sideG' 27 (-16) 5 3 TriDI140.others
    TriDI140.sideOK_F TriDI140.sideOK_G TriDI140.certWF TriDI140.desc (by decide) TriDI140.ptSlack TriDI140.ends TriDI140.main_ne hm hn hr hf hg

/-- **Identity 141** (`w = 8`, `ρ = 2`, `(I, J) = (-3, 2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i141 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI141.sideF TriDI141.sideG' TriDI141.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI141.cert TriDI141.sideF TriDI141.sideG' (-3) 2 2 1 TriDI141.others
    TriDI141.sideOK_F TriDI141.sideOK_G TriDI141.certWF TriDI141.desc (by decide) TriDI141.ptSlack TriDI141.ends TriDI141.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i138
#print axioms JvalG_ne_zero_i139
#print axioms JvalG_ne_zero_i140
#print axioms JvalG_ne_zero_i141

end JSP773.TriG74

end
