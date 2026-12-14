import JSP773.TriD6
import JSP773.Cert.TriDI103
import JSP773.Cert.TriDI104
import JSP773.Cert.TriDI105
import JSP773.Cert.TriDI106
import JSP773.Cert.TriDI107
import JSP773.Cert.TriDI108
import JSP773.Cert.TriDI109

/-!
# The consumer faces of the `(k, ℓ) = (13, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (7 of them),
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

namespace JSP773.TriG133

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 103** (`w = 6`, `ρ = 9/2`, `(I, J) = (10, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i103 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI103.sideF TriDI103.sideG' TriDI103.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI103.cert TriDI103.sideF TriDI103.sideG' 10 (-2) 9 2 TriDI103.others
    TriDI103.sideOK_F TriDI103.sideOK_G TriDI103.certWF TriDI103.desc (by decide) TriDI103.ptSlack TriDI103.ends TriDI103.main_ne hm hn hr hf hg

/-- **Identity 104** (`w = 7`, `ρ = 5`, `(I, J) = (-29, 6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i104 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI104.sideF TriDI104.sideG' TriDI104.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI104.cert TriDI104.sideF TriDI104.sideG' (-29) 6 5 1 TriDI104.others
    TriDI104.sideOK_F TriDI104.sideOK_G TriDI104.certWF TriDI104.desc (by decide) TriDI104.ptSlack TriDI104.ends TriDI104.main_ne hm hn hr hf hg

/-- **Identity 105** (`w = 5`, `ρ = 16/3`, `(I, J) = (27, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i105 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (16 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI105.sideF TriDI105.sideG' TriDI105.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI105.cert TriDI105.sideF TriDI105.sideG' 27 (-5) 16 3 TriDI105.others
    TriDI105.sideOK_F TriDI105.sideOK_G TriDI105.certWF TriDI105.desc (by decide) TriDI105.ptSlack TriDI105.ends TriDI105.main_ne hm hn hr hf hg

/-- **Identity 106** (`w = 5`, `ρ = 43/8`, `(I, J) = (27, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i106 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (8 : ℤ) * (n : ℤ) = (43 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI106.sideF TriDI106.sideG' TriDI106.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI106.cert TriDI106.sideF TriDI106.sideG' 27 (-5) 43 8 TriDI106.others
    TriDI106.sideOK_F TriDI106.sideOK_G TriDI106.certWF TriDI106.desc (by decide) TriDI106.ptSlack TriDI106.ends TriDI106.main_ne hm hn hr hf hg

/-- **Identity 107** (`w = 5`, `ρ ∈ (43/8, 6)`, `(I, J) = (-16, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i107 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (43 : ℤ) * (m : ℤ) < (8 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI107.sideF TriDI107.sideG' TriDI107.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI107.cert TriDI107.sideF TriDI107.sideG' (-16) 3 43 8 6 1
    TriDI107.sideOK_F TriDI107.sideOK_G TriDI107.certWF TriDI107.desc TriDI107.slack TriDI107.noroot hm hn hlo hhi hf hg

/-- **Identity 108** (`w = 7`, `ρ = 6`, `(I, J) = (19, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i108 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI108.sideF TriDI108.sideG' TriDI108.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI108.cert TriDI108.sideF TriDI108.sideG' 19 (-3) 6 1 TriDI108.others
    TriDI108.sideOK_F TriDI108.sideOK_G TriDI108.certWF TriDI108.desc (by decide) TriDI108.ptSlack TriDI108.ends TriDI108.main_ne hm hn hr hf hg

/-- **Identity 109** (`w = 7`, `ρ ∈ (6, 13/2)`, `(I, J) = (-6, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i109 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (6 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI109.sideF TriDI109.sideG' TriDI109.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI109.cert TriDI109.sideF TriDI109.sideG' (-6) 1 6 1 13 2
    TriDI109.sideOK_F TriDI109.sideOK_G TriDI109.certWF TriDI109.desc TriDI109.slack TriDI109.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i103
#print axioms JvalG_ne_zero_i104
#print axioms JvalG_ne_zero_i105
#print axioms JvalG_ne_zero_i106
#print axioms JvalG_ne_zero_i107
#print axioms JvalG_ne_zero_i108
#print axioms JvalG_ne_zero_i109

end JSP773.TriG133

end
