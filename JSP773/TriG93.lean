import JSP773.TriD6
import JSP773.Cert.TriDI060
import JSP773.Cert.TriDI061
import JSP773.Cert.TriDI062
import JSP773.Cert.TriDI063
import JSP773.Cert.TriDI064
import JSP773.Cert.TriDI065
import JSP773.Cert.TriDI066
import JSP773.Cert.TriDI067
import JSP773.Cert.TriDI068
import JSP773.Cert.TriDI069

/-!
# The consumer faces of the `(k, ℓ) = (9, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (10 of them),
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

namespace JSP773.TriG93

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 60** (`w = 7`, `ρ = 3`, `(I, J) = (19, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i060 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI060.sideF TriDI060.sideG' TriDI060.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI060.cert TriDI060.sideF TriDI060.sideG' 19 (-6) 3 1 TriDI060.others
    TriDI060.sideOK_F TriDI060.sideOK_G TriDI060.certWF TriDI060.desc (by decide) TriDI060.ptSlack TriDI060.ends TriDI060.main_ne hm hn hr hf hg

/-- **Identity 61** (`w = 7`, `ρ ∈ (3, 13/4)`, `(I, J) = (13, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i061 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (4 : ℤ) * (n : ℤ) < (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI061.sideF TriDI061.sideG' TriDI061.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI061.cert TriDI061.sideF TriDI061.sideG' 13 (-4) 3 1 13 4
    TriDI061.sideOK_F TriDI061.sideOK_G TriDI061.certWF TriDI061.desc TriDI061.slack TriDI061.noroot hm hn hlo hhi hf hg

/-- **Identity 62** (`w = 8`, `ρ = 13/4`, `(I, J) = (7, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i062 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI062.sideF TriDI062.sideG' TriDI062.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI062.cert TriDI062.sideF TriDI062.sideG' 7 (-2) 13 4 TriDI062.others
    TriDI062.sideOK_F TriDI062.sideOK_G TriDI062.certWF TriDI062.desc (by decide) TriDI062.ptSlack TriDI062.ends TriDI062.main_ne hm hn hr hf hg

/-- **Identity 63** (`w = 7`, `ρ ∈ (13/4, 10/3)`, `(I, J) = (-13, 4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i063 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (13 : ℤ) * (m : ℤ) < (4 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (10 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI063.sideF TriDI063.sideG' TriDI063.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI063.cert TriDI063.sideF TriDI063.sideG' (-13) 4 13 4 10 3
    TriDI063.sideOK_F TriDI063.sideOK_G TriDI063.certWF TriDI063.desc TriDI063.slack TriDI063.noroot hm hn hlo hhi hf hg

/-- **Identity 64** (`w = 8`, `ρ = 10/3`, `(I, J) = (-13, 4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i064 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (10 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI064.sideF TriDI064.sideG' TriDI064.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI064.cert TriDI064.sideF TriDI064.sideG' (-13) 4 10 3 TriDI064.others
    TriDI064.sideOK_F TriDI064.sideOK_G TriDI064.certWF TriDI064.desc (by decide) TriDI064.ptSlack TriDI064.ends TriDI064.main_ne hm hn hr hf hg

/-- **Identity 65** (`w = 8`, `ρ ∈ (10/3, 7/2)`, `(I, J) = (7, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i065 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (10 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI065.sideF TriDI065.sideG' TriDI065.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI065.cert TriDI065.sideF TriDI065.sideG' 7 (-2) 10 3 7 2
    TriDI065.sideOK_F TriDI065.sideOK_G TriDI065.certWF TriDI065.desc TriDI065.slack TriDI065.noroot hm hn hlo hhi hf hg

/-- **Identity 66** (`w = 7`, `ρ = 7/2`, `(I, J) = (18, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i066 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI066.sideF TriDI066.sideG' TriDI066.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI066.cert TriDI066.sideF TriDI066.sideG' 18 (-5) 7 2 TriDI066.others
    TriDI066.sideOK_F TriDI066.sideOK_G TriDI066.certWF TriDI066.desc (by decide) TriDI066.ptSlack TriDI066.ends TriDI066.main_ne hm hn hr hf hg

/-- **Identity 67** (`w = 7`, `ρ ∈ (7/2, 4)`, `(I, J) = (-7, 2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i067 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI067.sideF TriDI067.sideG' TriDI067.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI067.cert TriDI067.sideF TriDI067.sideG' (-7) 2 7 2 4 1
    TriDI067.sideOK_F TriDI067.sideOK_G TriDI067.certWF TriDI067.desc TriDI067.slack TriDI067.noroot hm hn hlo hhi hf hg

/-- **Identity 68** (`w = 8`, `ρ = 4`, `(I, J) = (9, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i068 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI068.sideF TriDI068.sideG' TriDI068.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI068.cert TriDI068.sideF TriDI068.sideG' 9 (-2) 4 1 TriDI068.others
    TriDI068.sideOK_F TriDI068.sideOK_G TriDI068.certWF TriDI068.desc (by decide) TriDI068.ptSlack TriDI068.ends TriDI068.main_ne hm hn hr hf hg

/-- **Identity 69** (`w = 6`, `ρ ∈ (4, 9/2)`, `(I, J) = (-4, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i069 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (4 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI069.sideF TriDI069.sideG' TriDI069.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI069.cert TriDI069.sideF TriDI069.sideG' (-4) 1 4 1 9 2
    TriDI069.sideOK_F TriDI069.sideOK_G TriDI069.certWF TriDI069.desc TriDI069.slack TriDI069.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i060
#print axioms JvalG_ne_zero_i061
#print axioms JvalG_ne_zero_i062
#print axioms JvalG_ne_zero_i063
#print axioms JvalG_ne_zero_i064
#print axioms JvalG_ne_zero_i065
#print axioms JvalG_ne_zero_i066
#print axioms JvalG_ne_zero_i067
#print axioms JvalG_ne_zero_i068
#print axioms JvalG_ne_zero_i069

end JSP773.TriG93

end
