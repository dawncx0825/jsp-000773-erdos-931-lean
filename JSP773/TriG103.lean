import JSP773.TriD6
import JSP773.Cert.TriDI070
import JSP773.Cert.TriDI071
import JSP773.Cert.TriDI072
import JSP773.Cert.TriDI073
import JSP773.Cert.TriDI074
import JSP773.Cert.TriDI075
import JSP773.Cert.TriDI076
import JSP773.Cert.TriDI077
import JSP773.Cert.TriDI078
import JSP773.Cert.TriDI079
import JSP773.Cert.TriDI080
import JSP773.Cert.TriDI081
import JSP773.Cert.TriDI082
import JSP773.Cert.TriDI083
import JSP773.Cert.TriDI084

/-!
# The consumer faces of the `(k, ℓ) = (10, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (15 of them),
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

namespace JSP773.TriG103

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 70** (`w = 6`, `ρ = 3`, `(I, J) = (13, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i070 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI070.sideF TriDI070.sideG' TriDI070.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI070.cert TriDI070.sideF TriDI070.sideG' 13 (-4) 3 1 TriDI070.others
    TriDI070.sideOK_F TriDI070.sideOK_G TriDI070.certWF TriDI070.desc (by decide) TriDI070.ptSlack TriDI070.ends TriDI070.main_ne hm hn hr hf hg

/-- **Identity 71** (`w = 6`, `ρ = 13/4`, `(I, J) = (20, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i071 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI071.sideF TriDI071.sideG' TriDI071.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI071.cert TriDI071.sideF TriDI071.sideG' 20 (-6) 13 4 TriDI071.others
    TriDI071.sideOK_F TriDI071.sideOK_G TriDI071.certWF TriDI071.desc (by decide) TriDI071.ptSlack TriDI071.ends TriDI071.main_ne hm hn hr hf hg

/-- **Identity 72** (`w = 6`, `ρ = 23/7`, `(I, J) = (20, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i072 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (7 : ℤ) * (n : ℤ) = (23 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI072.sideF TriDI072.sideG' TriDI072.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI072.cert TriDI072.sideF TriDI072.sideG' 20 (-6) 23 7 TriDI072.others
    TriDI072.sideOK_F TriDI072.sideOK_G TriDI072.certWF TriDI072.desc (by decide) TriDI072.ptSlack TriDI072.ends TriDI072.main_ne hm hn hr hf hg

/-- **Identity 73** (`w = 6`, `ρ = 33/10`, `(I, J) = (20, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i073 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (10 : ℤ) * (n : ℤ) = (33 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI073.sideF TriDI073.sideG' TriDI073.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI073.cert TriDI073.sideF TriDI073.sideG' 20 (-6) 33 10 TriDI073.others
    TriDI073.sideOK_F TriDI073.sideOK_G TriDI073.certWF TriDI073.desc (by decide) TriDI073.ptSlack TriDI073.ends TriDI073.main_ne hm hn hr hf hg

/-- **Identity 74** (`w = 6`, `ρ ∈ (33/10, 10/3)`, `(I, J) = (20, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i074 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (33 : ℤ) * (m : ℤ) < (10 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (10 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI074.sideF TriDI074.sideG' TriDI074.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI074.cert TriDI074.sideF TriDI074.sideG' 20 (-6) 33 10 10 3
    TriDI074.sideOK_F TriDI074.sideOK_G TriDI074.certWF TriDI074.desc TriDI074.slack TriDI074.noroot hm hn hlo hhi hf hg

/-- **Identity 75** (`w = 7`, `ρ = 10/3`, `(I, J) = (17, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i075 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (10 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI075.sideF TriDI075.sideG' TriDI075.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI075.cert TriDI075.sideF TriDI075.sideG' 17 (-5) 10 3 TriDI075.others
    TriDI075.sideOK_F TriDI075.sideOK_G TriDI075.certWF TriDI075.desc (by decide) TriDI075.ptSlack TriDI075.ends TriDI075.main_ne hm hn hr hf hg

/-- **Identity 76** (`w = 6`, `ρ ∈ (10/3, 7/2)`, `(I, J) = (7, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i076 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (10 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI076.sideF TriDI076.sideG' TriDI076.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI076.cert TriDI076.sideF TriDI076.sideG' 7 (-2) 10 3 7 2
    TriDI076.sideOK_F TriDI076.sideOK_G TriDI076.certWF TriDI076.desc TriDI076.slack TriDI076.noroot hm hn hlo hhi hf hg

/-- **Identity 77** (`w = 7`, `ρ = 7/2`, `(I, J) = (25, -7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i077 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI077.sideF TriDI077.sideG' TriDI077.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI077.cert TriDI077.sideF TriDI077.sideG' 25 (-7) 7 2 TriDI077.others
    TriDI077.sideOK_F TriDI077.sideOK_G TriDI077.certWF TriDI077.desc (by decide) TriDI077.ptSlack TriDI077.ends TriDI077.main_ne hm hn hr hf hg

/-- **Identity 78** (`w = 7`, `ρ ∈ (7/2, 11/3)`, `(I, J) = (11, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i078 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI078.sideF TriDI078.sideG' TriDI078.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI078.cert TriDI078.sideF TriDI078.sideG' 11 (-3) 7 2 11 3
    TriDI078.sideOK_F TriDI078.sideOK_G TriDI078.certWF TriDI078.desc TriDI078.slack TriDI078.noroot hm hn hlo hhi hf hg

/-- **Identity 79** (`w = 8`, `ρ = 11/3`, `(I, J) = (15, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i079 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI079.sideF TriDI079.sideG' TriDI079.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI079.cert TriDI079.sideF TriDI079.sideG' 15 (-4) 11 3 TriDI079.others
    TriDI079.sideOK_F TriDI079.sideOK_G TriDI079.certWF TriDI079.desc (by decide) TriDI079.ptSlack TriDI079.ends TriDI079.main_ne hm hn hr hf hg

/-- **Identity 80** (`w = 7`, `ρ ∈ (11/3, 4)`, `(I, J) = (-11, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i080 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI080.sideF TriDI080.sideG' TriDI080.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI080.cert TriDI080.sideF TriDI080.sideG' (-11) 3 11 3 4 1
    TriDI080.sideOK_F TriDI080.sideOK_G TriDI080.certWF TriDI080.desc TriDI080.slack TriDI080.noroot hm hn hlo hhi hf hg

/-- **Identity 81** (`w = 7`, `ρ = 4`, `(I, J) = (17, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i081 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI081.sideF TriDI081.sideG' TriDI081.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI081.cert TriDI081.sideF TriDI081.sideG' 17 (-4) 4 1 TriDI081.others
    TriDI081.sideOK_F TriDI081.sideOK_G TriDI081.certWF TriDI081.desc (by decide) TriDI081.ptSlack TriDI081.ends TriDI081.main_ne hm hn hr hf hg

/-- **Identity 82** (`w = 5`, `ρ ∈ (4, 9/2)`, `(I, J) = (-4, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i082 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (4 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI082.sideF TriDI082.sideG' TriDI082.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI082.cert TriDI082.sideF TriDI082.sideG' (-4) 1 4 1 9 2
    TriDI082.sideOK_F TriDI082.sideOK_G TriDI082.certWF TriDI082.desc TriDI082.slack TriDI082.noroot hm hn hlo hhi hf hg

/-- **Identity 83** (`w = 5`, `ρ = 9/2`, `(I, J) = (-13, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i083 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI083.sideF TriDI083.sideG' TriDI083.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI083.cert TriDI083.sideF TriDI083.sideG' (-13) 3 9 2 TriDI083.others
    TriDI083.sideOK_F TriDI083.sideOK_G TriDI083.certWF TriDI083.desc (by decide) TriDI083.ptSlack TriDI083.ends TriDI083.main_ne hm hn hr hf hg

/-- **Identity 84** (`w = 5`, `ρ ∈ (9/2, 5)`, `(I, J) = (5, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i084 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI084.sideF TriDI084.sideG' TriDI084.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI084.cert TriDI084.sideF TriDI084.sideG' 5 (-1) 9 2 5 1
    TriDI084.sideOK_F TriDI084.sideOK_G TriDI084.certWF TriDI084.desc TriDI084.slack TriDI084.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i070
#print axioms JvalG_ne_zero_i071
#print axioms JvalG_ne_zero_i072
#print axioms JvalG_ne_zero_i073
#print axioms JvalG_ne_zero_i074
#print axioms JvalG_ne_zero_i075
#print axioms JvalG_ne_zero_i076
#print axioms JvalG_ne_zero_i077
#print axioms JvalG_ne_zero_i078
#print axioms JvalG_ne_zero_i079
#print axioms JvalG_ne_zero_i080
#print axioms JvalG_ne_zero_i081
#print axioms JvalG_ne_zero_i082
#print axioms JvalG_ne_zero_i083
#print axioms JvalG_ne_zero_i084

end JSP773.TriG103

end
