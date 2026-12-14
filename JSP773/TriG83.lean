import JSP773.TriD6
import JSP773.TriF2
import JSP773.Cert.TriDI043
import JSP773.Cert.TriDI044
import JSP773.Cert.TriDI045
import JSP773.Cert.TriDI046
import JSP773.Cert.TriDI047
import JSP773.Cert.TriDI048
import JSP773.Cert.TriDI049
import JSP773.Cert.TriDI050
import JSP773.Cert.TriDI051
import JSP773.Cert.TriDI052
import JSP773.Cert.TriDI053
import JSP773.Cert.TriDI054
import JSP773.Cert.TriDI055
import JSP773.Cert.TriDI056
import JSP773.Cert.TriDI057
import JSP773.Cert.TriDI058
import JSP773.Cert.TriDI059

/-!
# The consumer faces of the `(k, ℓ) = (8, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (17 of them),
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

namespace JSP773.TriG83

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.TriF JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 43** (`w = 6`, `ρ = 7/3`, `(I, J) = (5, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i043 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI043.sideF TriDI043.sideG' TriDI043.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI043.cert TriDI043.sideF TriDI043.sideG' 5 (-2) 7 3 TriDI043.others
    TriDI043.sideOK_F TriDI043.sideOK_G TriDI043.certWF TriDI043.desc (by decide) TriDI043.ptSlack TriDI043.ends TriDI043.main_ne hm hn hr hf hg

/-- **Identity 44** (`w = 6`, `ρ = 12/5`, `(I, J) = (5, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i044 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (12 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI044.sideF TriDI044.sideG' TriDI044.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI044.cert TriDI044.sideF TriDI044.sideG' 5 (-2) 12 5 TriDI044.others
    TriDI044.sideOK_F TriDI044.sideOK_G TriDI044.certWF TriDI044.desc (by decide) TriDI044.ptSlack TriDI044.ends TriDI044.main_ne hm hn hr hf hg

/-- **Identity 45** (`w = 6`, `ρ ∈ (12/5, 5/2)`, `(I, J) = (5, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i045 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (12 : ℤ) * (m : ℤ) < (5 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI045.sideF TriDI045.sideG' TriDI045.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI045.cert TriDI045.sideF TriDI045.sideG' 5 (-2) 12 5 5 2
    TriDI045.sideOK_F TriDI045.sideOK_G TriDI045.certWF TriDI045.desc TriDI045.slack TriDI045.noroot hm hn hlo hhi hf hg

/-- **Identity 46** (`w = 7`, `ρ = 5/2`, `(I, J) = (23, -9)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i046 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI046.sideF TriDI046.sideG' TriDI046.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI046.cert TriDI046.sideF TriDI046.sideG' 23 (-9) 5 2 TriDI046.others
    TriDI046.sideOK_F TriDI046.sideOK_G TriDI046.certWF TriDI046.desc (by decide) TriDI046.ptSlack TriDI046.ends TriDI046.main_ne hm hn hr hf hg

/-- **Identity 47** (`w = 7`, `ρ ∈ (5/2, 13/5)`, `(I, J) = (13, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i047 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI047.sideF TriDI047.sideG' TriDI047.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI047.cert TriDI047.sideF TriDI047.sideG' 13 (-5) 5 2 13 5
    TriDI047.sideOK_F TriDI047.sideOK_G TriDI047.certWF TriDI047.desc TriDI047.slack TriDI047.noroot hm hn hlo hhi hf hg

/-- **Identity 48** (`w = 8`, `ρ = 13/5`, `(I, J) = (34, -13)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i048 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI048.sideF TriDI048.sideG' TriDI048.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI048.cert TriDI048.sideF TriDI048.sideG' 34 (-13) 13 5 TriDI048.others
    TriDI048.sideOK_F TriDI048.sideOK_G TriDI048.certWF TriDI048.desc (by decide) TriDI048.ptSlack TriDI048.ends TriDI048.main_ne hm hn hr hf hg

/-- **Identity 49** (`w = 7`, `ρ ∈ (13/5, 8/3)`, `(I, J) = (8, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i049 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (13 : ℤ) * (m : ℤ) < (5 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI049.sideF TriDI049.sideG' TriDI049.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI049.cert TriDI049.sideF TriDI049.sideG' 8 (-3) 13 5 8 3
    TriDI049.sideOK_F TriDI049.sideOK_G TriDI049.certWF TriDI049.desc TriDI049.slack TriDI049.noroot hm hn hlo hhi hf hg

/-- **Identity 50** (`w = 7`, `ρ = 8/3`, `(I, J) = (11, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i050 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI050.sideF TriDI050.sideG' TriDI050.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI050.cert TriDI050.sideF TriDI050.sideG' 11 (-4) 8 3 TriDI050.others
    TriDI050.sideOK_F TriDI050.sideOK_G TriDI050.certWF TriDI050.desc (by decide) TriDI050.ptSlack TriDI050.ends TriDI050.main_ne hm hn hr hf hg

/-- **Identity 51** (`w = 8`, `ρ ∈ (8/3, 11/4)`, `(I, J) = (11, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i051 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (8 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (4 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI051.sideF TriDI051.sideG' TriDI051.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI051.cert TriDI051.sideF TriDI051.sideG' 11 (-4) 8 3 11 4
    TriDI051.sideOK_F TriDI051.sideOK_G TriDI051.certWF TriDI051.desc TriDI051.slack TriDI051.noroot hm hn hlo hhi hf hg

/-- **Identity 52** (`w = 9`, `ρ = 11/4`, `(I, J) = (25, -9)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i052 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI052.sideF TriDI052.sideG' TriDI052.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI052.cert TriDI052.sideF TriDI052.sideG' 25 (-9) 11 4 TriDI052.others
    TriDI052.sideOK_F TriDI052.sideOK_G TriDI052.certWF TriDI052.desc (by decide) TriDI052.ptSlack TriDI052.ends TriDI052.main_ne hm hn hr hf hg

/-- **Identity 53** (`w = 7`, `ρ ∈ (11/4, 14/5)`, `(I, J) = (-11, 4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i053 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) < (4 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (14 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI053.sideF TriDI053.sideG' TriDI053.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI053.cert TriDI053.sideF TriDI053.sideG' (-11) 4 11 4 14 5
    TriDI053.sideOK_F TriDI053.sideOK_G TriDI053.certWF TriDI053.desc TriDI053.slack TriDI053.noroot hm hn hlo hhi hf hg

/-- **Identity 54** (`w = 7`, `ρ = 14/5`, `(I, J) = (17, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i054 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (14 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI054.sideF TriDI054.sideG' TriDI054.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI054.cert TriDI054.sideF TriDI054.sideG' 17 (-6) 14 5 TriDI054.others
    TriDI054.sideOK_F TriDI054.sideOK_G TriDI054.certWF TriDI054.desc (by decide) TriDI054.ptSlack TriDI054.ends TriDI054.main_ne hm hn hr hf hg

/-- **Identity 55** (`w = 7`, `ρ ∈ (14/5, 3)`, `(I, J) = (6, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i055 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (14 : ℤ) * (m : ℤ) < (5 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI055.sideF TriDI055.sideG' TriDI055.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI055.cert TriDI055.sideF TriDI055.sideG' 6 (-2) 14 5 3 1
    TriDI055.sideOK_F TriDI055.sideOK_G TriDI055.certWF TriDI055.desc TriDI055.slack TriDI055.noroot hm hn hlo hhi hf hg

/-- **Identity 56** (`w = 9`, `ρ = 3`, `(I, J) = (10, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i056 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI056.sideF TriDI056.sideG' TriDI056.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI056.cert TriDI056.sideF TriDI056.sideG' 10 (-3) 3 1 TriDI056.others
    TriDI056.sideOK_F TriDI056.sideOK_G TriDI056.certWF TriDI056.desc (by decide) TriDI056.ptSlack TriDI056.ends TriDI056.main_ne hm hn hr hf hg

/-- **Identity 57** (`w = 9`, `ρ ∈ (3, 11/3)`, `(I, J) = (-3, 1)`, mod-17 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i057 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI057.sideF TriDI057.sideG' TriDI057.cert f g ≠ 0 :=
  JvalG_ne_zero_interiorRat TriDI057.cert TriDI057.sideF TriDI057.sideG' (-3) 1 3 1 11 3
    TriFData.contE83 17 TriFData.rootsE83 TriFData.QE83
    TriDI057.sideOK_F TriDI057.sideOK_G TriDI057.certWF TriDI057.desc TriDI057.slack
    (norootRatOKG_of_classPolyG_eq TriDI057.classPolyG_eq TriFData.norootE83)
    hm hn hlo hhi hf hg

/-- **Identity 58** (`w = 7`, `ρ = 11/3`, `(I, J) = (15, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i058 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI058.sideF TriDI058.sideG' TriDI058.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI058.cert TriDI058.sideF TriDI058.sideG' 15 (-4) 11 3 TriDI058.others
    TriDI058.sideOK_F TriDI058.sideOK_G TriDI058.certWF TriDI058.desc (by decide) TriDI058.ptSlack TriDI058.ends TriDI058.main_ne hm hn hr hf hg

/-- **Identity 59** (`w = 5`, `ρ ∈ (11/3, 4)`, `(I, J) = (-11, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i059 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI059.sideF TriDI059.sideG' TriDI059.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI059.cert TriDI059.sideF TriDI059.sideG' (-11) 3 11 3 4 1
    TriDI059.sideOK_F TriDI059.sideOK_G TriDI059.certWF TriDI059.desc TriDI059.slack TriDI059.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i043
#print axioms JvalG_ne_zero_i044
#print axioms JvalG_ne_zero_i045
#print axioms JvalG_ne_zero_i046
#print axioms JvalG_ne_zero_i047
#print axioms JvalG_ne_zero_i048
#print axioms JvalG_ne_zero_i049
#print axioms JvalG_ne_zero_i050
#print axioms JvalG_ne_zero_i051
#print axioms JvalG_ne_zero_i052
#print axioms JvalG_ne_zero_i053
#print axioms JvalG_ne_zero_i054
#print axioms JvalG_ne_zero_i055
#print axioms JvalG_ne_zero_i056
#print axioms JvalG_ne_zero_i057
#print axioms JvalG_ne_zero_i058
#print axioms JvalG_ne_zero_i059

end JSP773.TriG83

end
