import JSP773.TriD6
import JSP773.TriF2
import JSP773.Cert.TriDI025
import JSP773.Cert.TriDI026
import JSP773.Cert.TriDI027
import JSP773.Cert.TriDI028
import JSP773.Cert.TriDI029
import JSP773.Cert.TriDI030
import JSP773.Cert.TriDI031
import JSP773.Cert.TriDI032
import JSP773.Cert.TriDI033
import JSP773.Cert.TriDI034
import JSP773.Cert.TriDI035
import JSP773.Cert.TriDI036
import JSP773.Cert.TriDI037
import JSP773.Cert.TriDI038
import JSP773.Cert.TriDI039
import JSP773.Cert.TriDI040
import JSP773.Cert.TriDI041
import JSP773.Cert.TriDI042

/-!
# The consumer faces of the `(k, ℓ) = (7, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (18 of them),
each applying the capstone its slope shape calls for — `JSP773.TriD.JvalG_ne_zero_interior`,
`_atPoint` or `_leftClosed`, or the `JSP773.TriF` twins `_interiorRat` / `_leftClosedRat` where no
sign test can reach the range — to the `decide +kernel` replays of the corresponding
`JSP773/Cert/TriDI*.lean`.  Each is stated at **every** admissible slope `ρ = n/m` of its range, not
at one sample slope: the only hypotheses are `1 ≤ m`, `1 ≤ n`, the two slope inequalities and the
pole orders of `f` and `g`.

What is still owed for the pair is unchanged by this file: `hmark` (the regularity of `J` at a
common marked point, the general-format counterpart of `JSP773.TriC4.marks_*`) and the bridge from
the marks data to the general format.  These faces are the `J ≠ 0` half only.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriG73

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.TriF JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 25** (`w = 8`, `ρ = 2`, `(I, J) = (15, -7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i025 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI025.sideF TriDI025.sideG' TriDI025.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI025.cert TriDI025.sideF TriDI025.sideG' 15 (-7) 2 1 TriDI025.others
    TriDI025.sideOK_F TriDI025.sideOK_G TriDI025.certWF TriDI025.desc (by decide) TriDI025.ptSlack TriDI025.ends TriDI025.main_ne hm hn hr hf hg

/-- **Identity 26** (`w = 5`, `ρ ∈ (2, 17/8)`, `(I, J) = (17, -8)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i026 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (2 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (8 : ℤ) * (n : ℤ) < (17 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI026.sideF TriDI026.sideG' TriDI026.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI026.cert TriDI026.sideF TriDI026.sideG' 17 (-8) 2 1 17 8
    TriDI026.sideOK_F TriDI026.sideOK_G TriDI026.certWF TriDI026.desc TriDI026.slack TriDI026.noroot hm hn hlo hhi hf hg

/-- **Identity 27** (`w = 7`, `ρ = 17/8`, `(I, J) = (15, -7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i027 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (8 : ℤ) * (n : ℤ) = (17 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI027.sideF TriDI027.sideG' TriDI027.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI027.cert TriDI027.sideF TriDI027.sideG' 15 (-7) 17 8 TriDI027.others
    TriDI027.sideOK_F TriDI027.sideOK_G TriDI027.certWF TriDI027.desc (by decide) TriDI027.ptSlack TriDI027.ends TriDI027.main_ne hm hn hr hf hg

/-- **Identity 28** (`w = 7`, `ρ ∈ (17/8, 15/7)`, `(I, J) = (15, -7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i028 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (17 : ℤ) * (m : ℤ) < (8 : ℤ) * (n : ℤ))
    (hhi : (7 : ℤ) * (n : ℤ) < (15 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI028.sideF TriDI028.sideG' TriDI028.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI028.cert TriDI028.sideF TriDI028.sideG' 15 (-7) 17 8 15 7
    TriDI028.sideOK_F TriDI028.sideOK_G TriDI028.certWF TriDI028.desc TriDI028.slack TriDI028.noroot hm hn hlo hhi hf hg

/-- **Identity 29** (`w = 7`, `ρ = 15/7`, `(I, J) = (-2, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i029 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (7 : ℤ) * (n : ℤ) = (15 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI029.sideF TriDI029.sideG' TriDI029.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI029.cert TriDI029.sideF TriDI029.sideG' (-2) 1 15 7 TriDI029.others
    TriDI029.sideOK_F TriDI029.sideOK_G TriDI029.certWF TriDI029.desc (by decide) TriDI029.ptSlack TriDI029.ends TriDI029.main_ne hm hn hr hf hg

/-- **Identity 30** (`w = 7`, `ρ ∈ (15/7, 11/5)`, `(I, J) = (-2, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i030 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (15 : ℤ) * (m : ℤ) < (7 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI030.sideF TriDI030.sideG' TriDI030.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI030.cert TriDI030.sideF TriDI030.sideG' (-2) 1 15 7 11 5
    TriDI030.sideOK_F TriDI030.sideOK_G TriDI030.certWF TriDI030.desc TriDI030.slack TriDI030.noroot hm hn hlo hhi hf hg

/-- **Identity 31** (`w = 7`, `ρ = 11/5`, `(I, J) = (9, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i031 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI031.sideF TriDI031.sideG' TriDI031.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI031.cert TriDI031.sideF TriDI031.sideG' 9 (-4) 11 5 TriDI031.others
    TriDI031.sideOK_F TriDI031.sideOK_G TriDI031.certWF TriDI031.desc (by decide) TriDI031.ptSlack TriDI031.ends TriDI031.main_ne hm hn hr hf hg

/-- **Identity 32** (`w = 7`, `ρ ∈ (11/5, 9/4)`, `(I, J) = (9, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i032 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) < (5 : ℤ) * (n : ℤ))
    (hhi : (4 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI032.sideF TriDI032.sideG' TriDI032.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI032.cert TriDI032.sideF TriDI032.sideG' 9 (-4) 11 5 9 4
    TriDI032.sideOK_F TriDI032.sideOK_G TriDI032.certWF TriDI032.desc TriDI032.slack TriDI032.noroot hm hn hlo hhi hf hg

/-- **Identity 33** (`w = 8`, `ρ = 9/4`, `(I, J) = (25, -11)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i033 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI033.sideF TriDI033.sideG' TriDI033.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI033.cert TriDI033.sideF TriDI033.sideG' 25 (-11) 9 4 TriDI033.others
    TriDI033.sideOK_F TriDI033.sideOK_G TriDI033.certWF TriDI033.desc (by decide) TriDI033.ptSlack TriDI033.ends TriDI033.main_ne hm hn hr hf hg

/-- **Identity 34** (`w = 8`, `ρ ∈ (9/4, 7/3)`, `(I, J) = (7, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i034 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) < (4 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI034.sideF TriDI034.sideG' TriDI034.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI034.cert TriDI034.sideF TriDI034.sideG' 7 (-3) 9 4 7 3
    TriDI034.sideOK_F TriDI034.sideOK_G TriDI034.certWF TriDI034.desc TriDI034.slack TriDI034.noroot hm hn hlo hhi hf hg

/-- **Identity 35** (`w = 9`, `ρ = 7/3`, `(I, J) = (12, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i035 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI035.sideF TriDI035.sideG' TriDI035.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI035.cert TriDI035.sideF TriDI035.sideG' 12 (-5) 7 3 TriDI035.others
    TriDI035.sideOK_F TriDI035.sideOK_G TriDI035.certWF TriDI035.desc (by decide) TriDI035.ptSlack TriDI035.ends TriDI035.main_ne hm hn hr hf hg

/-- **Identity 36** (`w = 8`, `ρ ∈ (7/3, 5/2)`, `(I, J) = (-7, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i036 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI036.sideF TriDI036.sideG' TriDI036.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI036.cert TriDI036.sideF TriDI036.sideG' (-7) 3 7 3 5 2
    TriDI036.sideOK_F TriDI036.sideOK_G TriDI036.certWF TriDI036.desc TriDI036.slack TriDI036.noroot hm hn hlo hhi hf hg

/-- **Identity 37** (`w = 8`, `ρ = 5/2`, `(I, J) = (13, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i037 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI037.sideF TriDI037.sideG' TriDI037.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI037.cert TriDI037.sideF TriDI037.sideG' 13 (-5) 5 2 TriDI037.others
    TriDI037.sideOK_F TriDI037.sideOK_G TriDI037.certWF TriDI037.desc (by decide) TriDI037.ptSlack TriDI037.ends TriDI037.main_ne hm hn hr hf hg

/-- **Identity 38** (`w = 9`, `ρ ∈ (5/2, 8/3)`, `(I, J) = (3, -1)`, mod-13 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i038 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI038.sideF TriDI038.sideG' TriDI038.cert f g ≠ 0 :=
  JvalG_ne_zero_interiorRat TriDI038.cert TriDI038.sideF TriDI038.sideG' 3 (-1) 5 2 8 3
    TriFData.contD73 13 TriFData.rootsD73 TriFData.QD73
    TriDI038.sideOK_F TriDI038.sideOK_G TriDI038.certWF TriDI038.desc TriDI038.slack
    (norootRatOKG_of_classPolyG_eq TriDI038.classPolyG_eq TriFData.norootD73)
    hm hn hlo hhi hf hg

/-- **Identity 39** (`w = 9`, `ρ = 8/3`, `(I, J) = (-13, 5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i039 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI039.sideF TriDI039.sideG' TriDI039.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI039.cert TriDI039.sideF TriDI039.sideG' (-13) 5 8 3 TriDI039.others
    TriDI039.sideOK_F TriDI039.sideOK_G TriDI039.certWF TriDI039.desc (by decide) TriDI039.ptSlack TriDI039.ends TriDI039.main_ne hm hn hr hf hg

/-- **Identity 40** (`w = 9`, `ρ ∈ (8/3, 3)`, `(I, J) = (3, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i040 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (8 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI040.sideF TriDI040.sideG' TriDI040.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI040.cert TriDI040.sideF TriDI040.sideG' 3 (-1) 8 3 3 1
    TriDI040.sideOK_F TriDI040.sideOK_G TriDI040.certWF TriDI040.desc TriDI040.slack TriDI040.noroot hm hn hlo hhi hf hg

/-- **Identity 41** (`w = 10`, `ρ = 3`, `(I, J) = (-11, 4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i041 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI041.sideF TriDI041.sideG' TriDI041.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI041.cert TriDI041.sideF TriDI041.sideG' (-11) 4 3 1 TriDI041.others
    TriDI041.sideOK_F TriDI041.sideOK_G TriDI041.certWF TriDI041.desc (by decide) TriDI041.ptSlack TriDI041.ends TriDI041.main_ne hm hn hr hf hg

/-- **Identity 42** (`w = 8`, `ρ ∈ (3, 7/2)`, `(I, J) = (-3, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i042 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI042.sideF TriDI042.sideG' TriDI042.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI042.cert TriDI042.sideF TriDI042.sideG' (-3) 1 3 1 7 2
    TriDI042.sideOK_F TriDI042.sideOK_G TriDI042.certWF TriDI042.desc TriDI042.slack TriDI042.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i025
#print axioms JvalG_ne_zero_i026
#print axioms JvalG_ne_zero_i027
#print axioms JvalG_ne_zero_i028
#print axioms JvalG_ne_zero_i029
#print axioms JvalG_ne_zero_i030
#print axioms JvalG_ne_zero_i031
#print axioms JvalG_ne_zero_i032
#print axioms JvalG_ne_zero_i033
#print axioms JvalG_ne_zero_i034
#print axioms JvalG_ne_zero_i035
#print axioms JvalG_ne_zero_i036
#print axioms JvalG_ne_zero_i037
#print axioms JvalG_ne_zero_i038
#print axioms JvalG_ne_zero_i039
#print axioms JvalG_ne_zero_i040
#print axioms JvalG_ne_zero_i041
#print axioms JvalG_ne_zero_i042

end JSP773.TriG73

end
