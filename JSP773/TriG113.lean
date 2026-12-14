import JSP773.TriD6
import JSP773.Cert.TriDI085
import JSP773.Cert.TriDI086
import JSP773.Cert.TriDI087
import JSP773.Cert.TriDI088
import JSP773.Cert.TriDI089
import JSP773.Cert.TriDI090
import JSP773.Cert.TriDI091
import JSP773.Cert.TriDI092
import JSP773.Cert.TriDI093
import JSP773.Cert.TriDI094
import JSP773.Cert.TriDI095
import JSP773.Cert.TriDI096
import JSP773.Cert.TriDI097
import JSP773.Cert.TriDI098

/-!
# The consumer faces of the `(k, ℓ) = (11, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (14 of them),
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

namespace JSP773.TriG113

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 85** (`w = 6`, `ρ = 7/2`, `(I, J) = (36, -10)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i085 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI085.sideF TriDI085.sideG' TriDI085.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI085.cert TriDI085.sideF TriDI085.sideG' 36 (-10) 7 2 TriDI085.others
    TriDI085.sideOK_F TriDI085.sideOK_G TriDI085.certWF TriDI085.desc (by decide) TriDI085.ptSlack TriDI085.ends TriDI085.main_ne hm hn hr hf hg

/-- **Identity 86** (`w = 6`, `ρ = 11/3`, `(I, J) = (15, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i086 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI086.sideF TriDI086.sideG' TriDI086.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI086.cert TriDI086.sideF TriDI086.sideG' 15 (-4) 11 3 TriDI086.others
    TriDI086.sideOK_F TriDI086.sideOK_G TriDI086.certWF TriDI086.desc (by decide) TriDI086.ptSlack TriDI086.ends TriDI086.main_ne hm hn hr hf hg

/-- **Identity 87** (`w = 6`, `ρ = 15/4`, `(I, J) = (38, -10)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i087 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (15 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI087.sideF TriDI087.sideG' TriDI087.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI087.cert TriDI087.sideF TriDI087.sideG' 38 (-10) 15 4 TriDI087.others
    TriDI087.sideOK_F TriDI087.sideOK_G TriDI087.certWF TriDI087.desc (by decide) TriDI087.ptSlack TriDI087.ends TriDI087.main_ne hm hn hr hf hg

/-- **Identity 88** (`w = 6`, `ρ = 19/5`, `(I, J) = (8, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i088 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (19 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI088.sideF TriDI088.sideG' TriDI088.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI088.cert TriDI088.sideF TriDI088.sideG' 8 (-2) 19 5 TriDI088.others
    TriDI088.sideOK_F TriDI088.sideOK_G TriDI088.certWF TriDI088.desc (by decide) TriDI088.ptSlack TriDI088.ends TriDI088.main_ne hm hn hr hf hg

/-- **Identity 89** (`w = 5`, `ρ = 17/4`, `(I, J) = (-4, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i089 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (17 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI089.sideF TriDI089.sideG' TriDI089.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI089.cert TriDI089.sideF TriDI089.sideG' (-4) 1 17 4 TriDI089.others
    TriDI089.sideOK_F TriDI089.sideOK_G TriDI089.certWF TriDI089.desc (by decide) TriDI089.ptSlack TriDI089.ends TriDI089.main_ne hm hn hr hf hg

/-- **Identity 90** (`w = 5`, `ρ = 13/3`, `(I, J) = (-4, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i090 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI090.sideF TriDI090.sideG' TriDI090.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI090.cert TriDI090.sideF TriDI090.sideG' (-4) 1 13 3 TriDI090.others
    TriDI090.sideOK_F TriDI090.sideOK_G TriDI090.certWF TriDI090.desc (by decide) TriDI090.ptSlack TriDI090.ends TriDI090.main_ne hm hn hr hf hg

/-- **Identity 91** (`w = 5`, `ρ = 22/5`, `(I, J) = (-13, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i091 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (22 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI091.sideF TriDI091.sideG' TriDI091.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI091.cert TriDI091.sideF TriDI091.sideG' (-13) 3 22 5 TriDI091.others
    TriDI091.sideOK_F TriDI091.sideOK_G TriDI091.certWF TriDI091.desc (by decide) TriDI091.ptSlack TriDI091.ends TriDI091.main_ne hm hn hr hf hg

/-- **Identity 92** (`w = 5`, `ρ = 31/7`, `(I, J) = (-22, 5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i092 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (7 : ℤ) * (n : ℤ) = (31 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI092.sideF TriDI092.sideG' TriDI092.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI092.cert TriDI092.sideF TriDI092.sideG' (-22) 5 31 7 TriDI092.others
    TriDI092.sideOK_F TriDI092.sideOK_G TriDI092.certWF TriDI092.desc (by decide) TriDI092.ptSlack TriDI092.ends TriDI092.main_ne hm hn hr hf hg

/-- **Identity 93** (`w = 5`, `ρ ∈ (31/7, 9/2)`, `(I, J) = (-31, 7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i093 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (31 : ℤ) * (m : ℤ) < (7 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI093.sideF TriDI093.sideG' TriDI093.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI093.cert TriDI093.sideF TriDI093.sideG' (-31) 7 31 7 9 2
    TriDI093.sideOK_F TriDI093.sideOK_G TriDI093.certWF TriDI093.desc TriDI093.slack TriDI093.noroot hm hn hlo hhi hf hg

/-- **Identity 94** (`w = 5`, `ρ = 9/2`, `(I, J) = (-4, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i094 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI094.sideF TriDI094.sideG' TriDI094.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI094.cert TriDI094.sideF TriDI094.sideG' (-4) 1 9 2 TriDI094.others
    TriDI094.sideOK_F TriDI094.sideOK_G TriDI094.certWF TriDI094.desc (by decide) TriDI094.ptSlack TriDI094.ends TriDI094.main_ne hm hn hr hf hg

/-- **Identity 95** (`w = 5`, `ρ ∈ (9/2, 5)`, `(I, J) = (5, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i095 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI095.sideF TriDI095.sideG' TriDI095.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI095.cert TriDI095.sideF TriDI095.sideG' 5 (-1) 9 2 5 1
    TriDI095.sideOK_F TriDI095.sideOK_G TriDI095.certWF TriDI095.desc TriDI095.slack TriDI095.noroot hm hn hlo hhi hf hg

/-- **Identity 96** (`w = 7`, `ρ = 5`, `(I, J) = (16, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i096 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI096.sideF TriDI096.sideG' TriDI096.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI096.cert TriDI096.sideF TriDI096.sideG' 16 (-3) 5 1 TriDI096.others
    TriDI096.sideOK_F TriDI096.sideOK_G TriDI096.certWF TriDI096.desc (by decide) TriDI096.ptSlack TriDI096.ends TriDI096.main_ne hm hn hr hf hg

/-- **Identity 97** (`w = 6`, `ρ ∈ (5, 11/2)`, `(I, J) = (-5, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i097 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI097.sideF TriDI097.sideG' TriDI097.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI097.cert TriDI097.sideF TriDI097.sideG' (-5) 1 5 1 11 2
    TriDI097.sideOK_F TriDI097.sideOK_G TriDI097.certWF TriDI097.desc TriDI097.slack TriDI097.noroot hm hn hlo hhi hf hg

/-- **Identity 98** (`w = 7`, `ρ = 4`, `(I, J) = (17, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i098 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI098.sideF TriDI098.sideG' TriDI098.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI098.cert TriDI098.sideF TriDI098.sideG' 17 (-4) 4 1 TriDI098.others
    TriDI098.sideOK_F TriDI098.sideOK_G TriDI098.certWF TriDI098.desc (by decide) TriDI098.ptSlack TriDI098.ends TriDI098.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i085
#print axioms JvalG_ne_zero_i086
#print axioms JvalG_ne_zero_i087
#print axioms JvalG_ne_zero_i088
#print axioms JvalG_ne_zero_i089
#print axioms JvalG_ne_zero_i090
#print axioms JvalG_ne_zero_i091
#print axioms JvalG_ne_zero_i092
#print axioms JvalG_ne_zero_i093
#print axioms JvalG_ne_zero_i094
#print axioms JvalG_ne_zero_i095
#print axioms JvalG_ne_zero_i096
#print axioms JvalG_ne_zero_i097
#print axioms JvalG_ne_zero_i098

end JSP773.TriG113

end
