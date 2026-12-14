import JSP773.TriD6
import JSP773.Cert.TriDI126
import JSP773.Cert.TriDI127
import JSP773.Cert.TriDI128
import JSP773.Cert.TriDI129
import JSP773.Cert.TriDI130
import JSP773.Cert.TriDI131
import JSP773.Cert.TriDI132
import JSP773.Cert.TriDI133
import JSP773.Cert.TriDI134
import JSP773.Cert.TriDI135
import JSP773.Cert.TriDI136
import JSP773.Cert.TriDI137

/-!
# The consumer faces of the `(k, ℓ) = (6, 4)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (12 of them),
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

namespace JSP773.TriG64

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 126** (`w = 6`, `ρ = 5/4`, `(I, J) = (4, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i126 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (4 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI126.sideF TriDI126.sideG' TriDI126.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI126.cert TriDI126.sideF TriDI126.sideG' 4 (-3) 5 4 TriDI126.others
    TriDI126.sideOK_F TriDI126.sideOK_G TriDI126.certWF TriDI126.desc (by decide) TriDI126.ptSlack TriDI126.ends TriDI126.main_ne hm hn hr hf hg

/-- **Identity 127** (`w = 8`, `ρ = 4/3`, `(I, J) = (27, -20)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i127 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI127.sideF TriDI127.sideG' TriDI127.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI127.cert TriDI127.sideF TriDI127.sideG' 27 (-20) 4 3 TriDI127.others
    TriDI127.sideOK_F TriDI127.sideOK_G TriDI127.certWF TriDI127.desc (by decide) TriDI127.ptSlack TriDI127.ends TriDI127.main_ne hm hn hr hf hg

/-- **Identity 128** (`w = 5`, `ρ = 19/14`, `(I, J) = (11, -8)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i128 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (14 : ℤ) * (n : ℤ) = (19 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI128.sideF TriDI128.sideG' TriDI128.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI128.cert TriDI128.sideF TriDI128.sideG' 11 (-8) 19 14 TriDI128.others
    TriDI128.sideOK_F TriDI128.sideOK_G TriDI128.certWF TriDI128.desc (by decide) TriDI128.ptSlack TriDI128.ends TriDI128.main_ne hm hn hr hf hg

/-- **Identity 129** (`w = 5`, `ρ ∈ (19/14, 11/8)`, `(I, J) = (11, -8)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i129 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (19 : ℤ) * (m : ℤ) < (14 : ℤ) * (n : ℤ))
    (hhi : (8 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI129.sideF TriDI129.sideG' TriDI129.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI129.cert TriDI129.sideF TriDI129.sideG' 11 (-8) 19 14 11 8
    TriDI129.sideOK_F TriDI129.sideOK_G TriDI129.certWF TriDI129.desc TriDI129.slack TriDI129.noroot hm hn hlo hhi hf hg

/-- **Identity 130** (`w = 5`, `ρ = 11/8`, `(I, J) = (7, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i130 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (8 : ℤ) * (n : ℤ) = (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI130.sideF TriDI130.sideG' TriDI130.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI130.cert TriDI130.sideF TriDI130.sideG' 7 (-5) 11 8 TriDI130.others
    TriDI130.sideOK_F TriDI130.sideOK_G TriDI130.certWF TriDI130.desc (by decide) TriDI130.ptSlack TriDI130.ends TriDI130.main_ne hm hn hr hf hg

/-- **Identity 131** (`w = 8`, `ρ ∈ (11/8, 3/2)`, `(I, J) = (-4, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i131 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) < (8 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI131.sideF TriDI131.sideG' TriDI131.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI131.cert TriDI131.sideF TriDI131.sideG' (-4) 3 11 8 3 2
    TriDI131.sideOK_F TriDI131.sideOK_G TriDI131.certWF TriDI131.desc TriDI131.slack TriDI131.noroot hm hn hlo hhi hf hg

/-- **Identity 132** (`w = 7`, `ρ = 3/2`, `(I, J) = (5, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i132 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI132.sideF TriDI132.sideG' TriDI132.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI132.cert TriDI132.sideF TriDI132.sideG' 5 (-3) 3 2 TriDI132.others
    TriDI132.sideOK_F TriDI132.sideOK_G TriDI132.certWF TriDI132.desc (by decide) TriDI132.ptSlack TriDI132.ends TriDI132.main_ne hm hn hr hf hg

/-- **Identity 133** (`w = 7`, `ρ ∈ (3/2, 5/3)`, `(I, J) = (5, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i133 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) < (2 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI133.sideF TriDI133.sideG' TriDI133.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI133.cert TriDI133.sideF TriDI133.sideG' 5 (-3) 3 2 5 3
    TriDI133.sideOK_F TriDI133.sideOK_G TriDI133.certWF TriDI133.desc TriDI133.slack TriDI133.noroot hm hn hlo hhi hf hg

/-- **Identity 134** (`w = 8`, `ρ = 5/3`, `(I, J) = (-13, 8)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i134 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (3 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI134.sideF TriDI134.sideG' TriDI134.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI134.cert TriDI134.sideF TriDI134.sideG' (-13) 8 5 3 TriDI134.others
    TriDI134.sideOK_F TriDI134.sideOK_G TriDI134.certWF TriDI134.desc (by decide) TriDI134.ptSlack TriDI134.ends TriDI134.main_ne hm hn hr hf hg

/-- **Identity 135** (`w = 8`, `ρ ∈ (5/3, 9/5)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i135 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) < (3 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI135.sideF TriDI135.sideG' TriDI135.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI135.cert TriDI135.sideF TriDI135.sideG' 2 (-1) 5 3 9 5
    TriDI135.sideOK_F TriDI135.sideOK_G TriDI135.certWF TriDI135.desc TriDI135.slack TriDI135.noroot hm hn hlo hhi hf hg

/-- **Identity 136** (`w = 8`, `ρ = 9/5`, `(I, J) = (11, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i136 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (5 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI136.sideF TriDI136.sideG' TriDI136.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI136.cert TriDI136.sideF TriDI136.sideG' 11 (-6) 9 5 TriDI136.others
    TriDI136.sideOK_F TriDI136.sideOK_G TriDI136.certWF TriDI136.desc (by decide) TriDI136.ptSlack TriDI136.ends TriDI136.main_ne hm hn hr hf hg

/-- **Identity 137** (`w = 5`, `ρ ∈ (9/5, 2)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i137 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) < (5 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI137.sideF TriDI137.sideG' TriDI137.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI137.cert TriDI137.sideF TriDI137.sideG' 2 (-1) 9 5 2 1
    TriDI137.sideOK_F TriDI137.sideOK_G TriDI137.certWF TriDI137.desc TriDI137.slack TriDI137.noroot hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i126
#print axioms JvalG_ne_zero_i127
#print axioms JvalG_ne_zero_i128
#print axioms JvalG_ne_zero_i129
#print axioms JvalG_ne_zero_i130
#print axioms JvalG_ne_zero_i131
#print axioms JvalG_ne_zero_i132
#print axioms JvalG_ne_zero_i133
#print axioms JvalG_ne_zero_i134
#print axioms JvalG_ne_zero_i135
#print axioms JvalG_ne_zero_i136
#print axioms JvalG_ne_zero_i137

end JSP773.TriG64

end
