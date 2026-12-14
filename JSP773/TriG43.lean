import JSP773.TriD6
import JSP773.TriF2
import JSP773.Cert.TriDI000
import JSP773.Cert.TriDI001
import JSP773.Cert.TriDI002
import JSP773.Cert.TriDI003
import JSP773.Cert.TriDI004
import JSP773.Cert.TriDI005
import JSP773.Cert.TriDI006
import JSP773.Cert.TriDI007
import JSP773.Cert.TriDI008
import JSP773.Cert.TriDI009
import JSP773.Cert.TriDI010
import JSP773.Cert.TriDI011
import JSP773.Cert.TriDI012

/-!
# The consumer faces of the `(k, ℓ) = (4, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (13 of them),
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

namespace JSP773.TriG43

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.TriF JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 0** (`w = 10`, `ρ ∈ (1, 15/14)`, `(I, J) = (15, -14)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i000 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (1 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (14 : ℤ) * (n : ℤ) < (15 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI000.sideF TriDI000.sideG' TriDI000.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI000.cert TriDI000.sideF TriDI000.sideG' 15 (-14) 1 1 15 14
    TriDI000.sideOK_F TriDI000.sideOK_G TriDI000.certWF TriDI000.desc TriDI000.slack TriDI000.noroot hm hn hlo hhi hf hg

/-- **Identity 1** (`w = 10`, `ρ ∈ [15/14, 13/12)`, `(I, J) = (13, -12)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i001 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (15 : ℤ) * (m : ℤ) ≤ (14 : ℤ) * (n : ℤ))
    (hhi : (12 : ℤ) * (n : ℤ) < (13 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI001.sideF TriDI001.sideG' TriDI001.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI001.cert TriDI001.sideF TriDI001.sideG' 13 (-12) 15 14 13 12 TriDI001.others
    TriDI001.sideOK_F TriDI001.sideOK_G TriDI001.certWF TriDI001.desc TriDI001.slack TriDI001.noroot TriDI001.ends hm hn hlo hhi hf hg

/-- **Identity 2** (`w = 11`, `ρ ∈ [13/12, 11/10)`, `(I, J) = (11, -10)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i002 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (13 : ℤ) * (m : ℤ) ≤ (12 : ℤ) * (n : ℤ))
    (hhi : (10 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI002.sideF TriDI002.sideG' TriDI002.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI002.cert TriDI002.sideF TriDI002.sideG' 11 (-10) 13 12 11 10 TriDI002.others
    TriDI002.sideOK_F TriDI002.sideOK_G TriDI002.certWF TriDI002.desc TriDI002.slack TriDI002.noroot TriDI002.ends hm hn hlo hhi hf hg

/-- **Identity 3** (`w = 11`, `ρ ∈ [11/10, 9/8)`, `(I, J) = (9, -8)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i003 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) ≤ (10 : ℤ) * (n : ℤ))
    (hhi : (8 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI003.sideF TriDI003.sideG' TriDI003.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI003.cert TriDI003.sideF TriDI003.sideG' 9 (-8) 11 10 9 8 TriDI003.others
    TriDI003.sideOK_F TriDI003.sideOK_G TriDI003.certWF TriDI003.desc TriDI003.slack TriDI003.noroot TriDI003.ends hm hn hlo hhi hf hg

/-- **Identity 4** (`w = 12`, `ρ ∈ [9/8, 7/6)`, `(I, J) = (7, -6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i004 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) ≤ (8 : ℤ) * (n : ℤ))
    (hhi : (6 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI004.sideF TriDI004.sideG' TriDI004.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI004.cert TriDI004.sideF TriDI004.sideG' 7 (-6) 9 8 7 6 TriDI004.others
    TriDI004.sideOK_F TriDI004.sideOK_G TriDI004.certWF TriDI004.desc TriDI004.slack TriDI004.noroot TriDI004.ends hm hn hlo hhi hf hg

/-- **Identity 5** (`w = 11`, `ρ ∈ [7/6, 6/5)`, `(I, J) = (6, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i005 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) ≤ (6 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI005.sideF TriDI005.sideG' TriDI005.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI005.cert TriDI005.sideF TriDI005.sideG' 6 (-5) 7 6 6 5 TriDI005.others
    TriDI005.sideOK_F TriDI005.sideOK_G TriDI005.certWF TriDI005.desc TriDI005.slack TriDI005.noroot TriDI005.ends hm hn hlo hhi hf hg

/-- **Identity 6** (`w = 12`, `ρ ∈ [6/5, 5/4)`, `(I, J) = (5, -4)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i006 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (6 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (4 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI006.sideF TriDI006.sideG' TriDI006.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI006.cert TriDI006.sideF TriDI006.sideG' 5 (-4) 6 5 5 4 TriDI006.others
    TriDI006.sideOK_F TriDI006.sideOK_G TriDI006.certWF TriDI006.desc TriDI006.slack TriDI006.noroot TriDI006.ends hm hn hlo hhi hf hg

/-- **Identity 7** (`w = 13`, `ρ ∈ [5/4, 9/7)`, `(I, J) = (9, -7)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i007 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) ≤ (4 : ℤ) * (n : ℤ))
    (hhi : (7 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI007.sideF TriDI007.sideG' TriDI007.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI007.cert TriDI007.sideF TriDI007.sideG' 9 (-7) 5 4 9 7 TriDI007.others
    TriDI007.sideOK_F TriDI007.sideOK_G TriDI007.certWF TriDI007.desc TriDI007.slack TriDI007.noroot TriDI007.ends hm hn hlo hhi hf hg

/-- **Identity 8** (`w = 12`, `ρ ∈ [9/7, 4/3)`, `(I, J) = (4, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i008 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) ≤ (7 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI008.sideF TriDI008.sideG' TriDI008.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI008.cert TriDI008.sideF TriDI008.sideG' 4 (-3) 9 7 4 3 TriDI008.others
    TriDI008.sideOK_F TriDI008.sideOK_G TriDI008.certWF TriDI008.desc TriDI008.slack TriDI008.noroot TriDI008.ends hm hn hlo hhi hf hg

/-- **Identity 9** (`w = 13`, `ρ ∈ [4/3, 7/5)`, `(I, J) = (7, -5)`, mod-11 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i009 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (4 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI009.sideF TriDI009.sideG' TriDI009.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosedRat TriDI009.cert TriDI009.sideF TriDI009.sideG' 7 (-5) 4 3 7 5
    TriFData.contA43a 11 TriFData.rootsA43a TriFData.QA43a TriDI009.others
    TriDI009.sideOK_F TriDI009.sideOK_G TriDI009.certWF TriDI009.desc TriDI009.slack
    (norootRatOKG_of_classPolyG_eq TriDI009.classPolyG_eq TriFData.norootA43a)
    TriDI009.ends hm hn hlo hhi hf hg

/-- **Identity 10** (`w = 13`, `ρ ∈ [7/5, 3/2)`, `(I, J) = (-4, 3)`, mod-7 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i010 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI010.sideF TriDI010.sideG' TriDI010.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosedRat TriDI010.cert TriDI010.sideF TriDI010.sideG' (-4) 3 7 5 3 2
    TriFData.contA43b 7 TriFData.rootsA43b TriFData.QA43b TriDI010.others
    TriDI010.sideOK_F TriDI010.sideOK_G TriDI010.certWF TriDI010.desc TriDI010.slack
    (norootRatOKG_of_classPolyG_eq TriDI010.classPolyG_eq TriFData.norootA43b)
    TriDI010.ends hm hn hlo hhi hf hg

/-- **Identity 11** (`w = 14`, `ρ ∈ [3/2, 5/3)`, `(I, J) = (5, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i011 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) ≤ (2 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI011.sideF TriDI011.sideG' TriDI011.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI011.cert TriDI011.sideF TriDI011.sideG' 5 (-3) 3 2 5 3 TriDI011.others
    TriDI011.sideOK_F TriDI011.sideOK_G TriDI011.certWF TriDI011.desc TriDI011.slack TriDI011.noroot TriDI011.ends hm hn hlo hhi hf hg

/-- **Identity 12** (`w = 13`, `ρ ∈ [5/3, 2)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i012 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI012.sideF TriDI012.sideG' TriDI012.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI012.cert TriDI012.sideF TriDI012.sideG' 2 (-1) 5 3 2 1 TriDI012.others
    TriDI012.sideOK_F TriDI012.sideOK_G TriDI012.certWF TriDI012.desc TriDI012.slack TriDI012.noroot TriDI012.ends hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i000
#print axioms JvalG_ne_zero_i001
#print axioms JvalG_ne_zero_i002
#print axioms JvalG_ne_zero_i003
#print axioms JvalG_ne_zero_i004
#print axioms JvalG_ne_zero_i005
#print axioms JvalG_ne_zero_i006
#print axioms JvalG_ne_zero_i007
#print axioms JvalG_ne_zero_i008
#print axioms JvalG_ne_zero_i009
#print axioms JvalG_ne_zero_i010
#print axioms JvalG_ne_zero_i011
#print axioms JvalG_ne_zero_i012

end JSP773.TriG43

end
