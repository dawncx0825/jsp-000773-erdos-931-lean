import JSP773.TriD6
import JSP773.TriF2
import JSP773.Cert.TriDI013
import JSP773.Cert.TriDI014
import JSP773.Cert.TriDI015
import JSP773.Cert.TriDI016
import JSP773.Cert.TriDI017
import JSP773.Cert.TriDI018

/-!
# The consumer faces of the `(k, ℓ) = (5, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (6 of them),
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

namespace JSP773.TriG53

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.TriF JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 13** (`w = 7`, `ρ ∈ [4/3, 7/5)`, `(I, J) = (7, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i013 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (4 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI013.sideF TriDI013.sideG' TriDI013.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI013.cert TriDI013.sideF TriDI013.sideG' 7 (-5) 4 3 7 5 TriDI013.others
    TriDI013.sideOK_F TriDI013.sideOK_G TriDI013.certWF TriDI013.desc TriDI013.slack TriDI013.noroot TriDI013.ends hm hn hlo hhi hf hg

/-- **Identity 14** (`w = 9`, `ρ ∈ [7/5, 3/2)`, `(I, J) = (-4, 3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i014 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI014.sideF TriDI014.sideG' TriDI014.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI014.cert TriDI014.sideF TriDI014.sideG' (-4) 3 7 5 3 2 TriDI014.others
    TriDI014.sideOK_F TriDI014.sideOK_G TriDI014.certWF TriDI014.desc TriDI014.slack TriDI014.noroot TriDI014.ends hm hn hlo hhi hf hg

/-- **Identity 15** (`w = 9`, `ρ ∈ [3/2, 8/5)`, `(I, J) = (8, -5)`, mod-13 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i015 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (3 : ℤ) * (m : ℤ) ≤ (2 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI015.sideF TriDI015.sideG' TriDI015.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosedRat TriDI015.cert TriDI015.sideF TriDI015.sideG' 8 (-5) 3 2 8 5
    TriFData.contB53 13 TriFData.rootsB53 TriFData.QB53 TriDI015.others
    TriDI015.sideOK_F TriDI015.sideOK_G TriDI015.certWF TriDI015.desc TriDI015.slack
    (norootRatOKG_of_classPolyG_eq TriDI015.classPolyG_eq TriFData.norootB53)
    TriDI015.ends hm hn hlo hhi hf hg

/-- **Identity 16** (`w = 9`, `ρ ∈ [8/5, 5/3)`, `(I, J) = (5, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i016 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (8 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI016.sideF TriDI016.sideG' TriDI016.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI016.cert TriDI016.sideF TriDI016.sideG' 5 (-3) 8 5 5 3 TriDI016.others
    TriDI016.sideOK_F TriDI016.sideOK_G TriDI016.certWF TriDI016.desc TriDI016.slack TriDI016.noroot TriDI016.ends hm hn hlo hhi hf hg

/-- **Identity 17** (`w = 11`, `ρ ∈ [5/3, 2)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i017 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI017.sideF TriDI017.sideG' TriDI017.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI017.cert TriDI017.sideF TriDI017.sideG' 2 (-1) 5 3 2 1 TriDI017.others
    TriDI017.sideOK_F TriDI017.sideOK_G TriDI017.certWF TriDI017.desc TriDI017.slack TriDI017.noroot TriDI017.ends hm hn hlo hhi hf hg

/-- **Identity 18** (`w = 11`, `ρ ∈ [2, 5/2)`, `(I, J) = (5, -2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i018 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (2 : ℤ) * (m : ℤ) ≤ (1 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI018.sideF TriDI018.sideG' TriDI018.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI018.cert TriDI018.sideF TriDI018.sideG' 5 (-2) 2 1 5 2 TriDI018.others
    TriDI018.sideOK_F TriDI018.sideOK_G TriDI018.certWF TriDI018.desc TriDI018.slack TriDI018.noroot TriDI018.ends hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i013
#print axioms JvalG_ne_zero_i014
#print axioms JvalG_ne_zero_i015
#print axioms JvalG_ne_zero_i016
#print axioms JvalG_ne_zero_i017
#print axioms JvalG_ne_zero_i018

end JSP773.TriG53

end
