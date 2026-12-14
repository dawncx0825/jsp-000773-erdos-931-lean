import JSP773.TriD6
import JSP773.TriF2
import JSP773.Cert.TriDI019
import JSP773.Cert.TriDI020
import JSP773.Cert.TriDI021
import JSP773.Cert.TriDI022
import JSP773.Cert.TriDI023
import JSP773.Cert.TriDI024

/-!
# The consumer faces of the `(k, ℓ) = (6, 3)` §5 identities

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

namespace JSP773.TriG63

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.TriF JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 19** (`w = 8`, `ρ ∈ [5/3, 7/4)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i019 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (4 : ℤ) * (n : ℤ) < (7 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI019.sideF TriDI019.sideG' TriDI019.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI019.cert TriDI019.sideF TriDI019.sideG' 2 (-1) 5 3 7 4 TriDI019.others
    TriDI019.sideOK_F TriDI019.sideOK_G TriDI019.certWF TriDI019.desc TriDI019.slack TriDI019.noroot TriDI019.ends hm hn hlo hhi hf hg

/-- **Identity 20** (`w = 7`, `ρ ∈ [7/4, 9/5)`, `(I, J) = (9, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i020 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (7 : ℤ) * (m : ℤ) ≤ (4 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI020.sideF TriDI020.sideG' TriDI020.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI020.cert TriDI020.sideF TriDI020.sideG' 9 (-5) 7 4 9 5 TriDI020.others
    TriDI020.sideOK_F TriDI020.sideOK_G TriDI020.certWF TriDI020.desc TriDI020.slack TriDI020.noroot TriDI020.ends hm hn hlo hhi hf hg

/-- **Identity 21** (`w = 8`, `ρ ∈ [9/5, 2)`, `(I, J) = (2, -1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i021 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (9 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (2 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI021.sideF TriDI021.sideG' TriDI021.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI021.cert TriDI021.sideF TriDI021.sideG' 2 (-1) 9 5 2 1 TriDI021.others
    TriDI021.sideOK_F TriDI021.sideOK_G TriDI021.certWF TriDI021.desc TriDI021.slack TriDI021.noroot TriDI021.ends hm hn hlo hhi hf hg

/-- **Identity 22** (`w = 11`, `ρ ∈ [2, 11/5)`, `(I, J) = (11, -5)`, mod-11 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i022 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (2 : ℤ) * (m : ℤ) ≤ (1 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI022.sideF TriDI022.sideG' TriDI022.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosedRat TriDI022.cert TriDI022.sideF TriDI022.sideG' 11 (-5) 2 1 11 5
    TriFData.contC63a 11 TriFData.rootsC63a TriFData.QC63a TriDI022.others
    TriDI022.sideOK_F TriDI022.sideOK_G TriDI022.certWF TriDI022.desc TriDI022.slack
    (norootRatOKG_of_classPolyG_eq TriDI022.classPolyG_eq TriFData.norootC63a)
    TriDI022.ends hm hn hlo hhi hf hg

/-- **Identity 23** (`w = 10`, `ρ ∈ [11/5, 5/2)`, `(I, J) = (-2, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i023 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (2 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI023.sideF TriDI023.sideG' TriDI023.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI023.cert TriDI023.sideF TriDI023.sideG' (-2) 1 11 5 5 2 TriDI023.others
    TriDI023.sideOK_F TriDI023.sideOK_G TriDI023.certWF TriDI023.desc TriDI023.slack TriDI023.noroot TriDI023.ends hm hn hlo hhi hf hg

/-- **Identity 24** (`w = 9`, `ρ ∈ [5/2, 3)`, `(I, J) = (3, -1)`, mod-5 fallback): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i024 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) ≤ (2 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (3 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI024.sideF TriDI024.sideG' TriDI024.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosedRat TriDI024.cert TriDI024.sideF TriDI024.sideG' 3 (-1) 5 2 3 1
    TriFData.contC63b 5 TriFData.rootsC63b TriFData.QC63b TriDI024.others
    TriDI024.sideOK_F TriDI024.sideOK_G TriDI024.certWF TriDI024.desc TriDI024.slack
    (norootRatOKG_of_classPolyG_eq TriDI024.classPolyG_eq TriFData.norootC63b)
    TriDI024.ends hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i019
#print axioms JvalG_ne_zero_i020
#print axioms JvalG_ne_zero_i021
#print axioms JvalG_ne_zero_i022
#print axioms JvalG_ne_zero_i023
#print axioms JvalG_ne_zero_i024

end JSP773.TriG63

end
