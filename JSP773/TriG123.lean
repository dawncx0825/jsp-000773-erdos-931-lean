import JSP773.TriD6
import JSP773.Cert.TriDI099
import JSP773.Cert.TriDI100
import JSP773.Cert.TriDI101
import JSP773.Cert.TriDI102

/-!
# The consumer faces of the `(k, ℓ) = (12, 3)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (4 of them),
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

namespace JSP773.TriG123

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 99** (`w = 7`, `ρ = 4`, `(I, J) = (-3, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i099 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI099.sideF TriDI099.sideG' TriDI099.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI099.cert TriDI099.sideF TriDI099.sideG' (-3) 1 4 1 TriDI099.others
    TriDI099.sideOK_F TriDI099.sideOK_G TriDI099.certWF TriDI099.desc (by decide) TriDI099.ptSlack TriDI099.ends TriDI099.main_ne hm hn hr hf hg

/-- **Identity 100** (`w = 8`, `ρ = 9/2`, `(I, J) = (14, -3)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i100 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (2 : ℤ) * (n : ℤ) = (9 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI100.sideF TriDI100.sideG' TriDI100.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI100.cert TriDI100.sideF TriDI100.sideG' 14 (-3) 9 2 TriDI100.others
    TriDI100.sideOK_F TriDI100.sideOK_G TriDI100.certWF TriDI100.desc (by decide) TriDI100.ptSlack TriDI100.ends TriDI100.main_ne hm hn hr hf hg

/-- **Identity 101** (`w = 5`, `ρ ∈ (5, 6)`, `(I, J) = (-5, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i101 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (5 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (1 : ℤ) * (n : ℤ) < (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI101.sideF TriDI101.sideG' TriDI101.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI101.cert TriDI101.sideF TriDI101.sideG' (-5) 1 5 1 6 1
    TriDI101.sideOK_F TriDI101.sideOK_G TriDI101.certWF TriDI101.desc TriDI101.slack TriDI101.noroot hm hn hlo hhi hf hg

/-- **Identity 102** (`w = 8`, `ρ = 5`, `(I, J) = (-29, 6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i102 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : (1 : ℤ) * (n : ℤ) = (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI102.sideF TriDI102.sideG' TriDI102.cert f g ≠ 0 :=
  JvalG_ne_zero_atPoint TriDI102.cert TriDI102.sideF TriDI102.sideG' (-29) 6 5 1 TriDI102.others
    TriDI102.sideOK_F TriDI102.sideOK_G TriDI102.certWF TriDI102.desc (by decide) TriDI102.ptSlack TriDI102.ends TriDI102.main_ne hm hn hr hf hg

#print axioms JvalG_ne_zero_i099
#print axioms JvalG_ne_zero_i100
#print axioms JvalG_ne_zero_i101
#print axioms JvalG_ne_zero_i102

end JSP773.TriG123

end
