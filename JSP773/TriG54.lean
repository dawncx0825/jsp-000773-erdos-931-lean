import JSP773.TriD6
import JSP773.Cert.TriDI121
import JSP773.Cert.TriDI122
import JSP773.Cert.TriDI123
import JSP773.Cert.TriDI124
import JSP773.Cert.TriDI125

/-!
# The consumer faces of the `(k, ℓ) = (5, 4)` §5 identities

One theorem per identity of `src/data/small-identities.json` with these lengths (5 of them),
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

namespace JSP773.TriG54

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD JSP773.Cert

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Identity 121** (`w = 5`, `ρ ∈ (1, 11/10)`, `(I, J) = (11, -10)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i121 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (1 : ℤ) * (m : ℤ) < (1 : ℤ) * (n : ℤ))
    (hhi : (10 : ℤ) * (n : ℤ) < (11 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI121.sideF TriDI121.sideG' TriDI121.cert f g ≠ 0 :=
  JvalG_ne_zero_interior TriDI121.cert TriDI121.sideF TriDI121.sideG' 11 (-10) 1 1 11 10
    TriDI121.sideOK_F TriDI121.sideOK_G TriDI121.certWF TriDI121.desc TriDI121.slack TriDI121.noroot hm hn hlo hhi hf hg

/-- **Identity 122** (`w = 8`, `ρ ∈ [11/10, 8/7)`, `(I, J) = (-2, 2)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i122 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (11 : ℤ) * (m : ℤ) ≤ (10 : ℤ) * (n : ℤ))
    (hhi : (7 : ℤ) * (n : ℤ) < (8 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI122.sideF TriDI122.sideG' TriDI122.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI122.cert TriDI122.sideF TriDI122.sideG' (-2) 2 11 10 8 7 TriDI122.others
    TriDI122.sideOK_F TriDI122.sideOK_G TriDI122.certWF TriDI122.desc TriDI122.slack TriDI122.noroot TriDI122.ends hm hn hlo hhi hf hg

/-- **Identity 123** (`w = 7`, `ρ ∈ [8/7, 6/5)`, `(I, J) = (6, -5)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i123 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (8 : ℤ) * (m : ℤ) ≤ (7 : ℤ) * (n : ℤ))
    (hhi : (5 : ℤ) * (n : ℤ) < (6 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI123.sideF TriDI123.sideG' TriDI123.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI123.cert TriDI123.sideF TriDI123.sideG' 6 (-5) 8 7 6 5 TriDI123.others
    TriDI123.sideOK_F TriDI123.sideOK_G TriDI123.certWF TriDI123.desc TriDI123.slack TriDI123.noroot TriDI123.ends hm hn hlo hhi hf hg

/-- **Identity 124** (`w = 8`, `ρ ∈ [6/5, 4/3)`, `(I, J) = (-7, 6)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i124 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (6 : ℤ) * (m : ℤ) ≤ (5 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (4 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI124.sideF TriDI124.sideG' TriDI124.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI124.cert TriDI124.sideF TriDI124.sideG' (-7) 6 6 5 4 3 TriDI124.others
    TriDI124.sideOK_F TriDI124.sideOK_G TriDI124.certWF TriDI124.desc TriDI124.slack TriDI124.noroot TriDI124.ends hm hn hlo hhi hf hg

/-- **Identity 125** (`w = 9`, `ρ ∈ [4/3, 5/3)`, `(I, J) = (-1, 1)`): the general-format
differential is nonzero at every admissible slope of the range. -/
theorem JvalG_ne_zero_i125 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (4 : ℤ) * (m : ℤ) ≤ (3 : ℤ) * (n : ℤ))
    (hhi : (3 : ℤ) * (n : ℤ) < (5 : ℤ) * (m : ℤ))
    {f g : RatFunc 𝕜} (hf : RF.ordInf f = -(m : ℤ))
    (hg : RF.ordInf g = -(n : ℤ)) :
    JvalG TriDI125.sideF TriDI125.sideG' TriDI125.cert f g ≠ 0 :=
  JvalG_ne_zero_leftClosed TriDI125.cert TriDI125.sideF TriDI125.sideG' (-1) 1 4 3 5 3 TriDI125.others
    TriDI125.sideOK_F TriDI125.sideOK_G TriDI125.certWF TriDI125.desc TriDI125.slack TriDI125.noroot TriDI125.ends hm hn hlo hhi hf hg

#print axioms JvalG_ne_zero_i121
#print axioms JvalG_ne_zero_i122
#print axioms JvalG_ne_zero_i123
#print axioms JvalG_ne_zero_i124
#print axioms JvalG_ne_zero_i125

end JSP773.TriG54

end
