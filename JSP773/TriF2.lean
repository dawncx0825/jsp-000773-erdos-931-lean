import JSP773.TriF1
import JSP773.TriD6
import JSP773.Cert.TriFSmall

/-!
# The capstones with the fallback in place of the sign test

`JSP773.TriD.JvalG_ne_zero_interior` and `JSP773.TriD.JvalG_ne_zero_leftClosed` take their
nonvanishing input as `norootOKG`, the Bernstein sign test.  Their statements are frozen, so the
fallback of `JSP773/TriF0.lean` gets its own twins here; each body is the original one with
`JSP773.TriD.classPolyG_ne_zero_of_norootOKG` replaced by
`JSP773.TriF.classPolyG_ne_zero_of_norootRatOKG` — the two have the same hypotheses and the same
conclusion, which is what "slots in beside `norootOKG`" means.  Nothing else changes: the slack
replay, the `ends` replay and the analytic layer are untouched.

Covered shapes:

* `JvalG_ne_zero_interiorRat` — a slope strictly inside `(L, H)`.  The `(7, 3)` range
  `(5/2, 8/3)` is of this kind.
* `JvalG_ne_zero_leftClosedRat` — a half-open range `[L, H)`.  The other five ranges are of this
  kind; the left end additionally needs the `endsOKG` replay, exactly as before.

A single closed slope (`JSP773.TriD.JvalG_ne_zero_atPoint`) needs no twin: it takes
`ph (classPolyG …) xd xn ≠ 0` directly, which is one `decide`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriF

open Polynomial JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **`J ≠ 0` strictly inside a range**, from `Bool` replays alone, with the rational-root/mod-`p`
fallback in place of the sign test.  Twin of `JSP773.TriD.JvalG_ne_zero_interior`. -/
theorem JvalG_ne_zero_interiorRat (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (cont p : ℤ) (roots : List (ℤ × ℤ)) (Qc : List ℤ)
    (hS : sideOK S = true) (hT : sideOK T = true) (hwf : certWFG c = true)
    (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootRatOKG c S T ln ld hnum hd I J cont roots Qc p = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) < ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact JvalG_ne_zero c S T I J hS hT hwf hdesc hm hn hfinf hginf
    (rowsOKG_of_slackOKG hwf hslk hm hlo hhi)
    (classPolyG_ne_zero_of_norootRatOKG hnr hm0 hlo.le hhi.le)

/-- **`J ≠ 0` on a half-open range `[L, H)`**, with the fallback in place of the sign test.  Twin
of `JSP773.TriD.JvalG_ne_zero_leftClosed`. -/
theorem JvalG_ne_zero_leftClosedRat (c : Cert) (S T : SideG) (I J ln ld hnum hd : ℤ)
    (cont p : ℤ) (roots : List (ℤ × ℤ)) (Qc : List ℤ) (others : List (ℤ × ℤ))
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hwf : certWFG c = true) (hdesc : certDescOK c = true)
    (hslk : slackOKG c S T ln ld hnum hd I J = true)
    (hnr : norootRatOKG c S T ln ld hnum hd I J cont roots Qc p = true)
    (hends : endsOKG c S T I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    JvalG S T c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOKG, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine JvalG_ne_zero_ends c S T I J hS hT hwf hdesc f g m n hm hn hfinf hginf
    (slackG_of_slackOKG hwf hslk hm hlo hhi.le)
    (classPolyG_ne_zero_of_norootRatOKG hnr hm0 hlo hhi.le) ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_soundG hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  · exact absurd (slack_eqG hslk hij hm0 hlt hhi htie) hne

/-! ## The acceptance test, carried to the capstone

`JSP773/TriD5.lean` runs the `(7, 3)` identity of `JSP773/Cert/TriDSmall.lean` through
`JSP773.TriD.JvalG_ne_zero_interior`; the same identity goes through the fallback twin with the
`JSP773/Cert/TriFSmall.lean` replay in place of `JSP773.Cert.TriDSmall.noroot`.  (Its class
polynomial is `cont · N · M⁴`, so both routes apply; the six ranges of
`JSP773/Cert/TriFData.lean` are the ones where only this route can.) -/

open JSP773.Cert.TriDSmall in
/-- **The general-format differential of a real §5 identity is nonzero** at the slope `ρ = 21/10`,
with the rational-root/mod-`p` fallback supplying the nonvanishing. -/
theorem JvalG_ne_zero_small73_rat {f g : RatFunc 𝕜}
    (hf : RF.ordInf f = -((10 : ℕ) : ℤ)) (hg : RF.ordInf g = -((21 : ℕ) : ℤ)) :
    JvalG sideF sideG' cert f g ≠ 0 :=
  JvalG_ne_zero_interiorRat cert sideF sideG' 17 (-8) 2 1 17 8
    JSP773.Cert.TriFSmall.cont 2 JSP773.Cert.TriFSmall.roots JSP773.Cert.TriFSmall.Qc
    sideOK_F sideOK_G certWF desc slack JSP773.Cert.TriFSmall.norootRat
    (m := 10) (n := 21) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg

#print axioms JvalG_ne_zero_interiorRat
#print axioms JvalG_ne_zero_leftClosedRat
#print axioms JvalG_ne_zero_small73_rat

end JSP773.TriF

end
