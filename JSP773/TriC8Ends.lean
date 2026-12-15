import JSP773.TriC8Lead
import JSP773.TriC9Ends
import JSP773.TriC4Middle
import JSP773.TriC6Cert

/-!
# Appendix C (k = ℓ = 3): `J ≠ 0` at the two closed endpoints of `triple-middle`

The last gap of the Appendix C side: the slopes `ρ = 5/4` (`4n = 5m`) and `ρ = 4/3` (`3n = 4m`),
where `JSP773.TriC6.Jval_ne_zero_of_cert` does not apply because `JSP773.TriC6.RowsOK certMiddle m n`
is **false** — at `(m, n) = (4, 5)` the classes `(−21, 17)` and `(−11, 9)` of
`JSP773.TriC3.endsOK_middle_lo` satisfy `4·(−21) + 5·17 = 4·(−11) + 5·9 = 1 = n − m`, exactly the
main class's value, and at `(m, n) = (3, 4)` the same holds for `(7, −5)` and `(15, −11)` from
`endsOK_middle_hi`.  (Checked numerically against `src/data/triple-middle.txt` before formalising:
those four classes, carried by 4, 79, 52 and 12 rows, are the *only* non-main tying ones, and each
of their class polynomials vanishes at the endpoint, while the main class's does not.)

What replaces `RowsOK` is plan_C §1.6's fourth bullet: at a tie slope every tying class *other than*
`(−1, 1)` contributes `0` because its own class polynomial vanishes there — one `ph (classPoly c i j)`
per class, which is `JSP773.TriC3.ends_sound`.  The two ingredients are

* `JSP773/TriC8Lead.lean`'s `leadInf_Jval_tie`: the leading coefficient of `J` with ties allowed,
  each tying class weighted by its own `λ^{−I} μ^{−J′}`;
* `classW_eq_main` below: in that weighted sum only the main class survives, as soon as every
  non-main row class has weight-times-class-polynomial zero.

## What is proved

* `Jval_ne_zero_ends` — `J ≠ 0` for any certificate, at any slope of the closed range, from
  `SlackOK`, `noroot` (`hP`) and the `ends` input (`hvan`).  This is a drop-in alternative to
  `JSP773.TriC6.Jval_ne_zero_of_cert`: at an interior slope `hvan` is vacuous
  (`JSP773.TriC3.slack_eq`), at an endpoint it is `ends_sound`.
* `Jval_ne_zero_middle_lo`, `Jval_ne_zero_middle_hi` — the two endpoints of `triple-middle`,
  with the shape of `JSP773.TriC6.Jval_ne_zero_low` / `Jval_ne_zero_high`.
* `middle_ends_Jne` — the two together, in exactly the shape of `JSP773.TriC7.MiddleEndsJne 𝕜`
  (`JSP773/TriC7Excl.lean`), so that `JSP773.TriC7.owed_middle_ends` is
  `JSP773.TriC8.middle_ends_Jne` with no glue.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC8

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma ne_zero_of_ordInf' {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-! ## Only the main class survives -/

/-- **The class-weighted row sum collapses to the main class** as soon as every *other* class
carried by a row contributes nothing — which at a tie slope is `JSP773.TriC3.ends_sound` for the
tying classes and the vanishing of the weight `JSP773.TriC8.psiTie` for the rest.  Compare
plan_C §1.6, fourth bullet. -/
private lemma classW_eq_main {c : Cert} (hwf : certWF3 c = true) {m n : ℕ} (ψ : ℤ → ℤ → 𝕜)
    (hsupp : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = -1 ∧ j = 1) →
      ψ i j * ((ph (classPoly c i j) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) = 0) :
    classW c (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = ψ (-1) 1 * ((ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  have hind : ∀ I J : ℤ,
      classW c (facN c.w) (ind I J : ℤ → ℤ → 𝕜) (m : ℤ) (n : ℤ) c.jets c.rows
        = ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    intro I J
    rw [classW_ind, ph_classPoly hwf]
    rfl
  obtain ⟨L, hLdef⟩ : ∃ L : List (ℤ × ℤ),
      L = (rowClasses c).filter (fun x => decide ¬(x.1 = -1 ∧ x.2 = 1)) := ⟨_, rfl⟩
  have hmemL : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = -1 ∧ j = 1) → (i, j) ∈ L := by
    intro i j hij h1
    rw [hLdef, List.mem_filter]
    exact ⟨hij, decide_eq_true h1⟩
  have hnotL : ((-1 : ℤ), (1 : ℤ)) ∉ L := by
    rw [hLdef, List.mem_filter]
    rintro ⟨-, hp⟩
    exact absurd (of_decide_eq_true hp) (by simp)
  obtain ⟨ψ1, hψ1⟩ : ∃ f : ℤ → ℤ → 𝕜, f = fun i j => if (i, j) ∈ L then 0 else ψ i j := ⟨_, rfl⟩
  have hpeel : classW c (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = classW c (facN c.w) ψ1 (m : ℤ) (n : ℤ) c.jets c.rows := by
    rw [hψ1]
    refine classW_peelList c (facN c.w) (m : ℤ) (n : ℤ) c.jets c.rows L ψ ?_
    intro x hx
    rw [hLdef, List.mem_filter] at hx
    obtain ⟨hmem, hp⟩ := hx
    rw [hind]
    exact hsupp x.1 x.2 (by simpa using hmem) (of_decide_eq_true hp)
  have hzero : classW c (facN c.w) (fun i j => if i = -1 ∧ j = 1 then (0 : 𝕜) else ψ1 i j)
      (m : ℤ) (n : ℤ) c.jets c.rows = 0 := by
    refine classW_eq_zero c (facN c.w) _ (m : ℤ) (n : ℤ) c.jets c.rows ?_
    intro i j hij
    show (if i = -1 ∧ j = 1 then (0 : 𝕜) else ψ1 i j) = 0
    by_cases h1 : i = -1 ∧ j = 1
    · rw [if_pos h1]
    · rw [if_neg h1, hψ1]
      exact if_pos (hmemL i j hij h1)
  have hval : ψ1 (-1) 1 = ψ (-1) 1 := by
    rw [hψ1]
    exact if_neg hnotL
  rw [hpeel, classW_peel c (facN c.w) ψ1 (m : ℤ) (n : ℤ) (-1) 1 c.jets c.rows, hzero, zero_add,
    hval, hind]

/-! ## `J ≠ 0` with ties allowed -/

/-- **`J ≠ 0` at any slope of the closed range** (plan_C §1.6 + §1.7), for a certificate whose
falling-factorial check holds, whose rows satisfy the slack inequality, whose main class polynomial
does not vanish at the slope (`hP`, `noroot`) and each of whose *other* tying classes has vanishing
class polynomial there (`hvan`, the `ends` input `JSP773.TriC3.ends_sound`).

This is the `ends`-based alternative to `JSP773.TriC6.Jval_ne_zero_of_cert`, whose row hypothesis
`RowsOK` — one dominant class — fails at a tie slope.  At an interior slope `hvan` holds vacuously
by `JSP773.TriC3.slack_eq`, so this covers the open ranges as well. -/
theorem Jval_ne_zero_ends (c : Cert) (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) (hP : ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c → (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ) →
      ¬(i = -1 ∧ j = 1) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    Jval c f g ≠ 0 :=
  JSP773.TriC9.Jval_ne_zero_ends_of_general c hwf hdesc f g m n hm hn hfinf hginf hslack hP hvan

/-! ## The two closed endpoints of `triple-middle` -/

/-- **`triple-middle` at the closed endpoint `ρ = 5/4`** (plan_C §1.6, fourth bullet).  The tying
classes `(−21, 17)` and `(−11, 9)` are killed by `JSP773.TriC3.middle_ends_lo`. -/
theorem Jval_ne_zero_middle_lo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hend : 4 * (n : ℤ) = 5 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certMiddle f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hlo : 5 * (m : ℤ) ≤ 4 * (n : ℤ) := by omega
  have hhi : 3 * (n : ℤ) ≤ 4 * (m : ℤ) := by omega
  exact JSP773.TriC9.Jval_ne_zero_atPoint certMiddle (-1) 1 5 4 _ certWF3_middle
    certDescOK_middle (by norm_num) endsOK_middle_lo
    (middle_leading_ne_zero (by norm_num) (by norm_num) (by norm_num)) hm hn (by linarith)
    (JSP773.TriC9.slackOKG_of_slackOK certWF3_middle slackOK_middle hm hlo hhi) hfinf hginf

/-- **`triple-middle` at the closed endpoint `ρ = 4/3`** (plan_C §1.6, fourth bullet).  The tying
classes `(7, −5)` and `(15, −11)` are killed by `JSP773.TriC3.endsOK_middle_hi`; the statement is
unchanged, the proof is one instantiation of `JSP773.TriC9.Jval_ne_zero_atPoint`. -/
theorem Jval_ne_zero_middle_hi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hend : 3 * (n : ℤ) = 4 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certMiddle f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hlo : 5 * (m : ℤ) ≤ 4 * (n : ℤ) := by omega
  have hhi : 3 * (n : ℤ) ≤ 4 * (m : ℤ) := by omega
  exact JSP773.TriC9.Jval_ne_zero_atPoint certMiddle (-1) 1 4 3 _ certWF3_middle
    certDescOK_middle (by norm_num) endsOK_middle_hi
    (middle_leading_ne_zero (by norm_num) (by norm_num) (by norm_num)) hm hn (by linarith)
    (JSP773.TriC9.slackOKG_of_slackOK certWF3_middle slackOK_middle hm hlo hhi) hfinf hginf

/-- **The two closed endpoints together**, in exactly the shape of
`JSP773.TriC7.MiddleEndsJne 𝕜`: this term discharges `JSP773.TriC7.owed_middle_ends`. -/
theorem middle_ends_Jne : ∀ (f g : RatFunc 𝕜) (m n : ℕ), 1 ≤ m → 1 ≤ n →
    (4 * (n : ℤ) = 5 * (m : ℤ) ∨ 3 * (n : ℤ) = 4 * (m : ℤ)) →
    RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval certMiddle f g ≠ 0 := by
  intro f g m n hm hn hend hfinf hginf
  rcases hend with hend | hend
  · exact Jval_ne_zero_middle_lo hm hn hend hfinf hginf
  · exact Jval_ne_zero_middle_hi hm hn hend hfinf hginf

#print axioms Jval_ne_zero_ends
#print axioms Jval_ne_zero_middle_lo
#print axioms Jval_ne_zero_middle_hi
#print axioms middle_ends_Jne

end JSP773.TriC8

end
