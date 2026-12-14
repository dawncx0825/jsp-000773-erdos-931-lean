import JSP773.TriC8Lead
import JSP773.TriC9Chk

/-!
# The endpoint tie-group path as a parameterised interface

`JSP773/TriC8Ends.lean` proves `J ≠ 0` at the two closed endpoints `ρ = 5/4` and `ρ = 4/3` of
`triple-middle` with two hand-written lemmas.  The general setting needs the same thing at **103
closed endpoints** (75 single points and 28 left-closed intervals), each with its own main class
`(I, J)` and its own list of tying classes, so this file turns that path into an interface the data
layer instantiates once per endpoint.

## The shape of the interface

Everything rests on `JSP773.TriC8.leadInf_Jval_tieG` (`JSP773/TriC8Lead.lean`), the `(I, J)`-general
form of `leadInf_Jval_tie`: at a tie slope `JSP773.TriC6.RowsOK` is **false**, so the `ends` input
cannot be packaged as a row hypothesis of `JSP773.TriC6.leadInf_Jval`; it has to enter one level
lower, inside the leading-coefficient computation, where every tying class is still carried with
its own weight `λ^{−I} μ^{−J′}`.

* `Jval_ne_zero_endsG` — the core: `J ≠ 0` from the closed-range slack `SlackOKG c I J m n`, the
  nonvanishing of the main class polynomial, and `hvan`, the **strong** `ends` input: *each*
  non-main tying class's `ph (classPoly c i j)` vanishes separately.  (The weak form "only the sum
  of the non-main tying classes vanishes" does not suffice and is not what is assumed;
  `classW_sum_nonmain` records it as a corollary.)
* `Jval_ne_zero_atPoint` — one **single closed slope** `xn/xd`: the data layer supplies
  `certWF3`, `certDescOK`, `0 < xd`, one `JSP773.TriC3.endsOK c I J xn xd others` replay, the
  `decide`able `ph (classPoly c I J) xd xn ≠ 0`, and a slack fact; this covers every configuration
  `(m, n)` with `xd·n = xn·m`.
* `Jval_ne_zero_leftClosed` — one **left-closed interval** `[ln/ld, hn/hd)`: the usual `slackOK`
  and `norootOK` replays plus one `endsOK` replay at the left end.  Inside the interval
  `JSP773.TriC3.slack_eq` discharges `hvan` vacuously; at the left end `ends_sound` does.
* `slackOKG_of_slackOK`, `slackOKG_of_pointSlackOK` — the two ways to get the slack hypothesis from
  a `Bool` check, so that nothing has to be proved by hand per endpoint.

The transport from the endpoint's own fraction `(xd, xn)` to the configuration's `(m, n)` is pure
homogeneity of the binary form (`JSP773.TriC3.ph_smul`, through `ph_eq_zero_of_ratio` and
`ph_ne_zero_of_ratio` and `tiesAt_of_slope`); no divisibility of `m` is needed, which is what made
the two hand-written lemmas of `JSP773/TriC8Ends.lean` endpoint-specific.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC9

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2 JSP773.TriC6 JSP773.TriC8

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## Small reusable facts (the corresponding ones upstream are `private`) -/

private lemma ne_zero_of_ordInf'' {h : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hh : RF.ordInf h = -(m : ℤ)) : h ≠ 0 := by
  intro h0
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  rw [h0, hz] at hh
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

private lemma zpow_ne_zero' {a : 𝕜} (ha : a ≠ 0) (e : ℤ) : a ^ e ≠ 0 := by
  rcases e with k | k
  · simpa using pow_ne_zero k ha
  · rw [zpow_negSucc]
    exact inv_ne_zero (pow_ne_zero _ ha)

/-- Every row of the certificate carries a class of `JSP773.TriC3.rowClasses`.  (The same statement
is `private` in `JSP773.TriC2` and in `JSP773.TriC6`.) -/
private lemma mem_classesGo' (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (rowI c (js.getD k ⟨0, 0, []⟩).u r.a, rowJ c (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo' c js rss (by simpa using hlen) k r hr

/-- A row's class, in `JSP773.TriC2`'s `Iv`/`Jv` spelling, lies in `rowClasses`. -/
theorem mem_rowClasses {c : Cert} (hlen : c.rows.length = c.jets.length) (k : ℕ) {r : Row}
    (hr : r ∈ c.rows.getD k []) :
    (Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a, Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b)
      ∈ rowClasses c := by
  rw [Iv_eq_rowI, Jv_eq_rowJ, rowClasses]
  exact mem_classesGo' c c.jets c.rows hlen.symm k r hr

/-! ## Homogeneity transport between the endpoint's fraction and the configuration -/

/-- **Nonvanishing transports along the slope**, the companion of
`JSP773.TriC3.ph_eq_zero_of_ratio`: the main class polynomial is checked once at the endpoint's own
fraction `(xd, xn)` and is then nonzero at every `(m, n)` of that slope. -/
theorem ph_ne_zero_of_ratio {P : List ℤ} {xn xd m n : ℤ} (hm : m ≠ 0)
    (hr : n * xd = m * xn) (h : ph P xd xn ≠ 0) : ph P m n ≠ 0 := by
  intro hc
  have h1 : ph P (xd * m) (xd * n) = xd ^ (P.length - 1) * ph P m n := ph_smul P xd m n
  have h2 : ph P (m * xd) (m * xn) = m ^ (P.length - 1) * ph P xd xn := ph_smul P m xd xn
  rw [hc, mul_zero] at h1
  rw [show xd * m = m * xd from by ring, show xd * n = m * xn from by rw [← hr]; ring, h2] at h1
  exact mul_ne_zero (pow_ne_zero _ hm) h h1

/-- **The tie condition transports along the slope.**  A class that attains the top degree at
`(m, n)` ties with `(I, J)` at the endpoint's own fraction `xn/xd`, which is the hypothesis
`JSP773.TriC3.ends_sound` asks for.  No divisibility of `m` is involved. -/
theorem tiesAt_of_slope {I J i j xn xd m n : ℤ} (hm : m ≠ 0) (hr : xd * n = xn * m)
    (heq : m * i + n * j = m * I + n * J) : xd * (i - I) + xn * (j - J) = 0 := by
  have h : m * (xd * (i - I) + xn * (j - J)) = 0 := by
    linear_combination xd * heq - (j - J) * hr
  exact (mul_eq_zero.1 h).resolve_left hm

/-! ## The class-weighted row sum collapses to the main class, `(I, J)` abstract -/

/-- **`JSP773.TriC8.classW` collapses to the main class `(I, J)`** as soon as every *other* class
carried by a row contributes nothing.  This is `JSP773/TriC8Ends.lean`'s `classW_eq_main` with the
main class abstract (plan_C §1.6, fourth bullet). -/
theorem classW_eq_mainG {c : Cert} (hwf : certWF3 c = true) (I J : ℤ) {m n : ℕ} (ψ : ℤ → ℤ → 𝕜)
    (hsupp : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = I ∧ j = J) →
      ψ i j * ((ph (classPoly c i j) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) = 0) :
    classW c (facN c.w) ψ (m : ℤ) (n : ℤ) c.jets c.rows
      = ψ I J * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  have hind : ∀ I' J' : ℤ,
      classW c (facN c.w) (ind I' J' : ℤ → ℤ → 𝕜) (m : ℤ) (n : ℤ) c.jets c.rows
        = ((ph (classPoly c I' J') (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    intro I' J'
    rw [classW_ind, ph_classPoly hwf]
    rfl
  obtain ⟨L, hLdef⟩ : ∃ L : List (ℤ × ℤ),
      L = (rowClasses c).filter (fun x => decide ¬(x.1 = I ∧ x.2 = J)) := ⟨_, rfl⟩
  have hmemL : ∀ i j : ℤ, (i, j) ∈ rowClasses c → ¬(i = I ∧ j = J) → (i, j) ∈ L := by
    intro i j hij h1
    rw [hLdef, List.mem_filter]
    exact ⟨hij, decide_eq_true h1⟩
  have hnotL : ((I : ℤ), (J : ℤ)) ∉ L := by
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
  have hzero : classW c (facN c.w) (fun i j => if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j)
      (m : ℤ) (n : ℤ) c.jets c.rows = 0 := by
    refine classW_eq_zero c (facN c.w) _ (m : ℤ) (n : ℤ) c.jets c.rows ?_
    intro i j hij
    show (if i = I ∧ j = J then (0 : 𝕜) else ψ1 i j) = 0
    by_cases h1 : i = I ∧ j = J
    · rw [if_pos h1]
    · rw [if_neg h1, hψ1]
      exact if_pos (hmemL i j hij h1)
  have hval : ψ1 I J = ψ I J := by
    rw [hψ1]
    exact if_neg hnotL
  rw [hpeel, classW_peel c (facN c.w) ψ1 (m : ℤ) (n : ℤ) I J c.jets c.rows, hzero, zero_add,
    hval, hind]

/-! ## `J ≠ 0` at a tie slope, main class `(I, J)` -/

/-- **The core of the endpoint interface.**  `J ≠ 0` at any slope of a closed range, for a
certificate whose falling-factorial check holds, whose rows satisfy the slack inequality for the
main class `(I, J)`, whose main class polynomial does not vanish at the slope (`hP`), and each of
whose *other* tying classes has vanishing class polynomial there (`hvan`).

`hvan` is the **strong** form of the `ends` input — one `ph (classPoly c i j) = 0` per class — which
is strictly stronger than "only their sum vanishes" and is exactly what
`JSP773.TriC3.ends_sound` delivers.  It is needed in this form: the leading coefficient weights each
tying class by its own `λ^{−i} μ^{−j}`, and those weights are not equal, so a vanishing sum of the
class polynomials would not make the weighted sum vanish. -/
theorem Jval_ne_zero_endsG (c : Cert) (I J : ℤ) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOKG c I J m n) (hP : ph (classPoly c I J) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    Jval c f g ≠ 0 := by
  obtain ⟨lam, hlam, hfl⟩ := exists_leadInf (ne_zero_of_ordInf'' hm hfinf)
  obtain ⟨mu, hmu, hgl⟩ := exists_leadInf (ne_zero_of_ordInf'' hn hginf)
  rw [hfinf, neg_neg] at hfl
  rw [hginf, neg_neg] at hgl
  refine (leadInf_Jval_tieG c I J hwf hdesc hm hn hlam hmu hfl hgl hslack).ne_zero ?_
  have hmainw : psiTieG I J m n lam mu I J = lam ^ (-I) * mu ^ (-J) := by
    simp [psiTieG]
  have hW : classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = lam ^ (-I) * mu ^ (-J) * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
    rw [← hmainw]
    refine classW_eq_mainG hwf I J _ ?_
    intro i j hij hne
    by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
    · rw [hvan i j hij htie hne]
      simp
    · simp only [psiTieG, if_neg htie, zero_mul]
  rw [hW]
  have h2 : ((-2 : 𝕜)) ^ c.w ≠ 0 := pow_ne_zero _ (by norm_num)
  have hPk : ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) ≠ 0 := by exact_mod_cast hP
  have hfac : (c.w.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  exact div_ne_zero
    (mul_ne_zero h2
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero' hlam (-I)) (zpow_ne_zero' hmu (-J))) hPk)) hfac

/-- **The weak form, as a corollary.**  Under the hypotheses of `Jval_ne_zero_endsG` the *sum* of
the non-main tying classes contributes nothing to the weighted leading coefficient.  It is recorded
only to make the difference explicit: the interface assumes the strong form above, and this is what
it implies, not a substitute for it. -/
theorem classW_sum_nonmain (c : Cert) (I J : ℤ) (hwf : certWF3 c = true) {m n : ℕ}
    (lam mu : 𝕜)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c →
      (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J →
      ¬(i = I ∧ j = J) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    classW c (facN c.w) (psiTieG I J m n lam mu) (m : ℤ) (n : ℤ) c.jets c.rows
      = psiTieG I J m n lam mu I J * ((ph (classPoly c I J) (m : ℤ) (n : ℤ) : ℤ) : 𝕜) := by
  refine classW_eq_mainG hwf I J _ ?_
  intro i j hij hne
  by_cases htie : (m : ℤ) * i + (n : ℤ) * j = (m : ℤ) * I + (n : ℤ) * J
  · rw [hvan i j hij htie hne]
    simp
  · simp only [psiTieG, if_neg htie, zero_mul]

/-! ## The slack hypothesis from a `Bool` check -/

/-- **`SlackOKG` from `JSP773.TriC3.slackOK`**, on the closed range: the data layer's `slackOK`
replay is all that is needed. -/
theorem slackOKG_of_slackOK {c : Cert} {ln ld hn hd I J : ℤ} (hwf : certWF3 c = true)
    (h : slackOK c ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) :
    SlackOKG c I J m n := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact slack_sound h (mem_rowClasses hlen k hr) hm0 hlo hhi

/-- **`SlackOKG` from `pointSlackOK`** (`JSP773/TriC9Chk.lean`), at a single closed slope, where
`slackOK` is unusable because `intervalOK` rejects a degenerate range. -/
theorem slackOKG_of_pointSlackOK {c : Cert} {I J xn xd : ℤ} (hwf : certWF3 c = true)
    (h : pointSlackOK c I J xn xd = true) {m n : ℕ} (hm : 1 ≤ m)
    (hr : xd * (n : ℤ) = xn * (m : ℤ)) : SlackOKG c I J m n := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec hwf
  rw [pointSlackOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hxd, hrows⟩ := h
  intro k r hr'
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hrow := hrows _ (mem_rowClasses hlen k hr')
  rw [pointSlack, decide_eq_true_eq] at hrow
  set i := Iv c (c.jets.getD k ⟨0, 0, []⟩).u r.a with hi
  set j := Jv c (c.jets.getD k ⟨0, 0, []⟩).v r.b with hj
  have key : xd * ((m : ℤ) * (i - I) + (n : ℤ) * (j - J))
      = (m : ℤ) * (xd * (i - I) + xn * (j - J)) := by
    linear_combination (j - J) * hr
  have h0 : 0 ≤ xd * ((m : ℤ) * (i - I) + (n : ℤ) * (j - J)) := by
    rw [key]
    exact mul_nonneg hm0.le hrow
  have h1 : 0 ≤ (m : ℤ) * (i - I) + (n : ℤ) * (j - J) := by
    by_cases hle : 0 ≤ (m : ℤ) * (i - I) + (n : ℤ) * (j - J)
    · exact hle
    · exact absurd h0 (not_le.2 (mul_neg_of_pos_of_neg hxd (not_le.1 hle)))
  linarith

/-! ## The two endpoint shapes the data layer instantiates -/

/-- **One single closed slope `ρ = xn/xd`** (75 of the 103 closed endpoints).  Everything the data
layer has to produce is a `Bool` replay or a `decide`: `certWF3`, `certDescOK`, `0 < xd`, the
`endsOK` check listing the tying classes, and `ph (classPoly c I J) xd xn ≠ 0`.  The slack
hypothesis comes from `slackOKG_of_slackOK` (when the point sits in a nondegenerate range that was
checked anyway) or from `slackOKG_of_pointSlackOK`.

The conclusion holds for **every** configuration `(m, n)` of that slope: no divisibility of `m` is
assumed, only `xd·n = xn·m`. -/
theorem Jval_ne_zero_atPoint (c : Cert) (I J xn xd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true) (hxd : 0 < xd)
    (hends : endsOK c I J xn xd others = true) (hmain : ph (classPoly c I J) xd xn ≠ 0)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : xd * (n : ℤ) = xn * (m : ℤ))
    (hslack : SlackOKG c I J m n) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr' : (n : ℤ) * xd = (m : ℤ) * xn := by linear_combination hr
  refine Jval_ne_zero_endsG c I J hwf hdesc f g m n hm hn hfinf hginf hslack
    (ph_ne_zero_of_ratio hm0.ne' hr' hmain) ?_
  intro i j hij htie hne
  exact ph_eq_zero_of_ratio hxd.ne' hr'
    (ends_sound hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)

/-- **One left-closed interval `ρ ∈ [ln/ld, hn/hd)`** (28 of the 103 closed endpoints), with the
main class's nonvanishing supplied **pointwise**.  The general data proves
`ph (classPoly c I J) m n ≠ 0` at the slope in hand (a direct evaluation at the closed end, a sign
check in the interior); `JSP773.TriC3.norootOK` — a Bernstein sign check over the whole closed range
— is stronger than that, so it is not required here but offered by the corollary below.

At an interior slope `JSP773.TriC3.slack_eq` shows no class other than `(I, J)` attains the top
degree, so the `ends` input is vacuous there; at the left end it is `ends_sound`. -/
theorem Jval_ne_zero_leftClosedP (c : Cert) (I J ln ld hnum hd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    (hslk : slackOK c ln ld hnum hd I J = true)
    (hends : endsOK c I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    (hP : ph (classPoly c I J) (m : ℤ) (n : ℤ) ≠ 0)
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hint : intervalOK ln ld hnum hd = true := by
    rw [slackOK, Bool.and_eq_true] at hslk
    exact hslk.1
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  refine Jval_ne_zero_endsG c I J hwf hdesc f g m n hm hn hfinf hginf
    (slackOKG_of_slackOK hwf hslk hm hlo hhi.le) hP ?_
  intro i j hij htie hne
  rcases eq_or_lt_of_le hlo with heq | hlt
  · -- the left endpoint itself
    have hr : ld * (n : ℤ) = ln * (m : ℤ) := heq.symm
    have hr' : (n : ℤ) * ld = (m : ℤ) * ln := by linear_combination hr
    exact ph_eq_zero_of_ratio hld.ne' hr'
      (ends_sound hends hij (tiesAt_of_slope hm0.ne' hr htie) hne)
  · -- strictly inside: no non-main class attains the top degree
    exact absurd (slack_eq hslk hij hm0 hlt hhi htie) hne

/-- The same with the main class's nonvanishing taken from a `JSP773.TriC3.norootOK` replay over
the closed range, which is how the three `triple-*` certificates supply it. -/
theorem Jval_ne_zero_leftClosed (c : Cert) (I J ln ld hnum hd : ℤ) (others : List (ℤ × ℤ))
    (hwf : certWF3 c = true) (hdesc : certDescOK c = true)
    (hslk : slackOK c ln ld hnum hd I J = true) (hnr : norootOK c ln ld hnum hd I J = true)
    (hends : endsOK c I J ln ld others = true)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) < hnum * (m : ℤ))
    {f g : RatFunc 𝕜} (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval c f g ≠ 0 := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact Jval_ne_zero_leftClosedP c I J ln ld hnum hd others hwf hdesc hslk hends hm hn hlo hhi
    (classPoly_ne_zero_of_norootOK hnr hm0 hlo hhi.le) hfinf hginf

/-! ## Degeneration: `(I, J) = (−1, 1)` -/

/-- **Degeneration.**  The statement of `JSP773.TriC8.Jval_ne_zero_ends` verbatim, proved by one
instantiation of `Jval_ne_zero_endsG`. -/
theorem Jval_ne_zero_ends_of_general (c : Cert) (hwf : certWF3 c = true)
    (hdesc : certDescOK c = true) (f g : RatFunc 𝕜) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) (hP : ph (classPoly c (-1) 1) (m : ℤ) (n : ℤ) ≠ 0)
    (hvan : ∀ i j : ℤ, (i, j) ∈ rowClasses c → (m : ℤ) * i + (n : ℤ) * j = (n : ℤ) - (m : ℤ) →
      ¬(i = -1 ∧ j = 1) → ph (classPoly c i j) (m : ℤ) (n : ℤ) = 0) :
    Jval c f g ≠ 0 := by
  refine Jval_ne_zero_endsG c (-1) 1 hwf hdesc f g m n hm hn hfinf hginf
    ((slackOKG_main c m n).mpr hslack) hP ?_
  intro i j hij htie hne
  exact hvan i j hij (by linarith) hne

#print axioms Jval_ne_zero_endsG
#print axioms Jval_ne_zero_atPoint
#print axioms Jval_ne_zero_leftClosedP
#print axioms Jval_ne_zero_leftClosed
#print axioms Jval_ne_zero_ends_of_general

end JSP773.TriC9

end
