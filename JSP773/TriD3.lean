import JSP773.TriD0
import JSP773.TriC3Sound

/-!
# Soundness of the general-format checkers of `JSP773/TriD0.lean`

Everything here mirrors `JSP773/TriC3Sound.lean`, with `JSP773.TriC3.rowI`/`rowJ` replaced by
`JSP773.TriD.sideI` of the two side specifications and `JSP773.TriC3.classPoly` by
`JSP773.TriD.classPolyG`.  The *list-level* facts of `JSP773.TriC3Sound` — `ph_addAt`,
`ph_bern_eq`, `ph_smul`, `ph_pos_of_allPos`, `ph_lt_zero_of_allNeg`, `intervalOK_iff`, `uv_nonneg`,
`uv_pos`, `eqPair_iff` — are format-independent and are reused as they stand.

* `ph_classPolyG` — the denotation: `classPolyG` evaluates homogeneously to the sum over the rows
  of the class that `verify_small.py:infinity` accumulates in `sums[i, j]`.  This is what gives
  `classPolyG` its meaning and where `Σc + Σd = w` is used.
* `slack_soundG`, `slack_eqG`, `ptSlack_soundG` — the slack inequality on a range and at a single
  slope, and its strictness in the interior.
* `ends_soundG`, `classPolyG_ne_zero_of_norootOKG` — the `ends` and `noroot` checks.
* `SlackG`, `slackG_of_slackOKG`, `slackG_of_ptSlackOKG` — the slack hypothesis as a `Prop`, the
  general-format counterpart of `JSP773.TriC8.SlackOKG`.
-/

namespace JSP773.TriD

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9

/-! ## Well-formedness -/

/-- What `certWFG` delivers.  (`JSP773.TriC3.certWF3_spec` additionally asserts `1 ≤ c.s` and
`1 ≤ c.t0`, which the general data violates for even `k`; the corresponding positivity is on the
*level exponents* and is checked by `sideOK`.) -/
theorem certWFG_spec {c : Cert} (h : certWFG c = true) :
    1 ≤ c.w ∧ 1 ≤ c.o ∧ c.rows.length = c.jets.length ∧
      ∀ jt ∈ c.jets, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true := by
  rw [certWFG] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, jetsWF, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun jt hjt m hm => h4 jt hjt m hm⟩

/-! ## Lengths -/

lemma monoAddG_length (fw : ℕ) (S T : SideG) (u v : ℕ) (C : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), (monoAddG fw S T u v C ms A).length = A.length
  | [], A => rfl
  | m :: ms, A => by
    rw [monoAddG, monoAddG_length fw S T u v C ms, addAt_length]

lemma rowsFoldG_length (S T : SideG) (fw : ℕ) (I J : ℤ) (jt : Jet) :
    ∀ (rs : List Row) (A : List ℤ),
      (rs.foldl (fun ac r =>
        if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
          monoAddG fw S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
        else ac) A).length = A.length
  | [], A => rfl
  | r :: rs, A => by
    rw [List.foldl_cons, rowsFoldG_length S T fw I J jt rs]
    split
    · exact monoAddG_length _ _ _ _ _ _ jt.ms A
    · rfl

lemma classGoG_length (S T : SideG) (fw : ℕ) (I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ),
      (classGoG S T fw I J js rss A).length = A.length
  | [], rss, A => by cases rss <;> rfl
  | jt :: js, [], A => rfl
  | jt :: js, rs :: rss, A => by
    rw [classGoG, classGoG_length S T fw I J js rss, rowsFoldG_length]

theorem classPolyG_length (c : Cert) (S T : SideG) (I J : ℤ) :
    (classPolyG c S T I J).length = c.w + 1 := by
  rw [classPolyG, classGoG_length, zeros_length]

/-! ## The denotation of `classPolyG` -/

lemma ph_monoAddG (w o u v : ℕ) (S T : SideG) (C M N : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), A.length = w + 1 →
      (∀ m ∈ ms, monoWF w o u v (facN w) m = true) →
      ph (monoAddG (facN w) S T u v C ms A) M N
        = ph A M N + monoSpecG (facN w) S T u v C M N ms := by
  intro ms
  induction ms with
  | nil => intro A _ _; simp [monoAddG, monoSpecG]
  | cons m ms ih =>
    intro A hA hwf
    obtain ⟨-, -, hwt, -⟩ := monoWF_spec (hwf m (by simp))
    have hlt : natSum m.d < A.length := by omega
    have hex : A.length - 1 - natSum m.d = natSum m.c := by omega
    rw [monoAddG, ih _ (by rw [addAt_length]; exact hA) (fun x hx => hwf x (by simp [hx])),
      ph_addAt _ _ _ _ _ hlt, hex, monoSpecG]
    ring

lemma ph_rowsFoldG (c : Cert) (S T : SideG) (I J M N : ℤ) (jt : Jet)
    (hwf : ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) :
    ∀ (rs : List Row) (A : List ℤ), A.length = c.w + 1 →
      ph (rs.foldl (fun ac r =>
          if sideI S jt.u r.a == I && sideI T jt.v r.b == J then
            monoAddG (facN c.w) S T jt.u jt.v ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
          else ac) A) M N
        = ph A M N + rowsSpecG S T (facN c.w) I J M N jt rs := by
  intro rs
  induction rs with
  | nil => intro A _; simp [rowsSpecG]
  | cons r rs ih =>
    intro A hA
    rw [List.foldl_cons, rowsSpecG]
    by_cases hc : (sideI S jt.u r.a == I && sideI T jt.v r.b == J) = true
    · rw [if_pos hc, ih _ (by rw [monoAddG_length]; exact hA),
        ph_monoAddG c.w c.o jt.u jt.v S T _ _ _ jt.ms A hA hwf, if_pos hc]
      ring
    · rw [if_neg hc, ih _ hA, if_neg hc]
      ring

lemma ph_classGoG (c : Cert) (S T : SideG) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ), A.length = c.w + 1 →
      (∀ jt ∈ js, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) →
      ph (classGoG S T (facN c.w) I J js rss A) M N
        = ph A M N + classSpecG S T (facN c.w) I J M N js rss := by
  intro js
  induction js with
  | nil => intro rss A _ _; cases rss <;> simp [classGoG, classSpecG]
  | cons jt js ih =>
    intro rss A hA hwf
    cases rss with
    | nil => simp [classGoG, classSpecG]
    | cons rs rss =>
      rw [classGoG, ih _ _ (by rw [rowsFoldG_length]; exact hA)
          (fun x hx => hwf x (by simp [hx])),
        ph_rowsFoldG c S T I J M N jt (hwf jt (by simp)) rs A hA, classSpecG]
      ring

/-- **The meaning of `classPolyG`.**  Under `certWFG c` the coefficient list built by `classPolyG`
evaluates homogeneously to `verify_small.py:infinity`'s `sums[I, J]` read at the slope `N/M`. -/
theorem ph_classPolyG {c : Cert} (hwf : certWFG c = true) (S T : SideG) (I J M N : ℤ) :
    ph (classPolyG c S T I J) M N = classValG c S T I J M N := by
  obtain ⟨-, -, -, hjets⟩ := certWFG_spec hwf
  have hz : ph (zeros (c.w + 1)) M N = 0 := by
    have hall : ∀ n : ℕ, ph (zeros n) M N = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [zeros, ph_cons, ih]; ring
    exact hall _
  rw [classPolyG, classValG, ph_classGoG c S T I J M N c.jets c.rows _ (zeros_length _) hjets, hz]
  ring

/-! ## The row classes -/

private lemma mem_classesGoG (S T : SideG) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (sideI S (js.getD k ⟨0, 0, []⟩).u r.a, sideI T (js.getD k ⟨0, 0, []⟩).v r.b)
        ∈ classesGoG S T js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [classesGoG, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [classesGoG, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGoG S T js rss (by simpa using hlen) k r hr

/-- A row's class lies in `rowClassesG`. -/
theorem mem_rowClassesG {c : Cert} (S T : SideG) (hlen : c.rows.length = c.jets.length) (k : ℕ)
    {r : Row} (hr : r ∈ c.rows.getD k []) :
    (sideI S (c.jets.getD k ⟨0, 0, []⟩).u r.a, sideI T (c.jets.getD k ⟨0, 0, []⟩).v r.b)
      ∈ rowClassesG c S T := by
  rw [rowClassesG]
  exact mem_classesGoG S T c.jets c.rows hlen.symm k r hr

/-! ## The three slope checks, sound -/

/-- **The slack inequality on the closed range**, for any class carried by a row. -/
theorem slack_soundG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : slackOKG c S T ln ld hn hd I J = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    m * I + n * J ≤ m * i + n * j := by
  rw [slackOKG, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg (ln := ln) (ld := ld) (hn := hn) (hd := hd) hlo hhi
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hrhs : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) :=
    add_nonneg (mul_nonneg hU h2) (mul_nonneg hV h1)
  rw [← key] at hrhs
  nlinarith [hrhs, hΔ]

/-- **The slack inequality at a single closed slope** `xn/xd`. -/
theorem ptSlack_soundG {c : Cert} {S T : SideG} {I J xn xd : ℤ}
    (h : ptSlackOKG c S T I J xn xd = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hr : xd * n = xn * m) : m * I + n * J ≤ m * i + n * j := by
  rw [ptSlackOKG, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hxd, hrows⟩ := h
  have hrow := hrows _ hmem
  rw [pointSlack, decide_eq_true_eq] at hrow
  have key : xd * (m * (i - I) + n * (j - J)) = m * (xd * (i - I) + xn * (j - J)) := by
    linear_combination (j - J) * hr
  have h0 : 0 ≤ xd * (m * (i - I) + n * (j - J)) := by
    rw [key]; exact mul_nonneg hm.le hrow
  nlinarith [h0, hxd]

/-- **Strictness in the interior**: at a slope strictly inside the range only `(I, J)` attains the
bound, so the leading coefficient comes from the main class alone. -/
theorem slack_eqG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : slackOKG c S T ln ld hn hd I J = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    {m n : ℤ} (hm : 0 < m) (hlo : ln * m < ld * n) (hhi : hd * n < hn * m)
    (heq : m * i + n * j = m * I + n * J) : i = I ∧ j = J := by
  rw [slackOKG, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  have hU : 0 < ld * n - ln * m := by omega
  have hV : 0 < hn * m - hd * n := by omega
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hzero : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J)) = 0 := by
    have hz : m * (i - I) + n * (j - J) = 0 := by linarith
    rw [hz, mul_zero]
  rw [key] at hzero
  have hp1 : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J)) := mul_nonneg hU.le h2
  have hp2 : 0 ≤ (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := mul_nonneg hV.le h1
  have e2 : hd * (i - I) + hn * (j - J) = 0 := by
    by_contra hcon
    have : 0 < hd * (i - I) + hn * (j - J) := lt_of_le_of_ne h2 (Ne.symm hcon)
    nlinarith
  have e1 : ld * (i - I) + ln * (j - J) = 0 := by
    by_contra hcon
    have : 0 < ld * (i - I) + ln * (j - J) := lt_of_le_of_ne h1 (Ne.symm hcon)
    nlinarith
  refine ⟨?_, ?_⟩
  · have hx : (hn * ld - ln * hd) * (i - I) = 0 := by linear_combination hn * e1 - ln * e2
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith
  · have hx : (hn * ld - ln * hd) * (j - J) = 0 := by linear_combination ld * e2 - hd * e1
    rcases mul_eq_zero.mp hx with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith

/-- **`ends` soundness**: at the closed endpoint `xn/xd`, every class other than `(I, J)` that
ties for the leading degree contributes `0`. -/
theorem ends_soundG {c : Cert} {S T : SideG} {I J xn xd : ℤ} {others : List (ℤ × ℤ)}
    (h : endsOKG c S T I J xn xd others = true) {i j : ℤ} (hmem : (i, j) ∈ rowClassesG c S T)
    (htie : xd * (i - I) + xn * (j - J) = 0) (hne : ¬(i = I ∧ j = J)) :
    ph (classPolyG c S T i j) xd xn = 0 := by
  rw [endsOKG, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hcover, hvan⟩ := h
  have hc := hcover _ hmem
  rw [Bool.or_eq_true, Bool.or_eq_true] at hc
  have htie' : tiesAt xn xd I J (i, j) = true := by
    rw [tiesAt, decide_eq_true_eq]
    exact htie
  have hmain : eqPair (i, j) (I, J) ≠ true := by
    intro hx
    exact hne (by simpa [Prod.ext_iff] using eqPair_iff.mp hx)
  rcases hc with hc | hc
  · rcases hc with hc | hc
    · rw [htie'] at hc
      simp at hc
    · exact absurd hc hmain
  · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hc
    have hxx : x = (i, j) := (eqPair_iff.mp hxe).symm
    have := hvan x hx
    rw [decide_eq_true_eq, hxx] at this
    exact this

/-- **`noroot` soundness**: the main class polynomial has no zero at any slope of the closed
range. -/
theorem classPolyG_ne_zero_of_norootOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (h : norootOKG c S T ln ld hn hd I J = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPolyG c S T I J) m n ≠ 0 := by
  rw [norootOKG, Bool.and_eq_true] at h
  obtain ⟨hint, hsign⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln (classPolyG c S T I J) ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln (classPolyG c S T I J))
      (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
    rcases hsg with hsg | hsg
    · have := ph_lt_zero_of_allNeg hU hV hUV _ hne'
        (by
          intro a ha
          rw [allNeg, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
    · have := ph_pos_of_allPos hU hV hUV _ hne'
        (by
          intro a ha
          rw [allPos, List.all_eq_true] at hsg
          simpa using hsg a ha)
      omega
  rw [ph_bern_eq] at hmain
  intro hcon
  rw [hcon, mul_zero] at hmain
  exact hmain rfl

/-! ## The slack hypothesis as a `Prop` -/

/-- **The slack inequality of the general format**, over the whole certificate: the counterpart of
`JSP773.TriC8.SlackOKG`, with the row classes read off the two side specifications. -/
def SlackG (c : Cert) (S T : SideG) (I J : ℤ) (m n : ℕ) : Prop :=
  ∀ k : ℕ, ∀ r ∈ c.rows.getD k [],
    (m : ℤ) * I + (n : ℤ) * J
      ≤ (m : ℤ) * sideI S (c.jets.getD k ⟨0, 0, []⟩).u r.a
        + (n : ℤ) * sideI T (c.jets.getD k ⟨0, 0, []⟩).v r.b

/-- `SlackG` from the range check. -/
theorem slackG_of_slackOKG {c : Cert} {S T : SideG} {ln ld hn hd I J : ℤ}
    (hwf : certWFG c = true) (h : slackOKG c S T ln ld hn hd I J = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) :
    SlackG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact slack_soundG h (mem_rowClassesG S T hlen k hr) hm0 hlo hhi

/-- `SlackG` from the single-slope check. -/
theorem slackG_of_ptSlackOKG {c : Cert} {S T : SideG} {I J xn xd : ℤ}
    (hwf : certWFG c = true) (h : ptSlackOKG c S T I J xn xd = true) {m n : ℕ} (hm : 1 ≤ m)
    (hr : xd * (n : ℤ) = xn * (m : ℤ)) : SlackG c S T I J m n := by
  obtain ⟨-, -, hlen, -⟩ := certWFG_spec hwf
  intro k r hr'
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact ptSlack_soundG h (mem_rowClassesG S T hlen k hr') hm0 hr

#print axioms ph_classPolyG
#print axioms slack_soundG
#print axioms slack_eqG
#print axioms ends_soundG
#print axioms classPolyG_ne_zero_of_norootOKG
#print axioms slackG_of_slackOKG
#print axioms slackG_of_ptSlackOKG

end JSP773.TriD
