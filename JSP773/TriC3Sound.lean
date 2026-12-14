import Mathlib
import JSP773.TriC3Core

/-!
# Appendix C (k = ℓ = 3): soundness of the `infinity` / `ends` / `noroot` checkers (T11–T13)

The checkers are defined in `JSP773.TriC3Core`; this file turns each of them into the mathematical
statement the main Appendix C development consumes.  Everything is integer arithmetic: a slope
`ρ = n/m` of the configuration is carried as the pair `(m, n)` with `m > 0`, and the slope range
`[ln/ld, hn/hd]` as four integers, so that no division and no `ℚ` appears.

## The three results

* `slack_sound` / `slack_main` (plan_C §1.6, third bullet, task T11): for every certificate row,
  `m·I + n·J ≤ m·i + n·j` whenever `ln/ld ≤ n/m ≤ hn/hd`.  With `(I, J) = (−1, 1)` the right-hand
  side is the degree bookkeeping `m·i + n·j ≥ n − m` which bounds every term of `J` at `∞`, and
  which plan_C §1.6 (last bullet) also uses for `ord₀ ≥ (n−m) − w` at the second pole of the
  two-pole configuration.
* `slack_eq` (same task): at an *interior* slope, equality forces the class to be `(I, J)`.  So on
  an open range the main class alone contributes to the leading coefficient.
* `classPoly_ne_zero_of_norootOK` (plan_C §3.5, task T13): the class polynomial has no zero on the
  **closed** slope range.  Proved through `ph_bern_eq`, the Bernstein/Möbius identity
  `Δ^d · P^h(M, N) = Σ_k A_k V^k U^{d−k}` with `U = ld·N − ln·M ≥ 0`, `V = hn·M − hd·N ≥ 0`.
* `ends_sound` (plan_C §1.6, `ends`, task T13): at a closed endpoint, every class other than
  `(I, J)` that ties for the leading degree has class polynomial vanishing there.

`phR` / `pev_eq_phR` move `ph` into the coefficient field: for `m ≠ 0` and `ρ = n/m`,
`m^d · P(ρ) = P^h(m, n)`, so `ph P m n ≠ 0` gives `P(ρ) ≠ 0` in any field of characteristic zero.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace JSP773.TriC3

open JSP773.TriC0

/-! ### `ph`: the homogeneous evaluation of a coefficient list -/

@[simp] lemma ph_nil (M N : ℤ) : ph [] M N = 0 := rfl

lemma ph_cons (p : ℤ) (Q : List ℤ) (M N : ℤ) :
    ph (p :: Q) M N = p * M ^ Q.length + N * ph Q M N := rfl

lemma ph_cons_zero (A : List ℤ) (U V : ℤ) : ph (0 :: A) U V = V * ph A U V := by
  simp [ph_cons]

lemma ph_append_zero (A : List ℤ) (U V : ℤ) : ph (A ++ [0]) U V = U * ph A U V := by
  induction A with
  | nil => simp [ph_cons]
  | cons p Q ih =>
    simp only [List.cons_append, ph_cons, ih, List.length_append, List.length_cons,
      List.length_nil]
    ring

lemma ph_map_mul (p : ℤ) (A : List ℤ) (U V : ℤ) :
    ph (A.map (fun a => p * a)) U V = p * ph A U V := by
  induction A with
  | nil => simp
  | cons a Q ih =>
    simp only [List.map_cons, ph_cons, ih, List.length_map]
    ring

lemma ph_zipWith_add (U V : ℤ) :
    ∀ (A B : List ℤ), A.length = B.length →
      ph (List.zipWith (· + ·) A B) U V = ph A U V + ph B U V := by
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp_all
  | cons a A' ih =>
    intro B h
    cases B with
    | nil => simp at h
    | cons b B' =>
      have hl : A'.length = B'.length := by simpa using h
      have hz : (List.zipWith (· + ·) A' B').length = A'.length := by
        simp [List.length_zipWith, hl]
      simp only [List.zipWith_cons_cons, ph_cons, ih B' hl, hz]
      rw [← hl]
      ring

/-! ### `mulLin`, `powForm`, `bern` -/

lemma mulLin_length (cU cV : ℤ) (A : List ℤ) : (mulLin cU cV A).length = A.length + 1 := by
  simp [mulLin, List.length_zipWith]

lemma ph_mulLin (cU cV : ℤ) (A : List ℤ) (U V : ℤ) :
    ph (mulLin cU cV A) U V = (cU * U + cV * V) * ph A U V := by
  rw [mulLin, ph_zipWith_add U V _ _ (by simp), ph_append_zero, ph_cons_zero, ph_map_mul,
    ph_map_mul]
  ring

lemma powForm_length (cU cV : ℤ) (e : ℕ) : (powForm cU cV e).length = e + 1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [powForm, mulLin_length, ih]

lemma ph_powForm (cU cV : ℤ) (e : ℕ) (U V : ℤ) :
    ph (powForm cU cV e) U V = (cU * U + cV * V) ^ e := by
  induction e with
  | zero => simp [powForm, ph_cons]
  | succ e ih => rw [powForm, ph_mulLin, ih, pow_succ]; ring

lemma bern_length (hd ld hn ln : ℤ) (P : List ℤ) : (bern hd ld hn ln P).length = P.length := by
  induction P with
  | nil => rfl
  | cons p Q ih =>
    rw [bern]
    simp [List.length_zipWith, powForm_length, mulLin_length, ih]

/-- **The Bernstein transform computes the substituted form.** -/
theorem ph_bern (hd ld hn ln : ℤ) (P : List ℤ) (U V : ℤ) :
    ph (bern hd ld hn ln P) U V = ph P (hd * U + ld * V) (hn * U + ln * V) := by
  induction P with
  | nil => simp [bern]
  | cons p Q ih =>
    rw [bern, ph_zipWith_add U V _ _ (by
      simp [List.length_map, powForm_length, mulLin_length, bern_length]),
      ph_map_mul, ph_powForm, ph_mulLin, ih, ph_cons]

/-- `ph` is homogeneous of degree `P.length − 1`. -/
theorem ph_smul (P : List ℤ) (c M N : ℤ) :
    ph P (c * M) (c * N) = c ^ (P.length - 1) * ph P M N := by
  induction P with
  | nil => simp
  | cons p Q ih =>
    cases Q with
    | nil => simp [ph_cons]
    | cons q Q' =>
      have h1 : (q :: Q').length - 1 = Q'.length := rfl
      have h2 : (p :: q :: Q').length - 1 = Q'.length + 1 := rfl
      rw [ph_cons, ih, h1, ph_cons (p := p), h2, List.length_cons]
      ring

/-- **The pivot identity** of plan_C §3.5: with `U = ld·N − ln·M`, `V = hn·M − hd·N` and
`Δ = hn·ld − ln·hd`, the Bernstein coefficients evaluate to `Δ^d · P^h(M, N)`. -/
theorem ph_bern_eq (hd ld hn ln M N : ℤ) (P : List ℤ) :
    ph (bern hd ld hn ln P) (ld * N - ln * M) (hn * M - hd * N)
      = (hn * ld - ln * hd) ^ (P.length - 1) * ph P M N := by
  rw [ph_bern]
  have h1 : hd * (ld * N - ln * M) + ld * (hn * M - hd * N) = (hn * ld - ln * hd) * M := by ring
  have h2 : hn * (ld * N - ln * M) + ln * (hn * M - hd * N) = (hn * ld - ln * hd) * N := by ring
  rw [h1, h2, ph_smul]

/-! ### A form with coefficients of one sign does not vanish on the closed quadrant -/

lemma ph_lt_zero_of_allNeg {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U + V) :
    ∀ A : List ℤ, A ≠ [] → (∀ a ∈ A, a < 0) → ph A U V < 0 := by
  intro A
  induction A with
  | nil => intro h; exact absurd rfl h
  | cons a Q ih =>
    intro _ hall
    have ha : a < 0 := hall a (by simp)
    cases Q with
    | nil => simpa [ph_cons] using ha
    | cons b Q' =>
      have hQ : ph (b :: Q') U V < 0 :=
        ih (by simp) (fun x hx => hall x (by simp [hx]))
      rcases eq_or_lt_of_le hU with hU0 | hUpos
      · subst hU0
        have hV0 : 0 < V := by omega
        have hz : (0 : ℤ) ^ (b :: Q').length = 0 := by simp [List.length_cons]
        rw [ph_cons, hz]
        have := mul_neg_of_pos_of_neg hV0 hQ
        linarith
      · rw [ph_cons]
        have h1 : a * U ^ (b :: Q').length < 0 :=
          mul_neg_of_neg_of_pos ha (pow_pos hUpos _)
        have h2 : V * ph (b :: Q') U V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hV hQ.le
        linarith

lemma ph_pos_of_allPos {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U + V)
    (A : List ℤ) (hne : A ≠ []) (hall : ∀ a ∈ A, 0 < a) : 0 < ph A U V := by
  have h := ph_lt_zero_of_allNeg hU hV hUV (A.map (fun a => (-1 : ℤ) * a))
    (by simpa using hne) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := hall y hy
      linarith)
  rw [ph_map_mul] at h
  linarith

/-! ### From the checkers to the statements -/

lemma intervalOK_iff {ln ld hn hd : ℤ} :
    intervalOK ln ld hn hd = true ↔ 0 < ld ∧ 0 < hd ∧ ln * hd < hn * ld := by
  simp [intervalOK, and_assoc]

/-- The two nonnegative coordinates attached to a slope inside the range, and the two identities
`Δ·M = hd·U + ld·V`, `Δ·N = hn·U + ln·V`. -/
lemma uv_nonneg {ln ld hn hd m n : ℤ} (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    0 ≤ ld * n - ln * m ∧ 0 ≤ hn * m - hd * n := by
  constructor <;> linarith

lemma uv_pos {ln ld hn hd m n : ℤ} (hΔ : 0 < hn * ld - ln * hd) (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    0 < (ld * n - ln * m) + (hn * m - hd * n) := by
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  by_contra hcon
  rw [not_lt] at hcon
  have hU0 : ld * n - ln * m = 0 := by omega
  have hV0 : hn * m - hd * n = 0 := by omega
  have key : hd * (ld * n - ln * m) + ld * (hn * m - hd * n) = (hn * ld - ln * hd) * m := by ring
  rw [hU0, hV0] at key
  have : 0 < (hn * ld - ln * hd) * m := mul_pos hΔ hm
  omega

/-- **`noroot` soundness (task T13).**  If the Bernstein check passes then the class polynomial of
`(I, J)` has no zero at any slope `n/m` of the closed range `[ln/ld, hn/hd]`.  In particular the
leading coefficient `λ μ⁻¹ (−2m)^w P(ρ)/w!` of plan_C §1.6 is nonzero. -/
theorem classPoly_ne_zero_of_norootOK {c : Cert} {ln ld hn hd I J : ℤ}
    (h : norootOK c ln ld hn hd I J = true) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    ph (classPoly c I J) m n ≠ 0 := by
  rw [norootOK, Bool.and_eq_true] at h
  obtain ⟨hint, hsign⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg hlo hhi
  have hUV := uv_pos hΔ hm hlo hhi
  rw [sameSign, Bool.and_eq_true, Bool.or_eq_true] at hsign
  obtain ⟨hne, hsg⟩ := hsign
  have hne' : bern hd ld hn ln (classPoly c I J) ≠ [] := by
    intro hcon
    rw [hcon] at hne
    simp at hne
  have hmain : ph (bern hd ld hn ln (classPoly c I J)) (ld * n - ln * m) (hn * m - hd * n) ≠ 0 := by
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

/-- **`infinity`'s slack inequality (task T11).**  Every certificate row satisfies
`m·I + n·J ≤ m·i + n·j` at every slope `n/m` of the closed range. -/
theorem slack_sound {c : Cert} {ln ld hn hd I J : ℤ} (h : slackOK c ln ld hn hd I J = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    m * I + n * J ≤ m * i + n * j := by
  rw [slackOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  obtain ⟨hU, hV⟩ := uv_nonneg (ln := ln) (ld := ld) (hn := hn) (hd := hd) hlo hhi
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have hA1 : 0 ≤ ld * (i - I) + ln * (j - J) := h1
  have hA2 : 0 ≤ hd * (i - I) + hn * (j - J) := h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hrhs : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) :=
    add_nonneg (mul_nonneg hU hA2) (mul_nonneg hV hA1)
  rw [← key] at hrhs
  nlinarith [hrhs, hΔ]

/-- `(I, J) = (−1, 1)`: every term of `J` has order `≥ (n − m) − w`, which is plan_C §1.6's bound
both for the degree at `∞` and for `ord₀` at the second pole of the two-pole configuration. -/
theorem slack_main {c : Cert} {ln ld hn hd : ℤ} (h : slackOK c ln ld hn hd (-1) 1 = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m ≤ ld * n) (hhi : hd * n ≤ hn * m) :
    n - m ≤ m * i + n * j := by
  have := slack_sound h hmem hm hlo hhi
  linarith

/-- **Strictness (task T11).**  At an interior slope only the class `(I, J)` attains the bound, so
the leading coefficient of `J` comes from the main class alone. -/
theorem slack_eq {c : Cert} {ln ld hn hd I J : ℤ} (h : slackOK c ln ld hn hd I J = true)
    {i j : ℤ} (hmem : (i, j) ∈ rowClasses c) {m n : ℤ} (hm : 0 < m)
    (hlo : ln * m < ld * n) (hhi : hd * n < hn * m)
    (heq : m * i + n * j = m * I + n * J) : i = I ∧ j = J := by
  rw [slackOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hint, hrows⟩ := h
  obtain ⟨hld, hhd, hlh⟩ := intervalOK_iff.mp hint
  have hΔ : 0 < hn * ld - ln * hd := by omega
  have hU : 0 < ld * n - ln * m := by omega
  have hV : 0 < hn * m - hd * n := by omega
  have hrow := hrows _ hmem
  rw [pairSlackOK, Bool.and_eq_true] at hrow
  obtain ⟨h1, h2⟩ := hrow
  simp only [decide_eq_true_eq] at h1 h2
  have hA1 : 0 ≤ ld * (i - I) + ln * (j - J) := h1
  have hA2 : 0 ≤ hd * (i - I) + hn * (j - J) := h2
  have key : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J))
      = (ld * n - ln * m) * (hd * (i - I) + hn * (j - J))
        + (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := by ring
  have hzero : (hn * ld - ln * hd) * (m * (i - I) + n * (j - J)) = 0 := by
    have : m * (i - I) + n * (j - J) = 0 := by linarith
    rw [this, mul_zero]
  rw [key] at hzero
  have hp1 : 0 ≤ (ld * n - ln * m) * (hd * (i - I) + hn * (j - J)) := mul_nonneg hU.le hA2
  have hp2 : 0 ≤ (hn * m - hd * n) * (ld * (i - I) + ln * (j - J)) := mul_nonneg hV.le hA1
  have e2 : hd * (i - I) + hn * (j - J) = 0 := by
    by_contra hcon
    have : 0 < hd * (i - I) + hn * (j - J) := lt_of_le_of_ne hA2 (Ne.symm hcon)
    nlinarith
  have e1 : ld * (i - I) + ln * (j - J) = 0 := by
    by_contra hcon
    have : 0 < ld * (i - I) + ln * (j - J) := lt_of_le_of_ne hA1 (Ne.symm hcon)
    nlinarith
  refine ⟨?_, ?_⟩
  · have h : (hn * ld - ln * hd) * (i - I) = 0 := by linear_combination hn * e1 - ln * e2
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith
  · have h : (hn * ld - ln * hd) * (j - J) = 0 := by linear_combination ld * e2 - hd * e1
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hΔ.ne'
    · linarith

/-! ### `ends` -/

lemma eqPair_iff {x y : ℤ × ℤ} : eqPair x y = true ↔ x = y := by
  cases x; cases y; simp [eqPair, Prod.ext_iff]

/-- **`ends` soundness (task T13).**  At the closed endpoint `xn/xd`, every class other than
`(I, J)` that ties for the leading degree contributes `0`. -/
theorem ends_sound {c : Cert} {I J xn xd : ℤ} {others : List (ℤ × ℤ)}
    (h : endsOK c I J xn xd others = true) {i j : ℤ} (hmem : (i, j) ∈ rowClasses c)
    (htie : xd * (i - I) + xn * (j - J) = 0) (hne : ¬(i = I ∧ j = J)) :
    ph (classPoly c i j) xd xn = 0 := by
  rw [endsOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hcover, hvan⟩ := h
  have hc := hcover _ hmem
  rw [Bool.or_eq_true, Bool.or_eq_true] at hc
  have htie' : tiesAt xn xd I J (i, j) = true := by
    simp [tiesAt, htie]
  have hmem' : others.any (eqPair (i, j)) = true := by
    rcases hc with (hc | hc) | hc
    · rw [htie'] at hc; simp at hc
    · exact absurd (Prod.mk.injEq .. ▸ eqPair_iff.mp hc) (by simpa [Prod.ext_iff] using hne)
    · exact hc
  rw [List.any_eq_true] at hmem'
  obtain ⟨x, hx, hxe⟩ := hmem'
  have hxv := hvan _ hx
  have : x = (i, j) := (eqPair_iff.mp hxe).symm
  rw [this] at hxv
  simpa using hxv

/-! ### Shape of `classPoly`, and what `certWF3` gives -/

lemma zeros_length (n : ℕ) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]

lemma addAt_length (v : ℤ) : ∀ (i : ℕ) (A : List ℤ), (addAt i v A).length = A.length := by
  intro i
  induction i with
  | zero => intro A; cases A <;> rfl
  | succ i ih =>
    intro A
    cases A with
    | nil => rfl
    | cons x xs => simp [addAt, ih]

lemma monoAdd_length (fw : ℕ) (neg : Bool) (C : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), (monoAdd fw neg C ms A).length = A.length := by
  intro ms
  induction ms with
  | nil => intro A; rfl
  | cons m ms ih => intro A; rw [monoAdd, ih, addAt_length]

lemma classGo_length (c : Cert) (fw : ℕ) (I J : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ),
      (classGo c fw I J js rss A).length = A.length := by
  intro js
  induction js with
  | nil => intro rss A; cases rss <;> rfl
  | cons jt js ih =>
    intro rss A
    cases rss with
    | nil => rfl
    | cons rs rss =>
      have hfold : ∀ (l : List Row) (B : List ℤ),
          (l.foldl (fun ac r =>
            if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
              monoAdd fw (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
            else ac) B).length = B.length := by
        intro l
        induction l with
        | nil => intro B; rfl
        | cons r l ih2 =>
          intro B
          rw [List.foldl_cons, ih2]
          split
          · exact monoAdd_length fw _ _ jt.ms B
          · rfl
      rw [classGo, ih, hfold]

/-- The class polynomial is a binary form of degree exactly `w`: its coefficient list has length
`w + 1`, indexed by the power `Σd ≤ w` of the slope. -/
theorem classPoly_length (c : Cert) (I J : ℤ) : (classPoly c I J).length = c.w + 1 := by
  rw [classPoly, classGo_length, zeros_length]

/-- `ph_bern_eq` for a class polynomial: the Bernstein coefficients evaluate to `Δ^w · P^h(m, n)`. -/
theorem classPoly_bern_eq (c : Cert) (I J hd ld hn ln m n : ℤ) :
    ph (bern hd ld hn ln (classPoly c I J)) (ld * n - ln * m) (hn * m - hd * n)
      = (hn * ld - ln * hd) ^ c.w * ph (classPoly c I J) m n := by
  rw [ph_bern_eq, classPoly_length, Nat.add_sub_cancel]

/-- What `monoWF` asserts about one monomial of a `B_k`: exact bidegree, exact weight `w`, and the
exactness of the division `w!/∏(ν−1)!` used by `classPoly`.  In particular `natSum m.d ≤ w`, so
`classPoly` drops no term. -/
lemma monoWF_spec {w o u v fw : ℕ} {m : Mono} (h : monoWF w o u v fw m = true) :
    m.c.length = u ∧ m.d.length = v ∧ natSum m.c + natSum m.d = w ∧
      facProd (m.c ++ m.d) * (fw / facProd (m.c ++ m.d)) = fw := by
  rw [monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.2⟩

/-- What `certWF3` asserts.  `1 ≤ s, t₀, A, B` is the `min (s, t₀, A, B) ≥ 1` that plan_C §1.4
step 2 and §1.5 need (and that the paper only asserts inside its script). -/
lemma certWF3_spec {c : Cert} (h : certWF3 c = true) :
    1 ≤ c.w ∧ 1 ≤ c.o ∧ 1 ≤ c.s ∧ 1 ≤ c.t0 ∧ 1 ≤ c.A ∧ 1 ≤ c.B ∧
      c.rows.length = c.jets.length ∧
      ∀ jt ∈ c.jets, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true := by
  rw [certWF3, jetsWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun jt hjt m hm => h8 jt hjt m hm⟩

/-! ### The denotation of `classPoly` -/

/-- Adding `v` at index `i` adds `v·N^i·M^{d−i}` to the value of the form. -/
lemma ph_addAt (v M N : ℤ) : ∀ (i : ℕ) (A : List ℤ), i < A.length →
    ph (addAt i v A) M N = ph A M N + v * N ^ i * M ^ (A.length - 1 - i) := by
  intro i
  induction i with
  | zero =>
    intro A hi
    cases A with
    | nil => simp at hi
    | cons x xs =>
      simp only [addAt, ph_cons, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, pow_zero]
      ring
  | succ i ih =>
    intro A hi
    cases A with
    | nil => simp at hi
    | cons x xs =>
      have hi' : i < xs.length := by
        simp only [List.length_cons] at hi; omega
      simp only [addAt, ph_cons, addAt_length, ih xs hi', List.length_cons]
      have : xs.length + 1 - 1 - (i + 1) = xs.length - 1 - i := by omega
      rw [this, pow_succ]
      ring

lemma ph_monoAdd (w o u v : ℕ) (neg : Bool) (C M N : ℤ) :
    ∀ (ms : List Mono) (A : List ℤ), A.length = w + 1 →
      (∀ m ∈ ms, monoWF w o u v (facN w) m = true) →
      ph (monoAdd (facN w) neg C ms A) M N = ph A M N + monoSpec (facN w) neg C M N ms := by
  intro ms
  induction ms with
  | nil => intro A _ _; simp [monoAdd, monoSpec]
  | cons m ms ih =>
    intro A hA hwf
    obtain ⟨-, -, hwt, -⟩ := monoWF_spec (hwf m (by simp))
    have hlt : natSum m.d < A.length := by omega
    have hex : A.length - 1 - natSum m.d = natSum m.c := by omega
    rw [monoAdd, ih _ (by rw [addAt_length]; exact hA) (fun x hx => hwf x (by simp [hx])),
      ph_addAt _ _ _ _ _ hlt, hex, monoSpec]
    ring

lemma ph_rowsFold (c : Cert) (I J M N : ℤ) (jt : Jet) (hwf : ∀ m ∈ jt.ms,
    monoWF c.w c.o jt.u jt.v (facN c.w) m = true) :
    ∀ (rs : List Row) (A : List ℤ), A.length = c.w + 1 →
      ph (rs.foldl (fun ac r =>
          if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
            monoAdd (facN c.w) (decide ((jt.u + jt.v) % 2 = 1)) ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
          else ac) A) M N
        = ph A M N + rowsSpec c (facN c.w) I J M N jt rs := by
  intro rs
  induction rs with
  | nil => intro A _; simp [rowsSpec]
  | cons r rs ih =>
    intro A hA
    rw [List.foldl_cons, rowsSpec]
    by_cases hc : (rowI c jt.u r.a == I && rowJ c jt.v r.b == J) = true
    · rw [if_pos hc, ih _ (by rw [monoAdd_length]; exact hA),
        ph_monoAdd c.w c.o jt.u jt.v _ _ _ _ jt.ms A hA hwf, if_pos hc]
      ring
    · rw [if_neg hc, ih _ hA, if_neg hc]
      ring

lemma ph_classGo (c : Cert) (I J M N : ℤ) :
    ∀ (js : List Jet) (rss : List (List Row)) (A : List ℤ), A.length = c.w + 1 →
      (∀ jt ∈ js, ∀ m ∈ jt.ms, monoWF c.w c.o jt.u jt.v (facN c.w) m = true) →
      ph (classGo c (facN c.w) I J js rss A) M N
        = ph A M N + classSpec c (facN c.w) I J M N js rss := by
  intro js
  induction js with
  | nil => intro rss A _ _; cases rss <;> simp [classGo, classSpec]
  | cons jt js ih =>
    intro rss A hA hwf
    cases rss with
    | nil => simp [classGo, classSpec]
    | cons rs rss =>
      rw [classGo, ih _ _ (by
        rw [show ∀ B : List ℤ, (rs.foldl (fun ac r =>
              if rowI c jt.u r.a == I && rowJ c jt.v r.b == J then
                monoAdd (facN c.w) (decide ((jt.u + jt.v) % 2 = 1))
                  ((r.cp : ℤ) - (r.cn : ℤ)) jt.ms ac
              else ac) B).length = B.length from ?_]
        · exact hA
        · intro B
          induction rs generalizing B with
          | nil => rfl
          | cons r rs ih2 =>
            rw [List.foldl_cons, ih2]
            split
            · exact monoAdd_length _ _ _ jt.ms B
            · rfl)
        (fun x hx => hwf x (by simp [hx])),
        ph_rowsFold c I J M N jt (hwf jt (by simp)) rs A hA, classSpec]
      ring

/-- **The meaning of `classPoly`.**  Under `certWF3 c`, the coefficient list built by `classPoly`
evaluates homogeneously to the sum over the rows of the class displayed in plan_C §1.6.  So
`ph (classPoly c (-1) 1) m n = m^w · P(n/m)` with `P` the paper's leading-coefficient polynomial,
and the `noroot` / `ends` results above are statements about that sum. -/
theorem ph_classPoly {c : Cert} (hwf : certWF3 c = true) (I J M N : ℤ) :
    ph (classPoly c I J) M N = classVal c I J M N := by
  obtain ⟨-, -, -, -, -, -, -, hjets⟩ := certWF3_spec hwf
  have hz : ph (zeros (c.w + 1)) M N = 0 := by
    have : ∀ n : ℕ, ph (zeros n) M N = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [zeros, ph_cons, ih]; ring
    exact this _
  rw [classPoly, classVal, ph_classGo c I J M N c.jets c.rows _ (zeros_length _) hjets, hz]
  ring

/-- **`ends` at an arbitrary slope of the endpoint's ratio.**  `ends_sound` speaks at `(xd, xn)`;
a configuration has `(m, n)` with `n·xd = m·xn`, and the class polynomial vanishes there too. -/
theorem ph_eq_zero_of_ratio {P : List ℤ} {xn xd m n : ℤ} (hxd : xd ≠ 0)
    (hr : n * xd = m * xn) (h : ph P xd xn = 0) : ph P m n = 0 := by
  have h1 : ph P (xd * m) (xd * n) = xd ^ (P.length - 1) * ph P m n := ph_smul P xd m n
  have h2 : ph P (m * xd) (m * xn) = m ^ (P.length - 1) * ph P xd xn := ph_smul P m xd xn
  rw [h, mul_zero] at h2
  rw [show xd * m = m * xd by ring, show xd * n = m * xn by rw [← hr]; ring, h2] at h1
  have := pow_ne_zero (P.length - 1) hxd
  rcases mul_eq_zero.mp h1.symm with h' | h'
  · exact absurd h' this
  · exact h'

/-! ### Moving `ph` into the coefficient field -/

/-- `ph` over an arbitrary commutative ring. -/
def phR {R : Type*} [CommRing R] (P : List ℤ) (M N : R) : R :=
  match P with
  | [] => 0
  | p :: Q => (p : R) * M ^ Q.length + N * phR Q M N

lemma phR_intCast {R : Type*} [CommRing R] (P : List ℤ) (M N : ℤ) :
    ((ph P M N : ℤ) : R) = phR P (M : R) (N : R) := by
  induction P with
  | nil => simp [phR]
  | cons p Q ih => push_cast [ph_cons, phR, ← ih]; ring

/-- In characteristic zero the integer non-vanishing transfers to the coefficient field. -/
theorem phR_ne_zero {R : Type*} [CommRing R] [CharZero R] {P : List ℤ} {M N : ℤ}
    (h : ph P M N ≠ 0) : phR P (M : R) (N : R) ≠ 0 := by
  rw [← phR_intCast]
  exact_mod_cast h

/-- Ordinary evaluation `Σ_j P_j x^j`. -/
def pev {R : Type*} [CommRing R] (P : List ℤ) (x : R) : R :=
  match P with
  | [] => 0
  | p :: Q => (p : R) + x * pev Q x

/-- `P^h(M, N) = M^d · P(N/M)`: the homogeneous and the ordinary evaluation agree. -/
theorem pev_eq_phR {F : Type*} [Field F] (P : List ℤ) (M N : F) (hM : M ≠ 0) :
    M ^ (P.length - 1) * pev P (N / M) = phR P M N := by
  induction P with
  | nil => simp [pev, phR]
  | cons p Q ih =>
    cases Q with
    | nil => simp [pev, phR]
    | cons q Q' =>
      have h1 : (q :: Q').length - 1 = Q'.length := rfl
      have h2 : (p :: q :: Q').length - 1 = Q'.length + 1 := rfl
      rw [h2, pev, phR, List.length_cons, ← ih, h1]
      field_simp
      ring

end JSP773.TriC3

end
