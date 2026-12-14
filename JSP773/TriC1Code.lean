import JSP773.TriC1Base

/-!
# Appendix C: the soundness bridge, the label code (task T8, part 2)

`certWF` unpacked, and the key soundness ingredient: the base-`β` code `codeOf` of a label
multiset pair is **injective** on the pairs of total weight `< w`, so two different label classes
can never share a `grp` (and the check can never pass vacuously by collision).
-/

namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

/-- Labels that index a real jet of `c`. -/
def LabOK (c : Cert) (D : List Nat) : Prop := ∀ i ∈ D, 1 ≤ i ∧ i ≤ c.o

lemma LabOK.sublist {D E : List Nat} (h : LabOK c D) (hs : ∀ i ∈ E, i ∈ D) : LabOK c E :=
  fun i hi => h i (hs i hi)

lemma LabOK.erase {D : List Nat} (h : LabOK c D) (i : Nat) : LabOK c (D.erase i) :=
  h.sublist fun _ hj => List.mem_of_mem_erase hj

lemma LabOK.perm {D E : List Nat} (h : LabOK c D) (hp : D.Perm E) : LabOK c E :=
  fun i hi => h i (hp.mem_iff.2 hi)

lemma LabOK.one_le {D : List Nat} (h : LabOK c D) : ∀ i ∈ D, 1 ≤ i := fun i hi => (h i hi).1

/-! ## `certWF` unpacked -/

/-- The content of `certWF`. -/
structure WF (c : Cert) : Prop where
  w3 : 3 ≤ c.w
  w32 : c.w < 32
  o1 : 1 ≤ c.o
  shF : c.shF = powersFrom (c.w + 1) 1 c.o
  shG : c.shG = powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o
  rlen : c.rows.length = c.jets.length
  jets : ∀ j ∈ c.jets, jetWF c j = true
  rows : ∀ rs ∈ c.rows, ∀ r ∈ rs, r.a ≤ c.w ∧ r.b ≤ c.w

lemma wf_of_certWF (h : certWF c = true) : WF c := by
  unfold certWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

lemma jetWF_spec {j : Jet} (h : jetWF c j = true) :
    j.u ≤ c.w ∧ j.v ≤ c.w ∧ ∀ m ∈ j.ms, m.c.length ≤ j.u ∧ m.d.length ≤ j.v ∧
      LabOK c m.c ∧ LabOK c m.d := by
  unfold jetWF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun m hm => ⟨(h.2 m hm).1.1.1, (h.2 m hm).1.1.2, (h.2 m hm).1.2,
    (h.2 m hm).2⟩⟩

/-! ## The place values -/

lemma powersFrom_getD (b : Nat) : ∀ (n v j : Nat), j < n → (powersFrom b v n).getD j 0 = v * b ^ j
  | 0, _, _, h => absurd h (by omega)
  | n + 1, v, 0, _ => by simp [powersFrom]
  | n + 1, v, j + 1, h => by
    have hj : j < n := by omega
    rw [powersFrom, List.getD_cons_succ, powersFrom_getD b n (v * b) j hj, pow_succ]
    ring

lemma valOf_mvecF_nil (b : Nat) : ∀ (n s : Nat), valOf b (mvecF s [] n) = 0
  | 0, _ => rfl
  | n + 1, s => by simp [mvecF, valOf, valOf_mvecF_nil b n (s + 1)]

lemma ecode_powersFrom (b v n : Nat) : ∀ (D : List Nat), (∀ i ∈ D, 1 ≤ i ∧ i ≤ n) →
    ecode (powersFrom b v n) D = v * valOf b (mvecF 1 D n)
  | [], _ => by simp [ecode, valOf_mvecF_nil]
  | i :: D, h => by
    have hi := h i (by simp)
    have hD : ∀ j ∈ D, 1 ≤ j ∧ j ≤ n := fun j hj => h j (by simp [hj])
    rw [ecode, ecode_powersFrom b v n D hD, powersFrom_getD b n v (i - 1) (by omega),
      valOf_mvecF_cons b D i n 1 (by omega) (by omega)]
    ring

lemma ecode_perm (sh : List Nat) {D E : List Nat} (h : D.Perm E) : ecode sh D = ecode sh E := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [ecode, ecode, ih]
  | swap a b l => rw [ecode, ecode, ecode, ecode]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma codeOf_perm (c : Cert) {D₁ D₂ E₁ E₂ : List Nat} (h1 : D₁.Perm E₁) (h2 : D₂.Perm E₂) :
    codeOf c D₁ D₂ = codeOf c E₁ E₂ := by
  rw [codeOf, codeOf, ecode_perm _ h1, ecode_perm _ h2]

/-! ## Multiplicity vectors -/

lemma count_le_sum : ∀ (D : List Nat) (a : Nat), (∀ i ∈ D, 1 ≤ i) → D.count a ≤ D.sum
  | [], _, _ => by simp
  | i :: D, a, h => by
    have h1 : 1 ≤ i := h i (by simp)
    have := count_le_sum D a (fun j hj => h j (by simp [hj]))
    rw [List.count_cons, List.sum_cons]
    split <;> omega

lemma mvecF_lt (b : Nat) (D : List Nat) (hb : D.sum < b) (h1 : ∀ i ∈ D, 1 ≤ i) :
    ∀ (n s : Nat), ∀ x ∈ mvecF s D n, x < b
  | 0, _, x, hx => by simp [mvecF] at hx
  | n + 1, s, x, hx => by
    rw [mvecF] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact lt_of_le_of_lt (count_le_sum D s h1) hb
    · exact mvecF_lt b D hb h1 n (s + 1) x hx

lemma mvecF_perm (n : Nat) {D E : List Nat} (hD : ∀ i ∈ D, 1 ≤ i ∧ i ≤ n)
    (hE : ∀ i ∈ E, 1 ≤ i ∧ i ≤ n) (h : mvecF 1 D n = mvecF 1 E n) : D.Perm E := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · have h1 : a - 1 < n := by omega
    have := congrArg (fun l => List.getD l (a - 1) 0) h
    simp only [mvecF_getD 1 D n (a - 1) h1, mvecF_getD 1 E n (a - 1) h1] at this
    have hr : 1 + (a - 1) = a := by omega
    rwa [hr] at this
  · have hdD : a ∉ D := fun hc => ha (hD a hc)
    have hdE : a ∉ E := fun hc => ha (hE a hc)
    rw [List.count_eq_zero_of_not_mem hdD, List.count_eq_zero_of_not_mem hdE]

/-! ## Injectivity of the code -/

/-- **No two label classes share a `grp`.**  This is what makes the aggregated check sound: the
`grp` of an entry determines its label multiset pair, as long as the total label weight stays
below `w` (and it does: the truncation `pX + qY + ΣD < w` with `X, Y, p, q ≥ 1` forces it). -/
lemma codeOf_inj (hWF : WF c) {D₁ D₂ E₁ E₂ : List Nat}
    (hD₁ : LabOK c D₁) (hD₂ : LabOK c D₂) (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂)
    (hsD : D₁.sum + D₂.sum < c.w) (hsE : E₁.sum + E₂.sum < c.w)
    (h : codeOf c D₁ D₂ = codeOf c E₁ E₂) : D₁.Perm E₁ ∧ D₂.Perm E₂ := by
  set b := c.w + 1 with hb
  set o := c.o with ho
  have hcode : ∀ (F₁ F₂ : List Nat), LabOK c F₁ → LabOK c F₂ →
      codeOf c F₁ F₂ = valOf b (mvecF 1 F₁ o ++ mvecF 1 F₂ o) := by
    intro F₁ F₂ hF₁ hF₂
    rw [codeOf, hWF.shF, hWF.shG, ecode_powersFrom b 1 o F₁ hF₁,
      ecode_powersFrom b _ o F₂ hF₂, valOf_append, mvecF_length]
    ring
  rw [hcode D₁ D₂ hD₁ hD₂, hcode E₁ E₂ hE₁ hE₂] at h
  have hlt : ∀ (F₁ F₂ : List Nat), LabOK c F₁ → LabOK c F₂ → F₁.sum + F₂.sum < c.w →
      ∀ x ∈ mvecF 1 F₁ o ++ mvecF 1 F₂ o, x < b := by
    intro F₁ F₂ hF₁ hF₂ hs x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mvecF_lt b F₁ (by omega) hF₁.one_le o 1 x hx
    · exact mvecF_lt b F₂ (by omega) hF₂.one_le o 1 x hx
  have hlen : (mvecF 1 D₁ o ++ mvecF 1 D₂ o).length = (mvecF 1 E₁ o ++ mvecF 1 E₂ o).length := by
    simp [mvecF_length]
  have heq := valOf_inj b (by omega) _ _ hlen (hlt D₁ D₂ hD₁ hD₂ hsD) (hlt E₁ E₂ hE₁ hE₂ hsE) h
  have hl1 : (mvecF 1 D₁ o).length = (mvecF 1 E₁ o).length := by simp [mvecF_length]
  obtain ⟨h1, h2⟩ := List.append_inj heq hl1
  refine ⟨mvecF_perm o (fun i hi => hD₁ i hi) (fun i hi => hE₁ i hi) h1,
    mvecF_perm o (fun i hi => hD₂ i hi) (fun i hi => hE₂ i hi) h2⟩

end JSP773.TriC1
