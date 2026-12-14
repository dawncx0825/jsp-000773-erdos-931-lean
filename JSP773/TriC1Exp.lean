import JSP773.TriC1Code

/-!
# Appendix C: the soundness bridge, the expansion table (task T8, part 3)

The checker expands `B_k` into labelled monomials by folding the factors `(p ε_i + S_i)` and
`(q ε_j + T_j)` one at a time, merging equal keys and dropping everything of label weight above
`cap`.  Here that fold is identified with `subCoef`, the plain "choose a sub-multiset" coefficient
of the specification: for every label pair `(D₁, D₂)` of weight `≤ cap`,

`coefK (kOf c u v D₁ D₂) (expandPoly two c.shF c.shG cap u v ms)`
    `= Σ_{m ∈ ms} z_m · subCoef m.c D₁ · subCoef m.d D₂`.

The proof carries a structural invariant (`EntOK`) saying that every entry is the entry of some
label pair, which together with `codeOf_inj` shows that no other label pair can contribute to the
key of `(D₁, D₂)`.
-/

namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

/-! ## The sort key -/

lemma key_inj {g a b g' a' b' : Nat} (ha : a < 32) (hb : b < 32) (ha' : a' < 32) (hb' : b' < 32)
    (h : g * 1024 + a * 32 + b = g' * 1024 + a' * 32 + b') : g = g' ∧ a = a' ∧ b = b' :=
  ⟨by omega, by omega, by omega⟩

/-- The ambient bounds of one monomial expansion. -/
structure Ctx (c : Cert) (cap u0 v0 : Nat) : Prop where
  wf : WF c
  hu0 : u0 < 32
  hv0 : v0 < 32
  hcap : cap < c.w

/-- A label pair that the expansion at `cap` can carry.  No length bound is needed: the packed
key uses the truncated `u0 - D₁.length`, which is `< 32` regardless. -/
structure Tgt (c : Cert) (cap u0 v0 : Nat) (D₁ D₂ : List Nat) : Prop where
  lab₁ : LabOK c D₁
  lab₂ : LabOK c D₂
  sum : D₁.sum + D₂.sum ≤ cap

/-- **The structural invariant.**  Every entry of a partial expansion is the entry of some label
pair, with at most `n₁` labels taken on the `F`-side and `n₂` on the `G`-side. -/
def EntOK (c : Cert) (cap u0 v0 n₁ n₂ : Nat) (e : Ent) : Prop :=
  ∃ D₁ D₂ : List Nat, LabOK c D₁ ∧ LabOK c D₂ ∧ D₁.sum + D₂.sum ≤ cap ∧
    D₁.length ≤ n₁ ∧ D₂.length ≤ n₂ ∧
    e.grp = codeOf c D₁ D₂ ∧ e.sp = D₁.sum + D₂.sum ∧
    e.u2 = u0 - D₁.length ∧ e.v2 = v0 - D₂.length ∧
    e.key = e.grp * 1024 + e.u2 * 32 + e.v2

lemma entOK_shapeInv (c : Cert) (cap u0 v0 n₁ n₂ : Nat) :
    ShapeInv (EntOK c cap u0 v0 n₁ n₂) := by
  rintro x e hs ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨D₁, D₂, h1, h2, h3, h4, h5, by rw [hs.grp, h6], by rw [hs.sp, h7],
    by rw [hs.u2, h8], by rw [hs.v2, h9], by rw [hs.key, h10, hs.grp, hs.u2, hs.v2]⟩

lemma entOK_mono {cap u0 v0 n₁ n₂ n₁' n₂' : Nat} (h1 : n₁ ≤ n₁') (h2 : n₂ ≤ n₂') {e : Ent}
    (h : EntOK c cap u0 v0 n₁ n₂ e) : EntOK c cap u0 v0 n₁' n₂' e := by
  obtain ⟨D₁, D₂, p1, p2, p3, p4, p5, p6⟩ := h
  exact ⟨D₁, D₂, p1, p2, p3, p4.trans h1, p5.trans h2, p6⟩

lemma codeOf_cons_G (c : Cert) (i : Nat) (D₁ D₂ : List Nat) :
    codeOf c D₁ (i :: D₂) = codeOf c D₁ D₂ + c.shG.getD (i - 1) 0 := by
  simp only [codeOf, ecode]; ring

lemma codeOf_cons_F (c : Cert) (i : Nat) (D₁ D₂ : List Nat) :
    codeOf c (i :: D₁) D₂ = codeOf c D₁ D₂ + c.shF.getD (i - 1) 0 := by
  simp only [codeOf, ecode]; ring

/-- **The key identifies the label class.**  A packed key built from the label pair `(E₁, E₂)`
equals the key of `(D₁, D₂)` exactly when the two pairs agree up to order.  (`codeOf_inj` is what
rules out a collision; without it the aggregated check could pass by cancellation between two
different label classes.) -/
lemma key_val_iff {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) {E₁ E₂ D₁ D₂ : List Nat}
    {g a b : Nat}
    (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂) (hEs : E₁.sum + E₂.sum ≤ cap)
    (hg : g = codeOf c E₁ E₂) (ha : a = u0 - E₁.length) (hb : b = v0 - E₂.length)
    (ht : Tgt c cap u0 v0 D₁ D₂) :
    (g * 1024 + a * 32 + b = kOf c u0 v0 D₁ D₂) ↔ (E₁.Perm D₁ ∧ E₂.Perm D₂) := by
  have hc := ctx.hcap
  have h1 := ctx.hu0
  have h2 := ctx.hv0
  have hs := ht.sum
  constructor
  · intro h
    rw [hg, ha, hb, kOf] at h
    obtain ⟨hcode, -, -⟩ := key_inj (a := u0 - E₁.length) (b := v0 - E₂.length)
      (a' := u0 - D₁.length) (b' := v0 - D₂.length) (by omega) (by omega) (by omega) (by omega) h
    exact codeOf_inj ctx.wf hE₁ hE₂ ht.lab₁ ht.lab₂ (by omega) (by omega) hcode
  · rintro ⟨p1, p2⟩
    rw [hg, ha, hb, kOf, codeOf_perm c p1 p2, p1.length_eq, p2.length_eq]

/-- Under the structural invariant, an entry sits at the key of `(D₁, D₂)` exactly when its own
label pair is `(D₁, D₂)` up to order. -/
lemma key_eq_iff {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) {e : Ent} {E₁ E₂ D₁ D₂ : List Nat}
    (hE₁ : LabOK c E₁) (hE₂ : LabOK c E₂) (hEs : E₁.sum + E₂.sum ≤ cap)
    (hgrp : e.grp = codeOf c E₁ E₂) (hu2 : e.u2 = u0 - E₁.length) (hv2 : e.v2 = v0 - E₂.length)
    (hkey : e.key = e.grp * 1024 + e.u2 * 32 + e.v2)
    (ht : Tgt c cap u0 v0 D₁ D₂) :
    e.key = kOf c u0 v0 D₁ D₂ ↔ (E₁.Perm D₁ ∧ E₂.Perm D₂) := by
  rw [hkey]
  exact key_val_iff ctx hE₁ hE₂ hEs hgrp hu2 hv2 ht

/-! ## Equation lemmas for the checker's steps -/

@[simp] lemma shiftEnts_nil (sideG : Bool) (sh i cap : Nat) :
    shiftEnts sideG sh i cap [] = [] := rfl

lemma shiftEnts_cons_true (sh i cap : Nat) (e : Ent) (es : List Ent) :
    shiftEnts true sh i cap (e :: es) =
      if e.sp + i ≤ cap then
        ({ key := (e.grp + sh) * 1024 + e.u2 * 32 + (e.v2 - 1), grp := e.grp + sh,
            sp := e.sp + i, u2 := e.u2, v2 := e.v2 - 1, p := e.p, n := e.n } : Ent)
          :: shiftEnts true sh i cap es
      else shiftEnts true sh i cap es := by
  rw [shiftEnts]
  rfl

lemma shiftEnts_cons_false (sh i cap : Nat) (e : Ent) (es : List Ent) :
    shiftEnts false sh i cap (e :: es) =
      if e.sp + i ≤ cap then
        ({ key := (e.grp + sh) * 1024 + (e.u2 - 1) * 32 + e.v2, grp := e.grp + sh,
            sp := e.sp + i, u2 := e.u2 - 1, v2 := e.v2, p := e.p, n := e.n } : Ent)
          :: shiftEnts false sh i cap es
      else shiftEnts false sh i cap es := by
  rw [shiftEnts]
  rfl

lemma stepIdx_eq (shL : List Nat) (sideG : Bool) (cap i : Nat) (L : List Ent) :
    stepIdx shL sideG cap i L =
      mergeAdd (epsEnts i L) (shiftEnts sideG (shL.getD (i - 1) 0) i cap L) := rfl

@[simp] lemma foldIdx_nil (shL : List Nat) (sideG : Bool) (cap : Nat) (L : List Ent) :
    foldIdx shL sideG cap [] L = L := rfl

lemma foldIdx_cons (shL : List Nat) (sideG : Bool) (cap i : Nat) (is : List Nat) (L : List Ent) :
    foldIdx shL sideG cap (i :: is) L = foldIdx shL sideG cap is (stepIdx shL sideG cap i L) := rfl

/-! ## A step on the `G`-side -/

lemma sum_erase {D : List Nat} {i : Nat} (hi : i ∈ D) : D.sum = i + (D.erase i).sum := by
  rw [(List.perm_cons_erase hi).sum_eq, List.sum_cons]

lemma entOK_shiftEnts_G {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₂ : n₂ + 1 ≤ v0) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      ∀ x ∈ shiftEnts true (c.shG.getD (i - 1) 0) i cap L, EntOK c cap u0 v0 n₁ (n₂ + 1) x
  | [], _, x, hx => by simp at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    rw [shiftEnts_cons_true] at hx
    split at hx
    · rename_i hkeep
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
        refine ⟨E₁, i :: E₂, h1, ?_, ?_, h4, ?_, ?_, ?_, h8, ?_, rfl⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h2 j hj
        · rw [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
        · rw [codeOf_cons_G, ← h6]
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · exact entOK_shiftEnts_G hi1 hi2 hn₂ es hes x hx
    · exact entOK_shiftEnts_G hi1 hi2 hn₂ es hes x hx

lemma coefK_shiftEnts_G {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ ≤ u0) (hn₂ : n₂ + 1 ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (shiftEnts true (c.shG.getD (i - 1) 0) i cap L)
        = if i ∈ D₂ then coefK (kOf c u0 v0 D₁ (D₂.erase i)) L else 0
  | [], _ => by simp [shiftEnts_nil]
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    have hIH := coefK_shiftEnts_G ctx hi1 hi2 hn₁ hn₂ ht es hes
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    -- the target with one label removed
    have hte : ∀ _ : i ∈ D₂, Tgt c cap u0 v0 D₁ (D₂.erase i) := by
      intro hi
      refine ⟨ht.lab₁, ht.lab₂.erase i, ?_⟩
      have := sum_erase hi
      have := ht.sum
      omega
    have hkey_e : ∀ hi : i ∈ D₂,
        (e.key = kOf c u0 v0 D₁ (D₂.erase i) ↔ (E₁.Perm D₁ ∧ E₂.Perm (D₂.erase i))) := by
      intro hi
      exact key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 (hte hi)
    rw [shiftEnts_cons_true]
    split
    · rename_i hkeep
      rw [coefK_cons, hIH]
      have hkey_new :
          ((e.grp + c.shG.getD (i - 1) 0) * 1024 + e.u2 * 32 + (e.v2 - 1) = kOf c u0 v0 D₁ D₂)
            ↔ (E₁.Perm D₁ ∧ (i :: E₂).Perm D₂) := by
        refine key_val_iff ctx h1 ?_ ?_ ?_ h8 ?_ ht
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h2 j hj
        · rw [List.sum_cons]; omega
        · rw [codeOf_cons_G, ← h6]
        · simp only [List.length_cons]; omega
      by_cases hi : i ∈ D₂
      · rw [if_pos hi, if_pos hi, coefK_cons]
        have hiff : ((e.grp + c.shG.getD (i - 1) 0) * 1024 + e.u2 * 32 + (e.v2 - 1)
            = kOf c u0 v0 D₁ D₂) ↔ (e.key = kOf c u0 v0 D₁ (D₂.erase i)) := by
          rw [hkey_new, hkey_e hi, List.cons_perm_iff_perm_erase]
          constructor
          · rintro ⟨pa, -, pb⟩; exact ⟨pa, pb⟩
          · rintro ⟨pa, pb⟩; exact ⟨pa, hi, pb⟩
        by_cases hm : e.key = kOf c u0 v0 D₁ (D₂.erase i)
        · rw [if_pos (hiff.2 hm), if_pos hm]
        · rw [if_neg (fun hc => hm (hiff.1 hc)), if_neg hm]
      · rw [if_neg hi, if_neg hi, if_neg, zero_add]
        intro hc
        obtain ⟨-, pb⟩ := hkey_new.1 hc
        exact hi (pb.mem_iff.1 (by simp))
    · rename_i hdrop
      rw [hIH]
      by_cases hi : i ∈ D₂
      · rw [if_pos hi, if_pos hi, coefK_cons, if_neg, zero_add]
        intro hc
        obtain ⟨pa, pb⟩ := (hkey_e hi).1 hc
        have e1 : E₁.sum = D₁.sum := pa.sum_eq
        have e2 : E₂.sum = (D₂.erase i).sum := pb.sum_eq
        have e3 := sum_erase hi
        have e4 := ht.sum
        omega
      · rw [if_neg hi, if_neg hi]

/-! ## A step on the `F`-side -/

lemma entOK_shiftEnts_F {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₁ : n₁ + 1 ≤ u0) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      ∀ x ∈ shiftEnts false (c.shF.getD (i - 1) 0) i cap L, EntOK c cap u0 v0 (n₁ + 1) n₂ x
  | [], _, x, hx => by simp at hx
  | e :: es, hL, x, hx => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    rw [shiftEnts_cons_false] at hx
    split at hx
    · rename_i hkeep
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
        refine ⟨i :: E₁, E₂, ?_, h2, ?_, ?_, h5, ?_, ?_, ?_, h9, rfl⟩
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h1 j hj
        · rw [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
        · rw [codeOf_cons_F, ← h6]
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega
      · exact entOK_shiftEnts_F hi1 hi2 hn₁ es hes x hx
    · exact entOK_shiftEnts_F hi1 hi2 hn₁ es hes x hx

lemma coefK_shiftEnts_F {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ + 1 ≤ u0) (hn₂ : n₂ ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      coefK (kOf c u0 v0 D₁ D₂) (shiftEnts false (c.shF.getD (i - 1) 0) i cap L)
        = if i ∈ D₁ then coefK (kOf c u0 v0 (D₁.erase i) D₂) L else 0
  | [], _ => by simp [shiftEnts_nil]
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK c cap u0 v0 n₁ n₂ y := fun y hy => hL y (by simp [hy])
    have hIH := coefK_shiftEnts_F ctx hi1 hi2 hn₁ hn₂ ht es hes
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hL e (by simp)
    have hte : ∀ _ : i ∈ D₁, Tgt c cap u0 v0 (D₁.erase i) D₂ := by
      intro hi
      refine ⟨ht.lab₁.erase i, ht.lab₂, ?_⟩
      have := sum_erase hi
      have := ht.sum
      omega
    have hkey_e : ∀ hi : i ∈ D₁,
        (e.key = kOf c u0 v0 (D₁.erase i) D₂ ↔ (E₁.Perm (D₁.erase i) ∧ E₂.Perm D₂)) := by
      intro hi
      exact key_eq_iff ctx h1 h2 h3 h6 h8 h9 h10 (hte hi)
    rw [shiftEnts_cons_false]
    split
    · rename_i hkeep
      rw [coefK_cons, hIH]
      have hkey_new :
          ((e.grp + c.shF.getD (i - 1) 0) * 1024 + (e.u2 - 1) * 32 + e.v2 = kOf c u0 v0 D₁ D₂)
            ↔ ((i :: E₁).Perm D₁ ∧ E₂.Perm D₂) := by
        refine key_val_iff ctx ?_ h2 ?_ ?_ ?_ h9 ht
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨hi1, hi2⟩
          · exact h1 j hj
        · rw [List.sum_cons]; omega
        · rw [codeOf_cons_F, ← h6]
        · simp only [List.length_cons]; omega
      by_cases hi : i ∈ D₁
      · rw [if_pos hi, if_pos hi, coefK_cons]
        have hiff : ((e.grp + c.shF.getD (i - 1) 0) * 1024 + (e.u2 - 1) * 32 + e.v2
            = kOf c u0 v0 D₁ D₂) ↔ (e.key = kOf c u0 v0 (D₁.erase i) D₂) := by
          rw [hkey_new, hkey_e hi, List.cons_perm_iff_perm_erase]
          constructor
          · rintro ⟨⟨-, pa⟩, pb⟩; exact ⟨pa, pb⟩
          · rintro ⟨pa, pb⟩; exact ⟨⟨hi, pa⟩, pb⟩
        by_cases hm : e.key = kOf c u0 v0 (D₁.erase i) D₂
        · rw [if_pos (hiff.2 hm), if_pos hm]
        · rw [if_neg (fun hc => hm (hiff.1 hc)), if_neg hm]
      · rw [if_neg hi, if_neg hi, if_neg, zero_add]
        intro hc
        obtain ⟨pa, -⟩ := hkey_new.1 hc
        exact hi (pa.mem_iff.1 (by simp))
    · rename_i hdrop
      rw [hIH]
      by_cases hi : i ∈ D₁
      · rw [if_pos hi, if_pos hi, coefK_cons, if_neg, zero_add]
        intro hc
        obtain ⟨pa, pb⟩ := (hkey_e hi).1 hc
        have e1 : E₁.sum = (D₁.erase i).sum := pa.sum_eq
        have e2 : E₂.sum = D₂.sum := pb.sum_eq
        have e3 := sum_erase hi
        have e4 := ht.sum
        omega
      · rw [if_neg hi, if_neg hi]

/-! ## One factor -/

lemma entOK_stepIdx_G {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₂ : n₂ + 1 ≤ v0) (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    ∀ x ∈ stepIdx c.shG true cap i L, EntOK c cap u0 v0 n₁ (n₂ + 1) x := by
  rw [stepIdx_eq]
  refine mem_mergeAdd (entOK_shapeInv c cap u0 v0 n₁ (n₂ + 1)) _ _ ?_ ?_
  · exact mem_epsEnts (entOK_shapeInv c cap u0 v0 n₁ (n₂ + 1)) i L
      (fun e he => entOK_mono (le_refl _) (Nat.le_succ _) (hL e he))
  · exact entOK_shiftEnts_G hi1 hi2 hn₂ L hL

lemma entOK_stepIdx_F {cap u0 v0 n₁ n₂ : Nat} {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ c.o)
    (hn₁ : n₁ + 1 ≤ u0) (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    ∀ x ∈ stepIdx c.shF false cap i L, EntOK c cap u0 v0 (n₁ + 1) n₂ x := by
  rw [stepIdx_eq]
  refine mem_mergeAdd (entOK_shapeInv c cap u0 v0 (n₁ + 1) n₂) _ _ ?_ ?_
  · exact mem_epsEnts (entOK_shapeInv c cap u0 v0 (n₁ + 1) n₂) i L
      (fun e he => entOK_mono (Nat.le_succ _) (le_refl _) (hL e he))
  · exact entOK_shiftEnts_F hi1 hi2 hn₁ L hL

lemma coefK_stepIdx_G {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ ≤ u0) (hn₂ : n₂ + 1 ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂)
    (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shG true cap i L)
      = epsI i * coefK (kOf c u0 v0 D₁ D₂) L
        + (if i ∈ D₂ then coefK (kOf c u0 v0 D₁ (D₂.erase i)) L else 0) := by
  rw [stepIdx_eq, coefK_mergeAdd, coefK_shiftEnts_G ctx hi1 hi2 hn₁ hn₂ ht L hL]
  congr 1
  simpa [coefK, epsI] using denK_epsEnts (fun k' => if k' = kOf c u0 v0 D₁ D₂ then 1 else 0) i L

lemma coefK_stepIdx_F {cap u0 v0 n₁ n₂ : Nat} (ctx : Ctx c cap u0 v0) {i : Nat} (hi1 : 1 ≤ i)
    (hi2 : i ≤ c.o) (hn₁ : n₁ + 1 ≤ u0) (hn₂ : n₂ ≤ v0)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂)
    (L : List Ent) (hL : ∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) :
    coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shF false cap i L)
      = epsI i * coefK (kOf c u0 v0 D₁ D₂) L
        + (if i ∈ D₁ then coefK (kOf c u0 v0 (D₁.erase i) D₂) L else 0) := by
  rw [stepIdx_eq, coefK_mergeAdd, coefK_shiftEnts_F ctx hi1 hi2 hn₁ hn₂ ht L hL]
  congr 1
  simpa [coefK, epsI] using denK_epsEnts (fun k' => if k' = kOf c u0 v0 D₁ D₂ then 1 else 0) i L

/-! ## The folds -/

lemma foldIdx_G {cap u0 v0 n₁ : Nat} (ctx : Ctx c cap u0 v0) (hn₁ : n₁ ≤ u0)
    (F : List Nat → Int) :
    ∀ (l lg : List Nat) (n₂ : Nat) (L : List Ent), LabOK c l → l.length + n₂ ≤ v0 →
      (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) L = F D₁ * subCoef lg D₂) →
      (∀ x ∈ foldIdx c.shG true cap l L, EntOK c cap u0 v0 n₁ (n₂ + l.length) x) ∧
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shG true cap l L) = F D₁ * subCoef (lg ++ l) D₂)
  | [], lg, n₂, L, _, _, hS, hC => by simpa using ⟨hS, hC⟩
  | i :: is, lg, n₂, L, hlab, hlen, hS, hC => by
    have hi := hlab i (by simp)
    have hn₂ : n₂ + 1 ≤ v0 := by simp only [List.length_cons] at hlen; omega
    have hS' : ∀ x ∈ stepIdx c.shG true cap i L, EntOK c cap u0 v0 n₁ (n₂ + 1) x :=
      entOK_stepIdx_G hi.1 hi.2 hn₂ L hS
    have hC' : ∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shG true cap i L)
          = F D₁ * subCoef (lg ++ [i]) D₂ := by
      intro D₁ D₂ ht
      rw [coefK_stepIdx_G ctx hi.1 hi.2 hn₁ hn₂ ht L hS, hC D₁ D₂ ht]
      have hperm : subCoef (lg ++ [i]) D₂ = subCoef (i :: lg) D₂ :=
        subCoef_perm (List.perm_append_singleton i lg) D₂
      rw [hperm, subCoef_cons]
      by_cases hmem : i ∈ D₂
      · have hte : Tgt c cap u0 v0 D₁ (D₂.erase i) := by
          refine ⟨ht.lab₁, ht.lab₂.erase i, ?_⟩
          have := sum_erase hmem
          have := ht.sum
          omega
        rw [if_pos hmem, if_pos hmem, hC D₁ (D₂.erase i) hte]
        ring
      · rw [if_neg hmem, if_neg hmem]
        ring
    have := foldIdx_G ctx hn₁ F is (lg ++ [i]) (n₂ + 1) (stepIdx c.shG true cap i L)
      (hlab.sublist fun j hj => by simp [hj]) (by simp only [List.length_cons] at hlen; omega)
      hS' hC'
    rw [foldIdx_cons]
    refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
    · have := this.1 x hx
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using this
    · have h2 := this.2 D₁ D₂ ht
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

lemma foldIdx_F {cap u0 v0 n₂ : Nat} (ctx : Ctx c cap u0 v0) (hn₂ : n₂ ≤ v0)
    (G : List Nat → Int) :
    ∀ (l lf : List Nat) (n₁ : Nat) (L : List Ent), LabOK c l → l.length + n₁ ≤ u0 →
      (∀ e ∈ L, EntOK c cap u0 v0 n₁ n₂ e) →
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) L = subCoef lf D₁ * G D₂) →
      (∀ x ∈ foldIdx c.shF false cap l L, EntOK c cap u0 v0 (n₁ + l.length) n₂ x) ∧
      (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shF false cap l L) = subCoef (lf ++ l) D₁ * G D₂)
  | [], lf, n₁, L, _, _, hS, hC => by simpa using ⟨hS, hC⟩
  | i :: is, lf, n₁, L, hlab, hlen, hS, hC => by
    have hi := hlab i (by simp)
    have hn₁ : n₁ + 1 ≤ u0 := by simp only [List.length_cons] at hlen; omega
    have hS' : ∀ x ∈ stepIdx c.shF false cap i L, EntOK c cap u0 v0 (n₁ + 1) n₂ x :=
      entOK_stepIdx_F hi.1 hi.2 hn₁ L hS
    have hC' : ∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
        coefK (kOf c u0 v0 D₁ D₂) (stepIdx c.shF false cap i L)
          = subCoef (lf ++ [i]) D₁ * G D₂ := by
      intro D₁ D₂ ht
      rw [coefK_stepIdx_F ctx hi.1 hi.2 hn₁ hn₂ ht L hS, hC D₁ D₂ ht]
      have hperm : subCoef (lf ++ [i]) D₁ = subCoef (i :: lf) D₁ :=
        subCoef_perm (List.perm_append_singleton i lf) D₁
      rw [hperm, subCoef_cons]
      by_cases hmem : i ∈ D₁
      · have hte : Tgt c cap u0 v0 (D₁.erase i) D₂ := by
          refine ⟨ht.lab₁.erase i, ht.lab₂, ?_⟩
          have := sum_erase hmem
          have := ht.sum
          omega
        rw [if_pos hmem, if_pos hmem, hC (D₁.erase i) D₂ hte]
        ring
      · rw [if_neg hmem, if_neg hmem]
        ring
    have := foldIdx_F ctx hn₂ G is (lf ++ [i]) (n₁ + 1) (stepIdx c.shF false cap i L)
      (hlab.sublist fun j hj => by simp [hj]) (by simp only [List.length_cons] at hlen; omega)
      hS' hC'
    rw [foldIdx_cons]
    refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
    · have := this.1 x hx
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 is.length] using this
    · have h2 := this.2 D₁ D₂ ht
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

/-! ## One monomial -/

/-- The start of a monomial's expansion: the single entry of the empty label pair. -/
def E0 (u0 v0 zp zn : Nat) : Ent :=
  { key := u0 * 32 + v0, grp := 0, sp := 0, u2 := u0, v2 := v0, p := zp, n := zn }

lemma subCoef_nil_eq : ∀ D : List Nat, subCoef [] D = if D = [] then (1 : Int) else 0
  | [] => by simp
  | _ :: _ => by simp

lemma subCoef_nil_right_aux : ∀ (l : List Nat) (acc : Nat),
    (if (l.foldl (fun a i => a + i + 1) acc) % 2 = 0 then (1 : Int) else -1)
      = (if acc % 2 = 0 then (1 : Int) else -1) * subCoef l []
  | [], acc => by rw [List.foldl_nil, subCoef_nil_nil, mul_one]
  | i :: l, acc => by
    have hsub : subCoef (i :: l) [] = epsI i * subCoef l [] := by
      rw [subCoef_cons, if_neg (by simp)]; ring
    have hpar : (if (acc + i + 1) % 2 = 0 then (1 : Int) else -1)
        = (if acc % 2 = 0 then (1 : Int) else -1) * epsI i := by
      have h1 : acc % 2 = 0 ∨ acc % 2 = 1 := by omega
      have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [if_neg (by omega), if_pos h1, epsI, if_pos h2]; ring
      · rw [if_pos (by omega), if_pos h1, epsI, if_neg (by omega)]; ring
      · rw [if_pos (by omega), if_neg (by omega), epsI, if_pos h2]; ring
      · rw [if_neg (by omega), if_neg (by omega), epsI, if_neg (by omega)]; ring
    rw [List.foldl_cons, subCoef_nil_right_aux l (acc + i + 1), hsub, hpar]
    ring

/-- The sign the one-sided route pulls out of the `F`-side. -/
lemma subCoef_nil_right (l : List Nat) :
    (if (l.foldl (fun a i => a + i + 1) 0) % 2 = 0 then (1 : Int) else -1) = subCoef l [] := by
  simpa using subCoef_nil_right_aux l 0

lemma entOK_single {cap u0 v0 zp zn : Nat} :
    ∀ x ∈ [E0 u0 v0 zp zn], EntOK c cap u0 v0 0 0 x := by
  intro x hx
  rcases List.mem_singleton.1 hx with rfl
  exact ⟨[], [], by simp [LabOK], by simp [LabOK], by simp, le_refl _, le_refl _, rfl, rfl, rfl,
    rfl, by simp [E0]⟩

lemma coefK_single {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (zp zn : Nat)
    {D₁ D₂ : List Nat} (ht : Tgt c cap u0 v0 D₁ D₂) :
    coefK (kOf c u0 v0 D₁ D₂) [E0 u0 v0 zp zn]
      = ((zp : Int) - zn) * subCoef [] D₁ * subCoef [] D₂ := by
  have hiff := key_val_iff (c := c) (E₁ := []) (E₂ := []) (g := 0) (a := u0) (b := v0) ctx
    (by simp [LabOK]) (by simp [LabOK]) (by simp) rfl (by simp) (by simp) ht
  rw [coefK_cons, coefK_nil, add_zero]
  show (if (u0 * 32 + v0) = kOf c u0 v0 D₁ D₂ then ((zp : Int) - zn) else 0) = _
  have hk : u0 * 32 + v0 = 0 * 1024 + u0 * 32 + v0 := by ring
  rw [hk]
  by_cases hD : D₁ = [] ∧ D₂ = []
  · obtain ⟨rfl, rfl⟩ := hD
    rw [if_pos (hiff.2 ⟨List.Perm.refl _, List.Perm.refl _⟩)]
    simp
  · rw [if_neg]
    · rcases not_and_or.1 hD with h | h
      · rw [subCoef_nil_eq, if_neg h]; ring
      · rw [subCoef_nil_eq D₂, if_neg h]; ring
    · intro hc
      obtain ⟨p1, p2⟩ := hiff.1 hc
      exact hD ⟨List.nil_perm.1 p1, List.nil_perm.1 p2⟩

lemma expandMono_true (shF shG : List Nat) (cap u v : Nat) (m : Mono) :
    expandMono true shF shG cap u v m =
      foldIdx shF false cap m.c (foldIdx shG true cap m.d [E0 u v m.zp m.zn]) := rfl

lemma expandMono_false (shF shG : List Nat) (cap u v : Nat) (m : Mono) :
    expandMono false shF shG cap u v m =
      foldIdx shG true cap m.d
        [if (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 == 0 then E0 u v m.zp m.zn
          else E0 u v m.zn m.zp] := rfl

/-- The `G`-side fold from the single starting entry. -/
lemma foldG_single {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (zp zn : Nat) (l : List Nat)
    (hl : LabOK c l) (hlen : l.length ≤ v0) :
    (∀ x ∈ foldIdx c.shG true cap l [E0 u0 v0 zp zn], EntOK c cap u0 v0 0 l.length x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ →
      coefK (kOf c u0 v0 D₁ D₂) (foldIdx c.shG true cap l [E0 u0 v0 zp zn])
        = ((zp : Int) - zn) * subCoef [] D₁ * subCoef l D₂) := by
  have h := foldIdx_G ctx (Nat.zero_le u0) (fun D => ((zp : Int) - zn) * subCoef [] D) l [] 0
    [E0 u0 v0 zp zn] hl (by omega) entOK_single
    (fun D₁ D₂ ht => coefK_single ctx zp zn ht)
  refine ⟨fun x hx => ?_, fun D₁ D₂ ht => ?_⟩
  · simpa using h.1 x hx
  · simpa using h.2 D₁ D₂ ht

lemma expandMono_spec {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (two : Bool) (m : Mono)
    (hc1 : m.c.length ≤ u0) (hd1 : m.d.length ≤ v0) (hlc : LabOK c m.c) (hld : LabOK c m.d) :
    (∀ x ∈ expandMono two c.shF c.shG cap u0 v0 m, EntOK c cap u0 v0 u0 v0 x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ → (two = false → D₁ = []) →
      coefK (kOf c u0 v0 D₁ D₂) (expandMono two c.shF c.shG cap u0 v0 m)
        = ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂) := by
  cases two
  · -- the one-sided route: the `F`-side contributes only the sign `∏ ε`
    rw [expandMono_false]
    have hsign := subCoef_nil_right m.c
    by_cases hs : (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 == 0
    · have hs' : (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 = 0 := by simpa using hs
      rw [if_pos hs]
      rw [if_pos hs'] at hsign
      have h := foldG_single ctx m.zp m.zn m.d hld hd1
      refine ⟨fun x hx => entOK_mono (Nat.zero_le _) (by omega) (h.1 x hx), fun D₁ D₂ ht ho => ?_⟩
      have hD : D₁ = [] := ho rfl
      subst hD
      rw [h.2 [] D₂ ht, ← hsign]
      simp only [subCoef_nil_nil]
    · have hs' : ¬ (m.c.foldl (fun acc i => acc + i + 1) 0) % 2 = 0 := by simpa using hs
      rw [if_neg hs]
      rw [if_neg hs'] at hsign
      have h := foldG_single ctx m.zn m.zp m.d hld hd1
      refine ⟨fun x hx => entOK_mono (Nat.zero_le _) (by omega) (h.1 x hx), fun D₁ D₂ ht ho => ?_⟩
      have hD : D₁ = [] := ho rfl
      subst hD
      rw [h.2 [] D₂ ht, ← hsign]
      simp only [subCoef_nil_nil]
      ring
  · -- the two-sided route
    rw [expandMono_true]
    have hG := foldG_single ctx m.zp m.zn m.d hld hd1
    have hF := foldIdx_F ctx (show m.d.length ≤ v0 from hd1)
      (fun D => ((m.zp : Int) - m.zn) * subCoef m.d D) m.c [] 0
      (foldIdx c.shG true cap m.d [E0 u0 v0 m.zp m.zn]) hlc (by omega)
      (fun x hx => entOK_mono (Nat.zero_le _) (le_refl _) (hG.1 x hx))
      (fun D₁ D₂ ht => by rw [hG.2 D₁ D₂ ht]; ring)
    refine ⟨fun x hx => entOK_mono (by omega) (by omega) (hF.1 x hx), fun D₁ D₂ ht _ => ?_⟩
    rw [hF.2 D₁ D₂ ht]
    simp only [List.nil_append]
    ring

/-! ## One `B_k` -/

lemma expandMonos_eq_map (two : Bool) (shF shG : List Nat) (cap u v : Nat) :
    ∀ ms : List Mono,
      expandMonos two shF shG cap u v ms = ms.map (fun m => expandMono two shF shG cap u v m)
  | [] => rfl
  | m :: ms => by rw [expandMonos, expandMonos_eq_map two shF shG cap u v ms, List.map_cons]

lemma expandPoly_spec {cap u0 v0 : Nat} (ctx : Ctx c cap u0 v0) (two : Bool) (ms : List Mono)
    (hms : ∀ m ∈ ms, m.c.length ≤ u0 ∧ m.d.length ≤ v0 ∧ LabOK c m.c ∧ LabOK c m.d) :
    (∀ x ∈ expandPoly two c.shF c.shG cap u0 v0 ms, EntOK c cap u0 v0 u0 v0 x) ∧
    (∀ D₁ D₂, Tgt c cap u0 v0 D₁ D₂ → (two = false → D₁ = []) →
      coefK (kOf c u0 v0 D₁ D₂) (expandPoly two c.shF c.shG cap u0 v0 ms)
        = (ms.map (fun m => ((m.zp : Int) - m.zn) * subCoef m.c D₁ * subCoef m.d D₂)).sum) := by
  constructor
  · refine mem_mergeAll (entOK_shapeInv c cap u0 v0 u0 v0) _ ?_
    intro L hL
    rw [expandMonos_eq_map, List.mem_map] at hL
    obtain ⟨m, hm, rfl⟩ := hL
    obtain ⟨h1, h2, h3, h4⟩ := hms m hm
    exact (expandMono_spec ctx two m h1 h2 h3 h4).1
  · intro D₁ D₂ ht ho
    rw [expandPoly, coefK, denK_mergeAll, expandMonos_eq_map, List.map_map]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hms m hm
    exact (expandMono_spec ctx two m h1 h2 h3 h4).2 D₁ D₂ ht ho

end JSP773.TriC1
