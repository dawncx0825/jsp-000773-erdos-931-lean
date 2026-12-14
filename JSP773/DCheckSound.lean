import JSP773.DCheck

/-!
# Soundness of the certificate checker, part 1: `certOk` ⇒ `M N ≡ I (mod P)`
-/

namespace JSP773.DCheck

open JSP773.Comp

open Finset

lemma chk_sound {S U r : ℕ} {np : List ℕ} :
    ∀ (rows : List (List ℕ)) (qs : List ℕ) (i0 : ℕ), chk S U r np rows qs i0 = true →
      rows.length = qs.length ∧ ∀ idx (h : idx < rows.length) (hq : idx < qs.length),
        dot rows[idx] np = 2 ^ (S * (i0 + idx)) + P * qs[idx] ∧ digOk S U r qs[idx] = true
  | [], [], _, _ => ⟨rfl, fun idx h => by simp at h⟩
  | [], _ :: _, _, h => by simp [chk] at h
  | _ :: _, [], _, h => by simp [chk] at h
  | row :: rs, q :: qs, i0, h => by
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hrest⟩ := chk_sound rs qs (i0 + 1) h3
    refine ⟨by simp [hl], fun idx hidx hq => ?_⟩
    rcases idx with _ | idx
    · simpa using ⟨h1, h2⟩
    · have := hrest idx (by simpa using hidx) (by simpa using hq)
      simp only [List.getElem_cons_succ]
      rw [show i0 + (idx + 1) = i0 + 1 + idx by ring]; exact this

lemma dot_eq_sum : ∀ (a b : List ℕ), a.length = b.length →
    dot a b = ∑ k ∈ range a.length, a.getD k 0 * b.getD k 0
  | [], [], _ => by simp [dot]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [dot, dot_eq_sum xs ys h, List.length_cons, sum_range_succ']
    simp [add_comm]

lemma zip3_map {α : Type*} (f g h : α → ℕ) :
    ∀ l : List α, zip3 (l.map f) (l.map g) (l.map h) = l.map fun p => f p * g p % P * h p % P
  | [] => rfl
  | x :: xs => by simp [zip3, zip3_map f g h xs]

theorem rowsFlat_eq (R : Rec) : rowsFlat R = (descs R).map fun D => (cols R).map (entN R D) := by
  simp only [rowsFlat, descs, List.map_flatMap, List.flatMap_map, List.map_map, sideX, sideY,
    Function.comp_def, zip3_map]
  rfl

lemma entN_lt (R : Rec) (D : ℕ × ℕ × Kind × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : entN R D p < 2 ^ 17 := by
  have : entN R D p < P := by unfold entN; exact Nat.mod_lt _ (by decide)
  exact this.trans (by decide)

/-- **`certOk` gives `M N = I + P Q` entrywise**, with `M` the rows of (6) mod `P` (indexed by
`descs`), `N_{kj}` the `j`-th digit of `np_k` and `Q_{ij}` the `j`-th digit of `qp_i`. -/
theorem certOk_sound {R : Rec} {S : ℕ} {np qp : List ℕ} (h : certOk R S np qp = true) :
    (descs R).length = qp.length ∧ np.length = (cols R).length ∧
    ∀ idx < qp.length, ∀ j < qp.length,
      ∑ k ∈ range (cols R).length,
          entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) * dig S (np.getD k 0) j =
        (if j = idx then 1 else 0) + P * dig S (qp.getD idx 0) j := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hchk⟩ := h
  obtain ⟨hlen, hrow⟩ := chk_sound _ _ _ hchk
  have hlenD : (descs R).length = qp.length := by rw [← hlen, rowsFlat_eq, List.length_map]
  refine ⟨hlenD, hnl, fun idx hidx j hj => ?_⟩
  have hidx' : idx < (rowsFlat R).length := by rw [hlen]; exact hidx
  obtain ⟨hdot, hq⟩ := hrow idx hidx' hidx
  have hrowEq : (rowsFlat R)[idx] = (cols R).map (entN R ((descs R).getD idx dD)) := by
    simp only [rowsFlat_eq, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [hlenD]; exact hidx)]
  rw [hrowEq, dot_eq_sum _ _ (by rw [List.length_map, hnl]), List.length_map, zero_add] at hdot
  have key := DPack.packed_row (S := S) (A := 17) (T := 17) (U := S - 17) (r := qp.length)
    (c := (cols R).length) (P := P)
    (M := fun k => entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)))
    (np := fun k => np.getD k 0) (q := qp[idx]) hidx (fun k _ => entN_lt _ _ _)
    (fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hnl]; exact hk)]
      exact hnp _ (List.getElem_mem _))
    hq (by decide) hc hP
    (by
      rw [← hdot]; refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [List.getD_eq_getElem (l := List.map _ _) _ (by rw [List.length_map]; exact hk'),
        List.getElem_map, List.getD_eq_getElem (l := cols R) _ hk']) j hj
  rw [List.getD_eq_getElem _ _ hidx]
  exact key

/-- The hypotheses of the blocked certificate: head checks plus one check per row. -/
structure CertOK (R : Rec) (S : ℕ) (np qp : List ℕ) : Prop where
  head : headChk R S np qp = true
  rows : ∀ idx < qp.length, rowChk R S (S - 17) qp.length np qp idx = true

/-- **The blocked certificate gives `M N = I + P Q` entrywise**, as `certOk_sound` does. -/
theorem certOK_sound {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp) :
    (descs R).length = qp.length ∧ np.length = (cols R).length ∧
    ∀ idx < qp.length, ∀ j < qp.length,
      ∑ k ∈ range (cols R).length,
          entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) * dig S (np.getD k 0) j =
        (if j = idx then 1 else 0) + P * dig S (qp.getD idx 0) j := by
  obtain ⟨hh, hrows⟩ := h
  simp only [headChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hh
  obtain ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hlenD⟩ := hh
  refine ⟨hlenD, hnl, fun idx hidx j hj => ?_⟩
  have hrow := hrows idx hidx
  simp only [rowChk, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨hdot, hq⟩ := hrow
  rw [rowAt, dot_eq_sum _ _ (by rw [List.length_map, hnl]), List.length_map] at hdot
  exact DPack.packed_row (S := S) (A := 17) (T := 17) (U := S - 17) (r := qp.length)
    (c := (cols R).length) (P := P)
    (M := fun k => entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)))
    (np := fun k => np.getD k 0) (q := qp.getD idx 0) hidx (fun k _ => entN_lt _ _ _)
    (fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hnl]; exact hk)]
      exact hnp _ (List.getElem_mem _))
    hq (by decide) hc hP
    (by
      rw [← hdot]; refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [List.getD_eq_getElem (l := List.map _ _) _ (by rw [List.length_map]; exact hk'),
        List.getElem_map, List.getD_eq_getElem (l := cols R) _ hk']) j hj

/-- Blocks `[lo, lo+n)` of row checks give each row in the range. -/
lemma blockChk_rows {R : Rec} {S U r : ℕ} {np qp : List ℕ} {lo n : ℕ}
    (h : blockChk R S U r np qp lo n = true) : ∀ i, lo ≤ i → i < lo + n → rowChk R S U r np qp i = true := by
  simp only [blockChk, List.all_eq_true, List.mem_range'_1] at h
  exact fun i h1 h2 => h i ⟨h1, h2⟩

/-- The one-shot `certOk` also gives the blocked hypotheses (for small records). -/
theorem CertOK.of_certOk {R : Rec} {S : ℕ} {np qp : List ℕ} (h : certOk R S np qp = true) :
    CertOK R S np qp := by
  obtain ⟨hlenD, hnl, -⟩ := certOk_sound h
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hP⟩, -⟩, hnp⟩, hchk⟩ := h
  refine ⟨?_, fun idx hidx => ?_⟩
  · simp only [headChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hlenD⟩
  · obtain ⟨hlen, hrow⟩ := chk_sound _ _ _ hchk
    have hidx' : idx < (rowsFlat R).length := by rw [hlen]; exact hidx
    obtain ⟨hdot, hq⟩ := hrow idx hidx' hidx
    have hrowEq : (rowsFlat R)[idx] = rowAt R idx := by
      simp only [rowsFlat_eq, List.getElem_map, rowAt]
      rw [List.getD_eq_getElem _ _ (by rw [hlenD]; exact hidx)]
    rw [hrowEq, zero_add] at hdot
    simp only [rowChk, Bool.and_eq_true, beq_iff_eq]
    rw [List.getD_eq_getElem _ _ hidx]
    exact ⟨hdot, hq⟩

/-- Chain one more block of row checks onto the rows already covered. -/
lemma cover_step {f : ℕ → Bool} {lo n hi : ℕ} (he : lo + n = hi)
    (h1 : ∀ i < lo, f i = true) (h2 : (List.range' lo n).all f = true) : ∀ i < hi, f i = true := by
  simp only [List.all_eq_true, List.mem_range'_1] at h2
  intro i hi'
  by_cases h : i < lo
  · exact h1 i h
  · exact h2 i ⟨by omega, by omega⟩

lemma cover_nil {f : ℕ → Bool} : ∀ i < 0, f i = true := by omega


/-- `chk2` over a list of rows, starting at index `i`, gives each row's packed identity. -/
lemma chk2_sound {S U r : ℕ} {np qp : List ℕ} :
    ∀ (l : List (List ℕ)) (i : ℕ), chk2 S U r np qp l i = true →
      ∀ k, (hk : k < l.length) →
        dot l[k] np = 2 ^ (S * (i + k)) + P * qp.getD (i + k) 0 ∧
          digOk S U r (qp.getD (i + k) 0) = true := by
  intro l
  induction l with
  | nil => intro i _ k hk; simp at hk
  | cons row rs ih =>
      intro i h k hk
      simp only [chk2, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hd, hq⟩, hrest⟩ := h
      cases k with
      | zero => simpa using ⟨hd, hq⟩
      | succ k' =>
          have hk' : k' < rs.length := by simpa using hk
          have := ih (i + 1) hrest k' hk'
          have he : i + 1 + k' = i + (k' + 1) := by omega
          rw [he] at this
          simpa using this

/-- A block taken as a slice of `rowsFlat` gives the row checks on `[lo, lo + n)`. -/
lemma blockChk2_rows {R : Rec} {S U r : ℕ} {np qp : List ℕ} {lo n : ℕ}
    (hr : lo + n ≤ (descs R).length) (h : blockChk2 R S U r np qp lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → rowChk R S U r np qp i = true := by
  have hlenF : (rowsFlat R).length = (descs R).length := by rw [rowsFlat_eq, List.length_map]
  intro i h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, i = lo + k := ⟨i - lo, by omega⟩
  have hk : k < (((rowsFlat R).drop lo).take n).length := by
    simp only [List.length_take, List.length_drop, hlenF, lt_min_iff]
    omega
  obtain ⟨hd, hq⟩ := chk2_sound (S := S) (U := U) (r := r) (np := np) (qp := qp) _ lo h k hk
  have hidx : lo + k < (rowsFlat R).length := by rw [hlenF]; omega
  have hget : (((rowsFlat R).drop lo).take n)[k] = rowAt R (lo + k) := by
    rw [List.getElem_take, List.getElem_drop]
    simp only [rowsFlat_eq, List.getElem_map, rowAt]
    rw [List.getD_eq_getElem _ _ (by rw [← hlenF]; exact hidx)]
  rw [hget] at hd
  simp only [rowChk, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hd, hq⟩

/-- Chain one more block, stated for row ranges rather than `List.range'`. -/
lemma cover_step' {f : ℕ → Bool} {lo n hi : ℕ} (he : lo + n = hi)
    (h1 : ∀ i < lo, f i = true) (h2 : ∀ i, lo ≤ i → i < lo + n → f i = true) :
    ∀ i < hi, f i = true := by
  intro i hi'
  by_cases h : i < lo
  · exact h1 i h
  · exact h2 i (by omega) (by omega)

end JSP773.DCheck
