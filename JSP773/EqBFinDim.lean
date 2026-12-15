import JSP773.EqBSplit

/-!
# Appendix B §4: the 80 finite cases settled by counting distinct slacks

Range: `7 ≤ k ≤ 16`, `k ≤ q ≤ 2k - 4`, `p = q + 1` — 85 cases, of which 80 are settled here and 5
in `EqBFinRel`.

Plan: plan_B §1.4, §3.2 ("80 个情形").  Paper: B §4, first paragraph.

**Contents.**
* A *computable* checker.  `okCols k q p` lists all columns with `r ≤ 3`, `a, b < k` and positive
  slack (exactly what the Python script `verify_931_equal_lengths.py` uses); `slacksOf` lists the
  distinct slacks of one parity class, `finDimOK k q` tests whether some class has more distinct
  slacks than its dimension.  Everything is `Int`/`Nat` arithmetic, hence kernel-reducible.
* `finDimCheck_true` — the `decide +kernel` fact (checked beforehand with `#eval finDimCheck`).
* `colFam_finite` — the leaf turning the checker's output into a `ColFam`.

**The leaf's argument.** Take `u, v` witnessing `finDimOK k q`, and one representative column per
distinct slack of the class `(u, v)` (`repsOfClass`).  Then:
* `hr`, `ha`, `hb`, `hpos` hold because every representative comes from `okCols` (a `filter`);
* `hparX`, `hparY` hold because `classCols` filters on `cpar k x = (u, v)`;
* `hinj` holds because representatives of distinct slacks have distinct slacks, and
  `pickRep` returns a column of the prescribed slack (`List.find?` soundness);
* `hcard`: `(repsOfClass …).toFinset.card = (slacksOf …).length` because the map
  `slack ↦ representative` is injective (its left inverse is `dslack k q p`), so
  `nrep k u * nrep k v < card` is the checker's inequality.

**Hints.**
* `List.find?_some` / `List.mem_of_find?_eq_some` give both membership and the predicate.
* `List.Nodup.dedup`, `List.card_toFinset`, `List.toFinset_card_of_nodup`.
* Estimated 350 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-! ### The checker (computable) -/

/-- All columns the Python script considers: `r ≤ 3`, `a, b < k`, positive slack. -/
def okCols (k q p : ℕ) : List Col :=
  (((List.range 4).flatMap fun r =>
      (List.range k).flatMap fun a => (List.range k).map fun b => (r, a, b))).filter
    fun x => decide (0 < dslack k q p x)

/-- The columns of `okCols` in the parity class `(u, v)`. -/
def classCols (k q p u v : ℕ) : List Col :=
  (okCols k q p).filter fun x => decide (cpar k x = (u, v))

/-- The distinct slacks occurring in one parity class. -/
def slacksOf (k q p u v : ℕ) : List ℤ := ((classCols k q p u v).map (dslack k q p)).dedup

/-- A representative column of a given slack inside one parity class. -/
def pickRep (k q p u v : ℕ) (s : ℤ) : Col :=
  ((classCols k q p u v).find? fun x => decide (dslack k q p x = s)).getD (0, 0, 0)

/-- One representative column per distinct slack. -/
def repsOfClass (k q p u v : ℕ) : List Col := (slacksOf k q p u v).map (pickRep k q p u v)

/-- Some parity class has more distinct slacks than its dimension. -/
def finDimOK (k q : ℕ) : Bool :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].any fun uv =>
    decide (nrep k uv.1 * nrep k uv.2 < (slacksOf k q (q + 1) uv.1 uv.2).length)

/-- The 85 pairs `(k, q)` of B §4: `7 ≤ k ≤ 16`, `k ≤ q ≤ 2k - 4`. -/
def finCases : List (ℕ × ℕ) :=
  (List.range' 7 10).flatMap fun k => (List.range' k (k - 3)).map fun q => (k, q)

/-- The 80 pairs settled by counting. -/
def finDimCases : List (ℕ × ℕ) := finCases.filter fun kq => decide (kq ∉ exc)

/-- The checker over the 80 cases. -/
def finDimCheck : Bool := finDimCases.all fun kq => finDimOK kq.1 kq.2

/-! ### The certificate

`#eval finDimCheck` is `true`, and so is every one of the 80 `finDimOK` calls.  The kernel replay
is split **by block length `k`**: `finDimCasesK k` are the cases with that `k`, `finDimCases_split`
glues the ten blocks back into `finDimCases` (a cheap list identity — no slack is computed in it),
and `finDimCheck_true` below is still the statement about the whole list.  The split is only about
kernel resources: one `decide +kernel` over all 80 cases at once costs ≈ 10 min wall (73 s user,
212 s system — the kernel's reduction cache grows without being reclaimed), while the ten blocks
cost ≈ 1 min in total. -/

/-- The cases of `finDimCases` with a given block length `k`. -/
def finDimCasesK (k : ℕ) : List (ℕ × ℕ) := finDimCases.filter fun kq => decide (kq.1 = k)

set_option maxRecDepth 10000 in
/-- **Gluing lemma.** The ten blocks `finDimCasesK 7, …, finDimCasesK 16` are `finDimCases`.
Pure list bookkeeping: `decide +kernel` only has to build `finCases` and filter it. -/
theorem finDimCases_split :
    finDimCases = finDimCasesK 7 ++ finDimCasesK 8 ++ finDimCasesK 9 ++ finDimCasesK 10 ++
      finDimCasesK 11 ++ finDimCasesK 12 ++ finDimCasesK 13 ++ finDimCasesK 14 ++
      finDimCasesK 15 ++ finDimCasesK 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk7 : (finDimCasesK 7).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk8 : (finDimCasesK 8).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk9 : (finDimCasesK 9).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk10 : (finDimCasesK 10).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk11 : (finDimCasesK 11).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk12 : (finDimCasesK 12).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk13 : (finDimCasesK 13).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk14 : (finDimCasesK 14).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk15 : (finDimCasesK 15).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma finDimOK_blk16 : (finDimCasesK 16).all (fun kq => finDimOK kq.1 kq.2) = true := by
  decide +kernel

/-- **Certificate (`decide +kernel`; data-free).** In 80 of the 85 finite cases some parity class
has more distinct slacks than its dimension.  plan_B §3.2 measures the whole Python check at
0.24 s, and the tightest case is `k = 7, q = 10` (17 distinct slacks against dimension 16). -/
theorem finDimCheck_true : finDimCheck = true := by
  rw [finDimCheck, finDimCases_split]
  simp only [List.all_append, finDimOK_blk7, finDimOK_blk8, finDimOK_blk9, finDimOK_blk10,
    finDimOK_blk11, finDimOK_blk12, finDimOK_blk13, finDimOK_blk14, finDimOK_blk15,
    finDimOK_blk16, Bool.and_self]

/-! ### Soundness of the checker -/

/-- Every column of `okCols` has `r ≤ 3`, `a, b < k` and positive slack. -/
private lemma mem_okCols {k q p : ℕ} {x : Col} (hx : x ∈ okCols k q p) :
    x.1 ≤ 3 ∧ x.2.1 < k ∧ x.2.2 < k ∧ 0 < dslack k q p x := by
  rw [okCols, List.mem_filter] at hx
  obtain ⟨hmem, hpos⟩ := hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
  obtain ⟨r, hr, a, ha, b, hb, hx⟩ := hmem
  subst hx
  exact ⟨by omega, ha, hb, by simpa using hpos⟩

/-- Every column of `classCols` lies in `okCols` and has the prescribed parity class. -/
private lemma mem_classCols {k q p u v : ℕ} {x : Col} (hx : x ∈ classCols k q p u v) :
    x ∈ okCols k q p ∧ cpar k x = (u, v) := by
  rw [classCols, List.mem_filter] at hx
  exact ⟨hx.1, by simpa using hx.2⟩

/-- `pickRep` really returns a column of the class with the prescribed slack. -/
private lemma pickRep_spec {k q p u v : ℕ} {s : ℤ} (hs : s ∈ slacksOf k q p u v) :
    pickRep k q p u v s ∈ classCols k q p u v ∧ dslack k q p (pickRep k q p u v s) = s := by
  simp only [slacksOf, List.mem_dedup, List.mem_map] at hs
  obtain ⟨y, hy, hys⟩ := hs
  rcases hfind : (classCols k q p u v).find? (fun x => decide (dslack k q p x = s)) with _ | z
  · rw [List.find?_eq_none] at hfind
    exact absurd hys (by simpa using hfind y hy)
  · have h1 := List.mem_of_find?_eq_some hfind
    have h2 := List.find?_some hfind
    have hpk : pickRep k q p u v s = z := by rw [pickRep, hfind]; rfl
    rw [hpk]
    exact ⟨h1, by simpa using h2⟩

/-! ### The leaf -/

/-- **Leaf (medium).** B §4: the 80 finite cases settled by counting distinct slacks. -/
theorem colFam_finite {k q p : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 16) (hq1 : k ≤ q) (hq2 : q ≤ 2 * k - 4)
    (hp : p = q + 1) (hne : (k, q) ∉ exc) : Nonempty (ColFam k q p) := by
  subst hp
  -- the pair `(k, q)` is one of the 80 cases covered by the checker
  have hmemF : (k, q) ∈ finCases := by
    simp only [finCases, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨k, ⟨by omega, by omega⟩, q, ⟨by omega, by omega⟩, rfl⟩
  have hmem : (k, q) ∈ finDimCases := by
    simp only [finDimCases, List.mem_filter]
    exact ⟨hmemF, by simpa using hne⟩
  have hOK : finDimOK k q = true := by
    have := finDimCheck_true
    rw [finDimCheck, List.all_eq_true] at this
    exact this _ hmem
  -- extract the overfull parity class
  rw [finDimOK, List.any_eq_true] at hOK
  obtain ⟨uv, huv, hlt⟩ := hOK
  obtain ⟨u, v⟩ := uv
  rw [decide_eq_true_eq] at hlt
  have hu2 : u < 2 ∧ v < 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    omega
  -- the representatives
  set S : List ℤ := slacksOf k q (q + 1) u v with hS
  set R : List Col := repsOfClass k q (q + 1) u v with hR
  have key : ∀ x ∈ R.toFinset, ∃ s ∈ S, x = pickRep k q (q + 1) u v s := by
    intro x hx
    rw [List.mem_toFinset, hR, repsOfClass, List.mem_map] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, hxs.symm⟩
  have key' : ∀ x ∈ R.toFinset, x ∈ classCols k q (q + 1) u v := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := key x hx
    exact (pickRep_spec hs).1
  have hok : ∀ x ∈ R.toFinset, x ∈ okCols k q (q + 1) := fun x hx =>
    (mem_classCols (key' x hx)).1
  have hnd : R.Nodup := by
    rw [hR, repsOfClass]
    refine List.Nodup.map_on ?_ (by rw [slacksOf]; exact List.nodup_dedup _)
    intro s₁ h₁ s₂ h₂ h
    rw [← (pickRep_spec h₁).2, ← (pickRep_spec h₂).2, h]
  refine ⟨{ Cols := R.toFinset, u := u, v := v, hu := hu2.1, hv := hu2.2
            hr := fun x hx => (mem_okCols (hok x hx)).1
            ha := fun x hx => (mem_okCols (hok x hx)).2.1
            hb := fun x hx => (mem_okCols (hok x hx)).2.2.1
            hpos := fun x hx => (mem_okCols (hok x hx)).2.2.2
            hparX := ?_, hparY := ?_, hinj := ?_, hcard := ?_ }⟩
  · intro x hx
    have h := (mem_classCols (key' x hx)).2
    rw [cpar, Prod.mk.injEq] at h
    rw [h.1, Nat.mod_eq_of_lt hu2.1]
  · intro x hx
    have h := (mem_classCols (key' x hx)).2
    rw [cpar, Prod.mk.injEq] at h
    rw [h.2, Nat.mod_eq_of_lt hu2.2]
  · intro x hx y hy hxy
    obtain ⟨s₁, h₁, rfl⟩ := key x hx
    obtain ⟨s₂, h₂, rfl⟩ := key y hy
    rw [(pickRep_spec h₁).2, (pickRep_spec h₂).2] at hxy
    rw [hxy]
  · rw [List.toFinset_card_of_nodup hnd, hR, repsOfClass, List.length_map, ← hS]
    exact hlt

end JSP773.EqB
