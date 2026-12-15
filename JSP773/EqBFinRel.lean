import JSP773.Cert.EqBFinRel5

/-!
# Appendix B §4: the five exceptional finite cases

**Leaf of this file.** `colRelRep_exceptional` : in each of the five cases
`(k, q) ∈ {(7,7), (7,8), (7,9), (8,8), (9,9)}` (with `p = q + 1`) the explicit relation of
`Cert.EqBFinRel5` is a `ColRelRep k q p`.

Plan: plan_B §1.4, §3.2.  Paper: B §4, the table and the paragraph after it.

Argument.  Pick the `RelData` with the given `(k, q)` out of `excData` (the coverage test of
`excCheck` identifies the list of pairs, so a `fin_cases`/`interval_cases`-style match works), and
read the fields of `ColRelRep` off `relOK`:
* `Cols := (R.cs.map Prod.fst).toFinset`, `c := fun x => (R.coef x : ℚ)`, `u := 0`, `v := 0`;
* `hparX`, `hparY` from the `cpar R.k e.1 = (0, 0)` conjunct (unfold `cpar`);
* `hvanish` from the grid conjunct, after `colCQ_eq_colCZ` and `Int.cast_injective`; note the sum
  over the `Finset` equals the sum over the list because the keys are `Nodup`
  (`List.sum_toFinset`);
* `hpos`, `huniq`, `hc₀` from the remaining conjuncts; `c x ≠ 0` is `R.coef x ≠ 0` by
  `Int.cast_eq_zero`.

Hints.
* The only genuinely finite step is "`(k, q) ∈ exc` ⟹ one of five"; do it by
  `simp [exc] at hmem; rcases hmem` and then `decide`-driven lookups in `excData`.
* Estimated 250 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-! ### Reading the coefficient off a `RelData` with `Nodup` keys -/

/-- With pairwise distinct keys, `find?` on a key returns exactly its entry. -/
private lemma find?_key {cs : List (Col × ℤ)} (hnd : (cs.map Prod.fst).Nodup)
    {e : Col × ℤ} (he : e ∈ cs) : cs.find? (fun f => decide (f.1 = e.1)) = some e := by
  induction cs with
  | nil => cases he
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with h | h
    · subst h
      exact List.find?_cons_of_pos (by simp)
    · have hne : ¬ (a.1 = e.1) := by
        intro hh
        exact hnd.1 (hh ▸ List.mem_map.mpr ⟨e, h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

/-- With pairwise distinct keys, `RelData.coef` on a key is that key's coefficient. -/
private lemma coef_of_mem {R : RelData} (hnd : (R.cs.map Prod.fst).Nodup)
    {e : Col × ℤ} (he : e ∈ R.cs) : R.coef e.1 = e.2 := by
  rw [RelData.coef, find?_key hnd he]
  rfl

/-- **Leaf (medium).** B §4: the five cases where a column lies in the span of the columns of
strictly greater slack. -/
theorem colRelRep_exceptional {k q p : ℕ} (hp : p = q + 1)
    (hmem : (k, q) ∈ exc) : Nonempty (ColRelRep k q p) := by
  subst hp
  -- locate the record of `excData` belonging to `(k, q)`
  have hchk := excCheck_true
  rw [excCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hcov, hall⟩ := hchk
  have hmem' : (k, q) ∈ excData.map (fun R => (R.k, R.q)) := by rw [hcov]; exact hmem
  obtain ⟨R, hRmem, hRkq⟩ := List.mem_map.mp hmem'
  have hk : R.k = k := congrArg Prod.fst hRkq
  have hq : R.q = q := congrArg Prod.snd hRkq
  rw [← hk, ← hq]
  -- unpack the checker
  have hrel := hall R hRmem
  rw [relOK] at hrel
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq] at hrel
  obtain ⟨⟨⟨⟨⟨hnd, hcols⟩, hvan⟩, hx₀mem⟩, hc₀⟩, hgt⟩ := hrel
  -- every member of the support is a key of `R.cs`
  have hkey : ∀ x ∈ (R.cs.map Prod.fst).toFinset, ∃ e ∈ R.cs, e.1 = x := by
    intro x hx
    simpa using List.mem_toFinset.mp hx
  -- the ℤ-valued sum over the support is the list sum the checker tests
  have hsum : ∀ i j : ℕ,
      (∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j)
        = (R.cs.map fun e => e.2 * colCZ R.k e.1 i j).sum := by
    intro i j
    rw [List.sum_toFinset _ hnd, List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro e he
    simp only [Function.comp_apply]
    rw [coef_of_mem hnd he]
  refine ⟨{ Cols := (R.cs.map Prod.fst).toFinset, c := fun x => ((R.coef x : ℤ) : ℚ)
            u := 0, v := 0, hu := by norm_num, hv := by norm_num
            x₀ := R.x₀, hx₀ := List.mem_toFinset.mpr hx₀mem
            hc₀ := Int.cast_ne_zero.mpr hc₀
            hr := ?_, ha := ?_, hb := ?_, hparX := ?_, hparY := ?_
            hvanish := ?_, hpos := ?_, huniq := ?_ }⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.1.1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.1.2
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).1.1.2
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have h := (hcols e he).1.2
    rw [cpar, Prod.mk.injEq] at h
    simpa using h.1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have h := (hcols e he).1.2
    rw [cpar, Prod.mk.injEq] at h
    simpa using h.2
  · intro i hi j hj
    have h1 : (R.cs.map fun e => e.2 * colCZ R.k e.1 i j).sum = 0 := hvan i hi j hj
    have h2 : (∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j) = 0 := by
      rw [hsum i j, h1]
    calc ∑ x ∈ (R.cs.map Prod.fst).toFinset, ((R.coef x : ℤ) : ℚ) * colCQ R.k x i j
        = ((∑ x ∈ (R.cs.map Prod.fst).toFinset, R.coef x * colCZ R.k x i j : ℤ) : ℚ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [colCQ_eq_colCZ]
          push_cast
          ring
      _ = 0 := by rw [h2]; exact Int.cast_zero
  · intro x hx _
    obtain ⟨e, he, rfl⟩ := hkey x hx
    exact (hcols e he).2
  · intro x hx hne hc
    obtain ⟨e, he, rfl⟩ := hkey x hx
    have hc' : e.2 ≠ 0 := by
      intro h
      exact hc (by rw [coef_of_mem hnd he, h]; exact Int.cast_zero)
    rcases hgt e he with (h | h) | h
    · exact absurd h hne
    · exact absurd h hc'
    · exact h

end JSP773.EqB
