import JSP773.EqBCol

/-!
# Appendix B §3: the pigeonhole lemma

**Leaf of this file.** `colRelRep_of_colFam` : a `ColFam k q p` (more columns of one reflection
parity class than the dimension `nrep k u * nrep k v` of that class, with positive and pairwise
distinct slacks) yields a `ColRelRep k q p` (an actual nontrivial relation at the representative
level pairs, with a unique least-slack nonzero coefficient).

Plan: plan_B §1.3, §2.4 (`exists_relation_of_card`).  Paper: B §3, first paragraph
("it suffices to exceed ⌊(k+1-u)/2⌋⌊(k+1-v)/2⌋").

Argument.
* Consider the linear map `Col → (Fin (nrep k u) × Fin (nrep k v) → ℚ)`,
  `x ↦ fun (i, j) => colCQ k x i j`, i.e. restrict each column to the *representative* level pairs
  (`i < nrep k u`, `j < nrep k v`).  The target has `Module.finrank ℚ = nrep k u * nrep k v`
  (`Module.finrank_pi`, `Fintype.card_prod`).
* If the restriction is injective on `Cols`, the image Finset has the same card, so
  `Module.exists_nontrivial_relation_of_finrank_lt_card` gives `f` with `∑ f e • e = 0` and some
  `f e ≠ 0`; pull `f` back along the restriction to get `c : Col → ℚ` supported on `Cols`.
* If it is not injective, two distinct columns `x ≠ y` of `Cols` restrict to the same vector; then
  `c = 1` at `x`, `c = -1` at `y`, `0` elsewhere, is already the required relation.
* In both cases the least-slack condition is free: `A.hinj` makes the slacks on `Cols` pairwise
  distinct, so the minimum of `dslack` over the (finite, nonempty) nonzero support is attained at a
  single column.  Take `x₀` to be the `Finset.min'` argument of
  `Cols.filter (fun x => c x ≠ 0)` under `dslack k q p`.

Hints.
* Do not try to prove the reflection statement here — only representative levels are needed, both
  by `DSec1.no_relation_peilin` (its `hrep`) and by `EqBRefl`.
* `Finset.exists_min_image` gives the minimiser; strictness then comes from `A.hinj` plus
  `lt_of_le_of_ne`.
* Estimated 250 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- A column restricted to the *representative* level pairs `Fin n × Fin m`. -/
private def colVec (k n m : ℕ) (x : Col) : Fin n × Fin m → ℚ :=
  fun ij => colCQ k x ij.1.val ij.2.val

private lemma finrank_colVec_target (n m : ℕ) :
    Module.finrank ℚ (Fin n × Fin m → ℚ) = n * m := by
  rw [Module.finrank_pi ℚ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Leaf (medium).** B §3 pigeonhole: a parity class with more columns than its dimension carries
a nontrivial relation whose least-slack nonzero term is unique. -/
theorem colRelRep_of_colFam {k q p : ℕ} (A : ColFam k q p) : Nonempty (ColRelRep k q p) := by
  classical
  -- More columns than the dimension of the reduced grid: the restriction cannot be independent.
  have hni : ¬ LinearIndependent ℚ
      (fun x : {x // x ∈ A.Cols} => colVec k (nrep k A.u) (nrep k A.v) x.val) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [finrank_colVec_target, Fintype.card_coe] at hcard
    exact absurd A.hcard (not_lt.2 hcard)
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hni
  -- pull the coefficients back to `Col`
  set c : Col → ℚ := fun x => if h : x ∈ A.Cols then g ⟨x, h⟩ else 0 with hc
  have hcval : ∀ x : {x // x ∈ A.Cols}, c x.val = g x := fun x => by
    simp only [hc, x.property, ↓reduceDIte]
  -- the relation at every representative level pair
  have hvan : ∀ i < nrep k A.u, ∀ j < nrep k A.v, ∑ x ∈ A.Cols, c x * colCQ k x i j = 0 := by
    intro i hi j hj
    have h0 := congrFun hg (⟨i, hi⟩, ⟨j, hj⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [← Finset.sum_coe_sort A.Cols (fun x => c x * colCQ k x i j)]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h0
    rw [hcval x]
    rfl
  -- the nonzero support is nonempty, so it has a least-slack element
  have hi₀' : c i₀.val ≠ 0 := by rw [hcval i₀]; exact hi₀
  have hTne : (A.Cols.filter (fun x => c x ≠ 0)).Nonempty :=
    ⟨i₀.val, Finset.mem_filter.2 ⟨i₀.property, hi₀'⟩⟩
  obtain ⟨x₀, hx₀T, hmin⟩ :=
    Finset.exists_min_image (A.Cols.filter (fun x => c x ≠ 0)) (dslack k q p) hTne
  obtain ⟨hx₀mem, hx₀ne⟩ := Finset.mem_filter.1 hx₀T
  exact ⟨{ Cols := A.Cols
           c := c
           u := A.u
           v := A.v
           hu := A.hu
           hv := A.hv
           hr := A.hr
           ha := A.ha
           hb := A.hb
           hparX := A.hparX
           hparY := A.hparY
           hvanish := hvan
           x₀ := x₀
           hx₀ := hx₀mem
           hc₀ := hx₀ne
           hpos := fun x hx _ => A.hpos x hx
           huniq := fun x hx hxne hcx =>
             lt_of_le_of_ne (hmin x (Finset.mem_filter.2 ⟨hx, hcx⟩))
               (fun heq => hxne (A.hinj x hx x₀ hx₀mem heq.symm)) }⟩

end JSP773.EqB
