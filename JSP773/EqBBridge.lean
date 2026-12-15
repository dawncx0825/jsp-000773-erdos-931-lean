import JSP773.EqBTerm
import JSP773.EqBMile
import JSP773.DGrid

/-!
# Bridges: from `OnePoleData` / `TwoPoleData` to Appendix B's coordinates

**Leaves of this file** (a small tight group of translations; no mathematics beyond bookkeeping).

Plan: plan_B §1.0 ("与冻结结构的换算"), §2.1, task **B14**.  Interface: `INTERFACE-BC.md` §2, §4.

The frozen data use the grid `{-1, …, -k}` for the values of `F`; Appendix B uses the centred,
doubled grid `V = {2i - (k-1) : i < k}`.  The change of coordinate is `f = 2F + (k+1)`:
`F = -(k - i)` becomes `2i - (k-1) = v_i`, for `i < k`.  Hence:

* one pole: `cenP k F = 2F + (k+1)`, a polynomial of the same degree, whose marked set is the zero
  set of `numPoly k 0 0 F = ∏_{i=1}^k (F + i)`, i.e. `Strict.marks (-(F + 1)) k`
  (`OnePoleEqual.numPoly_zero_iff`, `OnePoleStrict.OnePoleData.symm_card`);
* two poles: `cenL k m F = 2F + (k+1) X^m` and the coordinate `lauF (cenL k m F) m`, whose marked
  points in `𝕜 ∖ {0}` are the zeros of `∏_{i=1}^k (F(τ) + i τ^m)` — the matching condition of
  `TwoPoleData` verbatim.

`exists_lone` turns the frozen `matching` field (a set of `ncard ≤ 1`) into the `tstar` of
`DSec1.no_relation_peilin` resp. the `δ` of `Theorem X`.

**Hints.**
* `marksP_cenP`: both sides say `∃ i < k, (cenP k F).eval τ = v_i`, resp.
  `∃ i' < k, (-(F+1)).eval τ = i'`; the bijection is `i ↦ k - 1 - i` (from
  `2F + (k+1) = 2i - (k-1)` one gets `F = i - k`, i.e. `-(F+1) = k - 1 - i`).  Use
  `DSec1.mem_marksP` and `Strict.mem_marks` (both need `1 ≤ natDegree`).
* `isMark_lauF`: `ord_τ (lauF (cenL k m F) m - C v_i) > 0` iff the numerator
  `cenL k m F - v_i X^m = 2(F + (k - i) X^m)` vanishes at `τ ≠ 0`, iff `F(τ) + (k-i) τ^m = 0`;
  as `i` runs over `[0, k)`, `k - i` runs over `[1, k]`, which is the index set of the product.
  Use `RF.ordAt_div_poly`, `Polynomial.rootMultiplicity_pos` and `Finset.prod_eq_zero_iff`.
* `exists_lone`: `Finset.card_le_one.mp D.symm_card`.
* Estimated 350 lines in total.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- The centred one-pole coordinate `f = 2F + (k+1)`. -/
def cenP (𝕜 : Type*) [Field 𝕜] (k : ℕ) (F : 𝕜[X]) : 𝕜[X] := C 2 * F + C ((k : 𝕜) + 1)

/-- The centred two-pole numerator: `f = (2F + (k+1) t^m) / t^m`. -/
def cenL (𝕜 : Type*) [Field 𝕜] (k m : ℕ) (F : 𝕜[X]) : 𝕜[X] :=
  C 2 * F + C ((k : 𝕜) + 1) * X ^ m

section generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

/-- **Leaf (easy).** Centring does not change the degree. -/
lemma natDegree_cenP {k : ℕ} {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) :
    (cenP 𝕜 k F).natDegree = F.natDegree := by
  rw [cenP, natDegree_add_C, natDegree_C_mul (two_ne_zero)]

/-- **Leaf (easy).** The marked set of the centred coordinate is the frozen marked set. -/
lemma marksP_cenP {k : ℕ} (hk : 1 ≤ k) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) :
    DSec1.marksP (DSec1.pg (k - 1)) (cenP 𝕜 k F) k = Strict.marks (-(F + C 1)) k := by
  have hf : 1 ≤ (cenP 𝕜 k F).natDegree := by rw [natDegree_cenP hF]; exact hF
  have hg : 1 ≤ (-(F + C 1)).natDegree := by rw [natDegree_neg, natDegree_add_C]; exact hF
  have hc1 : ((k - 1 : ℕ) : 𝕜) = (k : 𝕜) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  ext τ
  rw [DSec1.mem_marksP hf, Strict.mem_marks hg]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨k - 1 - i, by omega, ?_⟩
    have hc2 : ((k - 1 - i : ℕ) : 𝕜) = (k : 𝕜) - 1 - (i : 𝕜) := by
      rw [Nat.cast_sub (by omega : i ≤ k - 1), hc1]
    simp only [cenP, eval_add, eval_mul, eval_C, DSec1.pg, hc1] at h
    simp only [eval_neg, eval_add, eval_C, hc2]
    linear_combination -h / 2
  · rintro ⟨j, hj, h⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hc2 : ((k - 1 - j : ℕ) : 𝕜) = (k : 𝕜) - 1 - (j : 𝕜) := by
      rw [Nat.cast_sub (by omega : j ≤ k - 1), hc1]
    simp only [eval_neg, eval_add, eval_C] at h
    simp only [cenP, eval_add, eval_mul, eval_C, DSec1.pg, hc1, hc2]
    linear_combination -2 * h

/-- **Leaf (easy).** `IsMark` for a polynomial coordinate is membership in `marksP`. -/
lemma isMark_polyF {k : ℕ} (hk : 1 ≤ k) {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMark k (polyF (cenP 𝕜 k F)) τ ↔ τ ∈ DSec1.marksP (DSec1.pg (k - 1)) (cenP 𝕜 k F) k := by
  have hf : 1 ≤ (cenP 𝕜 k F).natDegree := by rw [natDegree_cenP hF]; exact hF
  rw [DSec1.mem_marksP hf]
  simp only [IsMark]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have hne : cenP 𝕜 k F ≠ C (gv 𝕜 k i) := by
    intro h
    rw [h, natDegree_C] at hf
    omega
  rw [RF.ordAt_ofPoly_sub_C_pos hne, gv_pg hk i]

/-- Private helper: subtracting a constant from a Laurent coordinate keeps the denominator. -/
private lemma lauF_sub_C (p : 𝕜[X]) (m : ℕ) (c : 𝕜) :
    lauF p m - RatFunc.C c = RF.ofPoly (p - C c * X ^ m) / RF.ofPoly (X ^ m : 𝕜[X]) := by
  have hq0 : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)
  have h1 : (RF.ofPoly (p - C c * X ^ m) : RatFunc 𝕜)
      = RF.ofPoly p - RatFunc.C c * RF.ofPoly (X ^ m : 𝕜[X]) := by
    show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
    rw [map_sub, map_mul, RatFunc.algebraMap_C]
  rw [h1, sub_div, mul_div_assoc, div_self hq0, mul_one]

/-- **Leaf (easy).** The centred Laurent numerator is nonzero at the pole and has the same
degree. -/
lemma cenL_facts {k m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) :
    (cenL 𝕜 k m F).eval 0 ≠ 0 ∧ (cenL 𝕜 k m F).natDegree = 2 * m := by
  have hm0 : m ≠ 0 := by omega
  have h2 : (C (2 : 𝕜) * F).natDegree = 2 * m := by
    rw [natDegree_C_mul (two_ne_zero), hdF]
  have h1 : (C ((k : 𝕜) + 1) * X ^ m).natDegree ≤ m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    simp
  refine ⟨?_, ?_⟩
  · simp only [cenL, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow hm0, mul_zero,
      add_zero]
    exact mul_ne_zero two_ne_zero hF0
  · rw [cenL, natDegree_add_eq_left_of_natDegree_lt (by omega), h2]

/-- **Leaf (medium).** Away from the pole, `IsMark` for the centred Laurent coordinate is exactly
the vanishing of the product in the frozen `matching` field. -/
lemma isMark_lauF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMark k (lauF (cenL 𝕜 k m F) m) τ ↔
      (∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hXmτ : (X ^ m : 𝕜[X]).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ, hm0])
  have key : ∀ i : ℕ, i < k →
      (0 < RF.ordAt τ (lauF (cenL 𝕜 k m F) m - RatFunc.C (gv 𝕜 k i)) ↔
        F.eval τ + ((k - i : ℕ) : 𝕜) * τ ^ m = 0) := by
    intro i hi
    have hcast : ((k - i : ℕ) : 𝕜) = (k : 𝕜) - (i : 𝕜) := by rw [Nat.cast_sub (by omega)]
    have hev : ∀ σ : 𝕜, (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).eval σ
        = 2 * (F.eval σ + ((k - i : ℕ) : 𝕜) * σ ^ m) := by
      intro σ
      simp only [cenL, gv, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, hcast]
      ring
    have hN0 : cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m ≠ 0 := by
      intro h
      apply hF0
      have h0 := hev 0
      rw [h, eval_zero, zero_pow hm0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left two_ne_zero
    rw [lauF_sub_C, RF.ordAt_div_poly τ hN0 hXm, hXmτ, Nat.cast_zero, sub_zero]
    constructor
    · intro hpos
      have hrm : 0 < (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).rootMultiplicity τ := by
        exact_mod_cast hpos
      have hroot := (rootMultiplicity_pos hN0).mp hrm
      rw [IsRoot, hev τ] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left two_ne_zero
    · intro hz
      have hroot : (cenL 𝕜 k m F - C (gv 𝕜 k i) * X ^ m).IsRoot τ := by
        rw [IsRoot, hev τ, hz, mul_zero]
      exact_mod_cast (rootMultiplicity_pos hN0).mpr hroot
  simp only [IsMark]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, hord⟩
    exact ⟨k - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (key i hi).mp hord⟩
  · rintro ⟨j, hj, hz⟩
    rw [Finset.mem_Icc] at hj
    refine ⟨k - j, by omega, (key (k - j) (by omega)).mpr ?_⟩
    rw [show k - (k - j) = j by omega]
    exact hz

end generic

section frozen

open OAI.NumberTheory.Vojta.Unbounded.Four

attribute [local instance] Classical.decEq

/-- **Leaf (easy).** The frozen `matching` field produces the single admissible unmatched point. -/
lemma exists_lone {k : ℕ} (D : OnePoleData k k) :
    ∃ tstar : K, ∀ τ : K,
      (τ ∈ Strict.marks (-(D.F + C 1)) k ∧ τ ∉ Strict.marks (-(D.G + C 1)) k) ∨
        (τ ∈ Strict.marks (-(D.G + C 1)) k ∧ τ ∉ Strict.marks (-(D.F + C 1)) k) → τ = tstar := by
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp D.symm_card
  refine ⟨x, fun τ hτ => ?_⟩
  have hmem : τ ∈ (Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) k) ∪
      (Strict.marks (-(D.G + C 1)) k \ Strict.marks (-(D.F + C 1)) k) := by
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact hτ
  simpa using hx hmem

/-- **Leaf (easy).** `1 ≤ deg F < deg G` for one-pole data with `k = ℓ ≥ 3`: `deg_le` and
`OnePoleData.not_equal_degree`. -/
lemma onePole_degrees {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    1 ≤ D.F.natDegree ∧ D.F.natDegree < D.G.natDegree :=
  ⟨D.degF_pos, lt_of_le_of_ne D.deg_le fun h => D.not_equal_degree hk le_rfl h⟩

/-- **Leaf (easy).** `1 ≤ m < n` for two-pole data with `k = ℓ ≥ 3`: `m_pos`, `m_le` and
`TwoPoleData.not_equal_degree`. -/
lemma twoPole_orders {k : ℕ} (hk : 3 ≤ k) (D : TwoPoleData k k) : 1 ≤ D.m ∧ D.m < D.n :=
  ⟨D.m_pos, lt_of_le_of_ne D.m_le fun h => D.not_equal_degree hk le_rfl h⟩

end frozen

end JSP773.EqB
