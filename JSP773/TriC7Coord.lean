import JSP773.TriC7Mark

/-!
# Appendix C (k = ℓ = 3): the coordinate translation `f = F + 2` (plan_C §1.1)

The frozen data use the grid `{−1, …, −k}` for the values of `F`; Appendix C uses the centred grid
`S = {−1, 0, 1}`.  For `k = 3` the change of coordinate is `f = F + 2`:
`F ∈ {−1, −2, −3}` becomes `f ∈ {1, 0, −1}` (plan_C §1.8 item 6 notes that this differs from the
main text's `f = 2F + k + 1`, harmlessly — for `k = 3` the two grids are `{−1,0,1}` and `{−2,0,2}`
and only the first is the one the three certificates were generated against).

* `triP F = F + 2` — the one-pole coordinate, a polynomial;
* `triL m F = (F + 2 t^m) / t^m` — the two-pole (Laurent) coordinate.

For each: the marked points in the sense of `JSP773.TriC2.IsMarkC` (`f(f² − 1)` vanishing) are
exactly the zeros of `∏_{i=1}^{3} (F + i)` resp. `∏_{i=1}^{3} (F + i t^m)`, which is the frozen
`matching` field verbatim, and the orders at infinity (and, for `triL`, at `0`) are the pole orders
`m`, `n` the exclusion theorems ask for.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC7

open Polynomial JSP773.TriC0 JSP773.TriC2

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **The one-pole coordinate of Appendix C**: `f = F + 2`. -/
def triP (F : 𝕜[X]) : RatFunc 𝕜 := RF.ofPoly (F + C 2)

/-- **The two-pole coordinate of Appendix C**: `f = F/t^m + 2`. -/
def triL (m : ℕ) (F : 𝕜[X]) : RatFunc 𝕜 :=
  RF.ofPoly (F + C 2 * X ^ m) / RF.ofPoly (X ^ m : 𝕜[X])

/-! ## The grid product -/

/-- `(y + 2)((y + 2)² − 1) = ∏_{i=1}^{3} (y + i)`: the translated grid. -/
private lemma prod3' (y : 𝕜) :
    (y + 2) * ((y + 2) ^ 2 - 1) = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (y + (i : 𝕜)) := by
  have h : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

private lemma prod3L (y z : 𝕜) :
    (y + 2 * z) * ((y + 2 * z) ^ 2 - z ^ 2) = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (y + (i : 𝕜) * z) := by
  have h : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  push_cast
  ring

/-! ## Membership in a marked set as a vanishing order -/

/-- `0 < ord_τ (ofPoly Q)` is the vanishing of `Q` at `τ`. -/
private lemma ordAt_ofPoly_pos {Q : 𝕜[X]} (hQ : Q ≠ 0) (τ : 𝕜) :
    0 < RF.ordAt τ (RF.ofPoly Q) ↔ Q.eval τ = 0 := by
  rw [RF.ordAt_ofPoly τ hQ]
  constructor
  · intro h
    have h1 : 0 < Q.rootMultiplicity τ := by exact_mod_cast h
    exact (rootMultiplicity_pos hQ).1 h1
  · intro h
    exact_mod_cast (rootMultiplicity_pos hQ).2 h

/-! ## The one-pole coordinate -/

private lemma add_C_ne_zero {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (a : 𝕜) : F + C a ≠ 0 := by
  intro hc
  have h := natDegree_add_C (p := F) (a := a)
  rw [hc, natDegree_zero] at h
  omega

/-- **Leaf.** `triP` is a polynomial, hence regular everywhere. -/
lemma triP_reg (F : 𝕜[X]) (τ : 𝕜) : RF.OrdGE τ 0 (triP F) := RF.OrdGE.ofPoly τ _

/-- **Leaf.** `ord_∞ (F + 2) = −deg F`. -/
lemma ordInf_triP (F : 𝕜[X]) : RF.ordInf (triP F) = -(F.natDegree : ℤ) := by
  rw [triP, RF.ordInf_ofPoly, natDegree_add_C]

/-- **The marked points of `f = F + 2`** are the zeros of `∏_{i=1}^{3} (F + i)`. -/
lemma isMarkC_triP {F : 𝕜[X]} (hF : 1 ≤ F.natDegree) (τ : 𝕜) :
    IsMarkC (triP F) τ ↔ (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜))) = 0 := by
  set P : 𝕜[X] := F + C 2 with hP
  have hP0 : P ≠ 0 := add_C_ne_zero hF 2
  have hPm : P ^ 2 - 1 ≠ 0 := by
    intro hc
    have h2 : P ^ 2 = 1 := by linear_combination hc
    have h3 : (P ^ 2).natDegree = 0 := by rw [h2, natDegree_one]
    rw [natDegree_pow, hP, natDegree_add_C] at h3
    omega
  have hmap : triP F * ((triP F) ^ 2 - 1) = RF.ofPoly (P * (P ^ 2 - 1)) := by
    rw [triP, ← hP]
    show _ = algebraMap 𝕜[X] (RatFunc 𝕜) _
    rw [map_mul, map_sub, map_pow, map_one]
  have hev : (P * (P ^ 2 - 1)).eval τ = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜)) := by
    rw [← prod3', hP]
    simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_add, eval_C]
  rw [IsMarkC, hmap, ordAt_ofPoly_pos (mul_ne_zero hP0 hPm) τ, hev]

/-! ## The two-pole coordinate -/

private lemma lauN_ne_zero {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) (a : 𝕜) :
    F + C a * X ^ m ≠ 0 := by
  intro hc
  refine hF0 ?_
  have h := congrArg (fun p => Polynomial.eval 0 p) hc
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at h
  exact h

private lemma ofPoly_Xpow_ne_zero (m : ℕ) : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (pow_ne_zero m X_ne_zero)

private lemma rm_Xpow_ne {m : ℕ} (hm : 1 ≤ m) {τ : 𝕜} (hτ : τ ≠ 0) :
    (X ^ m : 𝕜[X]).rootMultiplicity τ = 0 :=
  rootMultiplicity_eq_zero (by simp [IsRoot, hτ, (by omega : m ≠ 0)])

private lemma rm_Xpow_zero (m : ℕ) : (X ^ m : 𝕜[X]).rootMultiplicity (0 : 𝕜) = m := by
  rw [show (X : 𝕜[X]) ^ m = (X - C (0 : 𝕜)) ^ m from by rw [map_zero, sub_zero],
    rootMultiplicity_X_sub_C_pow]

/-- **Leaf.** Away from the pole `t = 0` the Laurent coordinate is regular. -/
lemma triL_reg {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    RF.OrdGE τ 0 (triL m F) := by
  refine Or.inr ?_
  rw [triL, RF.ordAt_div_poly τ (lauN_ne_zero hm hF0 2) (pow_ne_zero m X_ne_zero),
    rm_Xpow_ne hm hτ]
  simp

/-- **Leaf.** The pole at `t = 0` has order exactly `m`. -/
lemma ordAt_triL_zero {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) :
    RF.ordAt 0 (triL m F) = -(m : ℤ) := by
  have hN : (F + C 2 * X ^ m).eval (0 : 𝕜) ≠ 0 := by
    simpa [zero_pow (by omega : m ≠ 0)] using hF0
  rw [triL, RF.ordAt_div_poly 0 (lauN_ne_zero hm hF0 2) (pow_ne_zero m X_ne_zero),
    rm_Xpow_zero, rootMultiplicity_eq_zero (by rwa [IsRoot])]
  simp

/-- **Leaf.** The pole at `∞` has order exactly `m` when `deg F = 2m`. -/
lemma ordInf_triL {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hdF : F.natDegree = 2 * m) :
    RF.ordInf (triL m F) = -(m : ℤ) := by
  have hdeg : (F + C 2 * X ^ m : 𝕜[X]).natDegree = 2 * m := by
    have h1 : (C (2 : 𝕜) * X ^ m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq (natDegree_X_pow m))
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hdF]
  have hF : F + C 2 * X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    rw [hc, natDegree_zero] at hdeg
    omega
  rw [triL, RF.ordInf_div_poly hF (pow_ne_zero m X_ne_zero), natDegree_X_pow, hdeg]
  push_cast
  ring

/-- **The marked points of `f = F/t^m + 2`** away from the pole are the zeros of
`∏_{i=1}^{3} (F + i t^m)` — the frozen `matching` field of `TwoPoleData` verbatim. -/
lemma isMarkC_triL {m : ℕ} (hm : 1 ≤ m) {F : 𝕜[X]} (hF0 : F.eval 0 ≠ 0) {τ : 𝕜} (hτ : τ ≠ 0) :
    IsMarkC (triL m F) τ ↔ (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 := by
  set N : 𝕜[X] := F + C 2 * X ^ m with hN
  have hXm : (X ^ m : 𝕜[X]) ≠ 0 := pow_ne_zero m X_ne_zero
  have hN0 : N ≠ 0 := lauN_ne_zero hm hF0 2
  have hNm : N - X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    refine hF0 ?_
    have h := congrArg (Polynomial.eval (0 : 𝕜)) hc
    simpa [hN, zero_pow (by omega : m ≠ 0)] using h
  have hNp : N + X ^ m ≠ (0 : 𝕜[X]) := by
    intro hc
    refine hF0 ?_
    have h := congrArg (Polynomial.eval (0 : 𝕜)) hc
    simpa [hN, zero_pow (by omega : m ≠ 0)] using h
  have hsq : N ^ 2 - (X ^ m) ^ 2 ≠ (0 : 𝕜[X]) := by
    rw [show N ^ 2 - (X ^ m : 𝕜[X]) ^ 2 = (N - X ^ m) * (N + X ^ m) from by ring]
    exact mul_ne_zero hNm hNp
  have hQ : N * (N ^ 2 - (X ^ m) ^ 2) ≠ (0 : 𝕜[X]) := mul_ne_zero hN0 hsq
  have hD : ((X ^ m : 𝕜[X]) ^ 3) ≠ 0 := pow_ne_zero 3 hXm
  have key : triL m F * ((triL m F) ^ 2 - 1)
      = RF.ofPoly (N * (N ^ 2 - (X ^ m) ^ 2)) / RF.ofPoly ((X ^ m : 𝕜[X]) ^ 3) := by
    have e1 : (RF.ofPoly (N * (N ^ 2 - (X ^ m) ^ 2)) : RatFunc 𝕜)
        = RF.ofPoly N * ((RF.ofPoly N) ^ 2 - (RF.ofPoly (X ^ m : 𝕜[X])) ^ 2) := by
      show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
      rw [map_mul, map_sub, map_pow, map_pow]
    have e2 : (RF.ofPoly ((X ^ m : 𝕜[X]) ^ 3) : RatFunc 𝕜) = (RF.ofPoly (X ^ m : 𝕜[X])) ^ 3 := by
      show algebraMap 𝕜[X] (RatFunc 𝕜) _ = _
      rw [map_pow]
    have hvne : (RF.ofPoly (X ^ m : 𝕜[X]) : RatFunc 𝕜) ≠ 0 := ofPoly_Xpow_ne_zero m
    rw [triL, ← hN, e1, e2]
    field_simp
  have hev : (N * (N ^ 2 - (X ^ m) ^ 2)).eval τ
      = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : 𝕜) * τ ^ m) := by
    rw [← prod3L, hN]
    simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_C, eval_X]
  have hrm : ((X ^ m : 𝕜[X]) ^ 3).rootMultiplicity τ = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, hτ, (by omega : m ≠ 0)])
  rw [IsMarkC, key, RF.ordAt_div_poly τ hQ hD, hrm, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    have h1 : 0 < (N * (N ^ 2 - (X ^ m) ^ 2)).rootMultiplicity τ := by exact_mod_cast h
    have h2 := (rootMultiplicity_pos hQ).1 h1
    rw [IsRoot, hev] at h2
    exact h2
  · intro h
    have h2 : (N * (N ^ 2 - (X ^ m) ^ 2)).IsRoot τ := by rw [IsRoot, hev]; exact h
    exact_mod_cast (rootMultiplicity_pos hQ).2 h2

end JSP773.TriC7

end
