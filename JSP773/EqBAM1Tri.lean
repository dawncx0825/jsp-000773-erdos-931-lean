import JSP773.EqBAM1Cfg

/-!
# Appendix A §3: the two triples (`k = ℓ = 3`)

At `k = ℓ = 3` the weighted count of A §4 is infeasible (the factor `k/(k-1) = 3/2` is too large),
and A §3 uses instead a *signed* pointwise inequality.  With `I_i = 2/w_i = dP 3 i` both lists are
`(2,-1,2)`, and at a point over `(i,j)` with local degree `q` one has `h = dP 3 j / (q · dP 3 i)`
and

  `2q - 2q/I_j + (2/I_i)(2h - 3h²) + 2·[h = 1] ≥ 2` if `I_i = 2`, `≥ 7` if `I_i = -1`.

Summing over the marked set: the first two terms combine into the single positive `g`-weight
`ψ = (1,4,1)` (the split of A §3 into `Σ 2q < 6n` and `Σ 2q/I_j = 0` is **not** available, because
the summation runs over `E = marks f k`, which misses the unmatched point `t₀`, and `I_1 = -1`
leaves the sign of the missing term undetermined); the third term aggregates by `f`-levels into
`2 Σ w_i M₁(i) - 3 Σ w_i M₂(i)` with `w = (1,-2,1)` the second-difference operator, hence is `≤ 0`
by affineness of `M₁` and convexity of `M₂`; the fourth is at most `2m`.  This gives
`11 m < 6 n + 2 m`, i.e. `3m < 2n`, against `2n = 3m`.
-/

noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

/-! ### The four pointwise inequalities of A §3 -/

/-- A §3, first inequality: `q + 2/q - 3/q² + 2·[q=1] ≥ 2`. -/
private lemma tri_A {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (2 * (q : ℚ)) = 2) :
    (2 : ℚ) ≤ (q : ℚ) + (2 * h - 3 * h ^ 2) + (if h = 1 then 2 else 0) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  rcases le_or_gt q 2 with hle | hgt
  · interval_cases q
    · have : h = 1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = 1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
    have hpos : 0 < h := by nlinarith [hh, hQ0]
    have hub : 3 * h ≤ 1 := by nlinarith [hh, hQ3, hpos]
    have hind : (0 : ℚ) ≤ (if h = 1 then 2 else 0) := by split_ifs <;> norm_num
    nlinarith [hpos, hub, hQ3, hind]

/-- A §3, second inequality: `4q - 1/q - 3/(4q²) ≥ 2`. -/
private lemma tri_B {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (2 * (q : ℚ)) = -1) :
    (2 : ℚ) ≤ 4 * (q : ℚ) + (2 * h - 3 * h ^ 2) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  have hneg : h < 0 := by nlinarith [hh, hQ0]
  have hlb : -1 ≤ 2 * h := by nlinarith [hh, hQ, hneg]
  nlinarith [hlb, hneg, hQ]

/-- A §3, third inequality: `q + 8/q + 24/q² ≥ 7`. -/
private lemma tri_C {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (-1 * (q : ℚ)) = 2) :
    (7 : ℚ) ≤ (q : ℚ) + (-2) * (2 * h - 3 * h ^ 2) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  rcases le_or_gt q 6 with hle | hgt
  · interval_cases q
    · have : h = -2 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -2 / 3 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -2 / 5 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = -1 / 3 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ7 : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hneg : h < 0 := by nlinarith [hh, hQ0]
    nlinarith [hQ7, hneg, sq_nonneg h]

/-- A §3, fourth inequality: `4q - 4/q + 6/q² + 2·[q=1] ≥ 7`. -/
private lemma tri_D {h : ℚ} {q : ℕ} (hq : 1 ≤ q) (hh : h * (-1 * (q : ℚ)) = -1) :
    (7 : ℚ) ≤ 4 * (q : ℚ) + (-2) * (2 * h - 3 * h ^ 2) + (if h = 1 then 2 else 0) := by
  have hQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hQ0 : (0 : ℚ) < (q : ℚ) := by linarith
  rcases le_or_gt q 2 with hle | hgt
  · interval_cases q
    · have : h = 1 := by push_cast at hh; linarith
      rw [this]; norm_num
    · have : h = 1 / 2 := by push_cast at hh; linarith
      rw [this]; norm_num
  · have hQ3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hgt
    have hpos : 0 < h := by nlinarith [hh, hQ0]
    have hub : 3 * h ≤ 1 := by nlinarith [hh, hQ3, hpos]
    have hind : (0 : ℚ) ≤ (if h = 1 then 2 else 0) := by split_ifs <;> norm_num
    nlinarith [hpos, hub, hQ3, hind, sq_nonneg h]

/-! ### The values of `dP 3`, and the weights -/

private lemma dP3_zero : (Strict.dP 3 0 : ℚ) = 2 := by
  have he : (Finset.range 3).erase 0 = ({1, 2} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

private lemma dP3_one : (Strict.dP 3 1 : ℚ) = -1 := by
  have he : (Finset.range 3).erase 1 = ({0, 2} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

private lemma dP3_two : (Strict.dP 3 2 : ℚ) = 2 := by
  have he : (Finset.range 3).erase 2 = ({0, 1} : Finset ℕ) := by decide
  rw [Strict.dP, he]
  norm_num

/-- `ψ = 2 - z_j`, the merged `g`-side weight of A §3; all three values are positive. -/
private def psi3 : ℕ → ℚ := fun b => if b = 1 then 4 else 1

/-- `2/I_i = w_i`, the second-difference operator. -/
private def cf3 : ℕ → ℚ := fun a => if a = 1 then -2 else 1

/-- The right-hand sides of A §3. -/
private def Rv3 : ℕ → ℚ := fun a => if a = 1 then 7 else 2

private lemma psi3_0 : psi3 0 = 1 := rfl
private lemma psi3_1 : psi3 1 = 4 := rfl
private lemma psi3_2 : psi3 2 = 1 := rfl
private lemma cf3_0 : cf3 0 = 1 := rfl
private lemma cf3_1 : cf3 1 = -2 := rfl
private lemma cf3_2 : cf3 2 = 1 := rfl
private lemma Rv3_0 : Rv3 0 = 2 := rfl
private lemma Rv3_1 : Rv3 1 = 7 := rfl
private lemma Rv3_2 : Rv3 2 = 2 := rfl

private lemma psi3_pos : ∀ b < 3, 0 < psi3 b := by
  intro b hb
  interval_cases b
  · rw [psi3_0]; norm_num
  · rw [psi3_1]; norm_num
  · rw [psi3_2]; norm_num

/-! ### The summation -/

variable {ι : Type*} {m n : ℕ}

private lemma sum_fib (C : Cfg ι 3 m n) (φ : ι → ℚ) :
    ∑ t ∈ C.E, φ t = ∑ a ∈ range 3, ∑ t ∈ C.E.filter (fun t => C.idx t = a), φ t :=
  (Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (C.hidx t ht)) φ).symm

private lemma sum_const_levels (C : Cfg ι 3 m n) (v : ℕ → ℚ) :
    ∑ t ∈ C.E, v (C.idx t) = ∑ a ∈ range 3, (m : ℚ) * v a := by
  rw [sum_fib C (fun t => v (C.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      : ∀ t ∈ C.E.filter (fun t => C.idx t = a), v (C.idx t) = v a),
    Finset.sum_const, C.hlevel a (mem_range.mp ha), nsmul_eq_mul]

/-- **Appendix A §3**: the extremal configuration is impossible for `k = ℓ = 3`. -/
theorem false_three (C : Cfg ι 3 m n) : False := by
  classical
  set S1 : ℕ → ℚ := fun a => ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t with hS1def
  set S2 : ℕ → ℚ := fun a => ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t ^ 2 with hS2def
  -- the pointwise inequality of A §3
  have hpt : ∀ t ∈ C.E, Rv3 (C.idx t) ≤ psi3 (C.jdx t) * (C.qq t : ℚ)
      + cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2) + (if C.r t = 1 then 2 else 0) := by
    intro t ht
    have hi := C.hidx t ht
    have hj := C.hjdx t ht
    have hq := C.hq t ht
    have hr := C.hr t ht
    have hind : (0 : ℚ) ≤ (if C.r t = 1 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
    have hi2 : C.idx t = 0 ∨ C.idx t = 1 ∨ C.idx t = 2 := by omega
    have hj2 : C.jdx t = 0 ∨ C.jdx t = 1 ∨ C.jdx t = 2 := by omega
    rcases hi2 with hi' | hi' | hi' <;> rcases hj2 with hj' | hj' | hj' <;>
      rw [hi', hj'] at hr <;> rw [hi', hj'] <;>
      simp only [psi3_0, psi3_1, psi3_2, cf3_0, cf3_1, cf3_2, Rv3_0, Rv3_1, Rv3_2] <;>
      simp only [dP3_zero, dP3_one, dP3_two] at hr <;> norm_num
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_C hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_D hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_C hq (by linarith [hr] : C.r t * (-1 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : C.r t * (2 * (C.qq t : ℚ)) = 2), hind]
  -- sum the pointwise inequality
  have hsum : ∑ t ∈ C.E, Rv3 (C.idx t)
      ≤ ∑ t ∈ C.E, (psi3 (C.jdx t) * (C.qq t : ℚ))
        + ∑ t ∈ C.E, cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2)
        + ∑ t ∈ C.E, (if C.r t = 1 then (2 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  -- the four aggregated sums
  have hL : ∑ t ∈ C.E, Rv3 (C.idx t) = 11 * (m : ℚ) := by
    rw [sum_const_levels C Rv3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Rv3_0, Rv3_1, Rv3_2]
    ring
  have hG : ∑ t ∈ C.E, (psi3 (C.jdx t) * (C.qq t : ℚ)) < 6 * (n : ℚ) := by
    have h := C.hglt psi3 psi3_pos
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [psi3_0, psi3_1, psi3_2] at h
    linarith [h]
  have hM : ∑ t ∈ C.E, cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2)
      = ∑ a ∈ range 3, cf3 a * (2 * S1 a - 3 * S2 a) := by
    simp only [hS1def, hS2def]
    rw [sum_fib C _]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hc : ∀ t ∈ C.E.filter (fun t => C.idx t = a),
        cf3 (C.idx t) * (2 * C.r t - 3 * C.r t ^ 2) = cf3 a * (2 * C.r t - 3 * C.r t ^ 2) :=
      fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hI : ∑ t ∈ C.E, (if C.r t = 1 then (2 : ℚ) else 0) ≤ 2 * (m : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((C.E.filter fun t => C.r t = 1).card : ℚ) ≤ (m : ℚ) := by exact_mod_cast C.hone
    linarith [this]
  -- `M₁` affine and `M₂` convex make the middle sum nonpositive
  have haff2 : S1 0 - 2 * S1 1 + S1 2 = 0 := by
    have h2 := C.haff 2 (by norm_num)
    simp only [hS1def]
    push_cast at h2 ⊢
    linarith [h2]
  have hconv1 : 2 * S2 1 ≤ S2 0 + S2 2 := by
    have h1 := C.hconv 1 (by norm_num)
    simp only [hS2def]
    norm_num at h1 ⊢
    linarith [h1]
  have hMid : ∑ a ∈ range 3, cf3 a * (2 * S1 a - 3 * S2 a) ≤ 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cf3_0, cf3_1, cf3_2]
    linarith [haff2, hconv1]
  -- the degree relation
  have hdegQ : 2 * (n : ℚ) = 3 * (m : ℚ) := by
    have h := C.hdeg
    norm_num at h
    exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) h
  rw [hL, hM] at hsum
  linarith [hsum, hG, hMid, hI, hdegQ]

end Cfg

end JSP773.EqBA1
