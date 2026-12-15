import JSP773.EqBAM2Core
import JSP773.EqBAM2Uni
import JSP773.Cert.EqBAM1Data

/-!
# Appendix A §§3–4 for the two-pole equal-length branch (`k = ℓ`, `κ > 0`)

`JSP773/EqBAM2Core.lean` provides `Sys.false_of_weights`: Appendix A §4's weighted count for
`k = ℓ` with the strictness taken from `κ > 0` on the `f`-side instead of a deficient `g`-level.
What it does **not** provide is

* the weight data `A B R D` for each `k ≥ 4` (the same data as `EqBA1.Cfg.false_of_weights`
  consumes), and
* any branch for `k = ℓ = 3`, where Appendix A §4's weighted count is infeasible (see the header of
  `JSP773/EqBAM1Tri.lean`: the factor `k/(k-1) = 3/2` is too large) and Appendix A §3's *signed*
  pointwise inequality is used instead.  `Sys.toCfg` cannot be used for it, because it needs
  `κ = 0` **and** a deficient `g`-level, and the two-pole configuration has neither.

This file supplies both and exports one statement,

  `Sys.false_equal (T : Tr S κ) (hκ : 0 < κ) : False`  for  `S : Sys ι k k M N`,

split as `k = 3` (A §3) / `4 ≤ k ≤ 12` (A §4's table) / `k ≥ 13` (A §4's uniform weights).

## What is copied, and from where

Per the task's instruction ("if the row data you need is `private` there, do NOT edit those files:
define your own copy in your own file or re-derive it"):

* `tri_A`–`tri_D` and `dP3_zero`/`dP3_one`/`dP3_two` are **copies** of the private lemmas of
  `JSP773/EqBAM1Tri.lean`; `psi3`, `cf3`, `Rv3` are copies of its private weight rows.
* `chkAll_spec`, `chkTail_spec`, `one_of_chk` are **copies** of the private certificate-reading
  lemmas of `JSP773/EqBAM1Tab.lean`.  The *data* needs no copy: `JSP773/Cert/EqBAM1Data.lean`
  (`Tab.W4 … Tab.D12`, `Tab.chk4 … Tab.tail12`) is public.
* The `k ≥ 13` weight system lives in `JSP773/EqBAM2Uni.lean`, a verbatim copy of the private part
  of `JSP773/EqBAM1Uni.lean`.
* `sum_levels'`, `sum_weight_g_le`, `sum_cf` are the `Sys` analogues of private helpers of
  `EqBAM2Core.lean` / `EqBAM1Tri.lean` (`sum_weight_g_le` is the **non-strict** `g`-count: for two
  poles the `g`-count is an equality, so `Sys.sum_weight_g_lt` does not apply).

The `k = 3` argument differs from `EqBA1.Cfg.false_three` in exactly one place: the strict step.
There the `g`-count `∑ ψ(j)·q < 6n` is strict (A §5's unmatched point); here it is `≤ 6N`, and the
strictness comes from the middle term, `-3·(S₂(0) - 2S₂(1) + S₂(2)) ≤ -6κ < 0`, i.e. from the slack
of `Tr.conv` at the one interior level (plan_A §2.1(f): "k = ℓ = 3（A §3）… 把「Σ2q < 6n」换成
「第三项严格为负」").
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqBA2

open Finset

open JSP773.EqBA1.Cfg (wt)

namespace Sys

variable {ι : Type*} {k ℓ M N : ℕ}

/-! ### Fibrewise regrouping (the `Sys` analogues of `EqBAM2Core`'s private helpers) -/

/-- `∑_E v(idx t) = ∑_a M·v a`: every `f`-level carries exactly `M` points. -/
private lemma sum_levels' (S : Sys ι k ℓ M N) (v : ℕ → ℚ) :
    ∑ t ∈ S.E, v (S.idx t) = ∑ a ∈ range k, (M : ℚ) * v a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht)) (fun t => v (S.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a), v (S.idx t) = v a),
    Finset.sum_const, S.hlevel a (mem_range.mp ha), nsmul_eq_mul]

/-- The **non-strict** `g`-count: `∑_E w(jdx t)·q t ≤ N·∑_b w b` for nonnegative weights.  (For two
poles the `g`-count is an equality, so the strict `Sys.sum_weight_g_lt` is unavailable.) -/
private lemma sum_weight_g_le (S : Sys ι k ℓ M N) (w : ℕ → ℚ) (hw : ∀ b < ℓ, 0 ≤ w b) :
    ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) ≤ (N : ℚ) * ∑ b ∈ range ℓ, w b := by
  classical
  have hgroup : ∑ b ∈ range ℓ, ∑ t ∈ S.E.filter (fun t => S.jdx t = b),
        w (S.jdx t) * (S.qq t : ℚ) = ∑ t ∈ S.E, w (S.jdx t) * (S.qq t : ℚ) :=
    Finset.sum_fiberwise_of_maps_to (fun t ht => mem_range.mpr (S.hjdx t ht)) _
  rw [← hgroup, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := mem_range.mp hb
  have he : ∑ t ∈ S.E.filter (fun t => S.jdx t = b), w (S.jdx t) * (S.qq t : ℚ)
      = w b * ∑ t ∈ S.E.filter (fun t => S.jdx t = b), (S.qq t : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [he, mul_comm (N : ℚ)]
  exact mul_le_mul_of_nonneg_left (S.hglevel b hb') (hw b hb')

/-- Regrouping the signed middle term of Appendix A §3 by `f`-levels. -/
private lemma sum_cf (S : Sys ι k ℓ M N) (c : ℕ → ℚ) :
    ∑ t ∈ S.E, c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2)
      = ∑ a ∈ range k, c a * (2 * S.S1 a - 3 * S.S2 a) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := S.idx)
    (fun t ht => mem_range.mpr (S.hidx t ht))
    (fun t => c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]
      : ∀ t ∈ S.E.filter (fun t => S.idx t = a),
        c (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) = c a * (2 * S.rv t - 3 * S.rv t ^ 2)),
    ← Finset.mul_sum]
  congr 1
  simp only [S1, S2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The local value in the cleared form A §3 uses. -/
private lemma rv_clear (S : Sys ι k ℓ M N) {t : ι} (ht : t ∈ S.E) :
    S.rv t * ((Strict.dP k (S.idx t) : ℚ) * (S.qq t : ℚ)) = (Strict.dP ℓ (S.jdx t) : ℚ) := by
  rw [rv, div_mul_cancel₀]
  exact mul_ne_zero (Strict.dP_ne_zero (S.hidx t ht)) (ne_of_gt (S.qq_pos ht))

end Sys

/-! ### Appendix A §3: the four pointwise inequalities (copies from `EqBAM1Tri.lean`) -/

namespace Tri

/-- A §3, first inequality: `q + 2/q - 3/q² + 2·[h=1] ≥ 2`. -/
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

/-- A §3, fourth inequality: `4q - 4/q + 6/q² + 2·[h=1] ≥ 7`. -/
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

/-- `ψ = 2 - z_j`, the merged `g`-side weight of A §3. -/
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

private lemma psi3_nonneg : ∀ b < 3, 0 ≤ psi3 b := by
  intro b hb
  interval_cases b
  · rw [psi3_0]; norm_num
  · rw [psi3_1]; norm_num
  · rw [psi3_2]; norm_num

end Tri

namespace Sys

open Tri

variable {ι : Type*} {M N : ℕ}

/-- **Appendix A §3, two-pole form.**  At `k = ℓ = 3` the weighted count of A §4 is infeasible; the
signed pointwise inequality of A §3 works, with the strict step supplied by `κ > 0` at the single
interior level instead of by a deficient `g`-level. -/
theorem false_three_kappa (S : Sys ι 3 3 M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) : False := by
  classical
  -- the pointwise inequality of A §3
  have hpt : ∀ t ∈ S.E, Rv3 (S.idx t) ≤ psi3 (S.jdx t) * (S.qq t : ℚ)
      + cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) + (if S.rv t = 1 then 2 else 0) := by
    intro t ht
    have hi := S.hidx t ht
    have hj := S.hjdx t ht
    have hq := S.hq t ht
    have hr := S.rv_clear ht
    have hind : (0 : ℚ) ≤ (if S.rv t = 1 then (2 : ℚ) else 0) := by split_ifs <;> norm_num
    have hi2 : S.idx t = 0 ∨ S.idx t = 1 ∨ S.idx t = 2 := by omega
    have hj2 : S.jdx t = 0 ∨ S.jdx t = 1 ∨ S.jdx t = 2 := by omega
    rcases hi2 with hi' | hi' | hi' <;> rcases hj2 with hj' | hj' | hj' <;>
      rw [hi', hj'] at hr <;> rw [hi', hj'] <;>
      simp only [psi3_0, psi3_1, psi3_2, cf3_0, cf3_1, cf3_2, Rv3_0, Rv3_1, Rv3_2] <;>
      simp only [dP3_zero, dP3_one, dP3_two] at hr <;> norm_num
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_C hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_D hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_C hq (by linarith [hr] : S.rv t * (-1 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
    · linarith [tri_B hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = -1), hind]
    · linarith [tri_A hq (by linarith [hr] : S.rv t * (2 * (S.qq t : ℚ)) = 2), hind]
  -- sum it
  have hsum : ∑ t ∈ S.E, Rv3 (S.idx t)
      ≤ ∑ t ∈ S.E, (psi3 (S.jdx t) * (S.qq t : ℚ))
        + ∑ t ∈ S.E, cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2)
        + ∑ t ∈ S.E, (if S.rv t = 1 then (2 : ℚ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ S.E, Rv3 (S.idx t) = 11 * (M : ℚ) := by
    rw [S.sum_levels' Rv3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Rv3_0, Rv3_1, Rv3_2]
    ring
  have hG : ∑ t ∈ S.E, (psi3 (S.jdx t) * (S.qq t : ℚ)) ≤ 6 * (N : ℚ) := by
    have h := S.sum_weight_g_le psi3 psi3_nonneg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [psi3_0, psi3_1, psi3_2] at h
    linarith [h]
  have hI : ∑ t ∈ S.E, (if S.rv t = 1 then (2 : ℚ) else 0) ≤ 2 * (M : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((S.E.filter fun t => S.rv t = 1).card : ℚ) ≤ (M : ℚ) := by exact_mod_cast T.one
    linarith [this]
  -- the middle term: affine `S₁`, and `κ` at the interior level
  have haff2 : S.S1 0 - 2 * S.S1 1 + S.S1 2 = 0 := T.lin 0 (by norm_num)
  have hconv1 : 2 * S.S2 1 + 2 * κ ≤ S.S2 0 + S.S2 2 := by
    have h1 := T.conv 1 (by norm_num)
    norm_num at h1
    linarith [h1]
  have hMid : ∑ t ∈ S.E, cf3 (S.idx t) * (2 * S.rv t - 3 * S.rv t ^ 2) ≤ -(6 * κ) := by
    rw [S.sum_cf cf3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cf3_0, cf3_1, cf3_2]
    linarith [haff2, hconv1]
  -- the degree relation `2N = 3M`
  have hdegQ : 2 * (N : ℚ) = 3 * (M : ℚ) := by
    have h := S.hdeg
    norm_num at h
    exact_mod_cast congrArg (fun z : ℕ => (z : ℚ)) h
  rw [hL] at hsum
  linarith [hsum, hG, hMid, hI, hdegQ]

end Sys

/-! ### Appendix A §4, `4 ≤ k ≤ 12`: reading the certificates (copies from `EqBAM1Tab.lean`) -/

namespace Tab2

open JSP773.EqBA1

private lemma chkAll_spec {W A B R : List ℕ} {D : ℕ} (h : Tab.chkAll W A B R D = true)
    {a b q : ℕ} (ha : a < W.length) (hb : b < W.length) (hq1 : 1 ≤ q) (hq10 : q ≤ 10) :
    R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
      (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
        + B.getD a 0 * W.getD a 0 ^ 2 := by
  rw [Tab.chkAll, List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr hb)
  rw [List.all_eq_true] at h2
  have h3 := h2 (q - 1) (List.mem_range.mpr (by omega))
  rw [show q - 1 + 1 = q by omega] at h3
  simp only [Tab.chkOne] at h3
  exact of_decide_eq_true h3

private lemma chkTail_spec {A R : List ℕ} (h : Tab.chkTail A R = true)
    {a b : ℕ} (ha : a < R.length) (hb : b < A.length) :
    R.getD a 0 ≤ 11 * A.getD b 0 := by
  rw [Tab.chkTail, List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 b (List.mem_range.mpr hb))

private lemma sum_range_getD (l : List ℕ) : ∑ a ∈ range l.length, l.getD a 0 = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
      ring

lemma sum_range_getD_rat (l : List ℕ) :
    ∑ a ∈ range l.length, ((l.getD a 0 : ℕ) : ℚ) = ((l.sum : ℕ) : ℚ) := by
  rw [← sum_range_getD l]
  exact (Nat.cast_sum _ _).symm

/-- Inequality (1) of Appendix A §4 from the two Boolean certificates. -/
lemma one_of_chk {k : ℕ} {W A B R : List ℕ} {D : ℕ}
    (hWlen : W.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (hAlen : A.length = k) (hRlen : R.length = k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      ((R.getD a 0 : ℕ) : ℚ) ≤ ((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0) := by
  intro a ha b hb q hq
  have hWa : wt k a = ((W.getD a 0 : ℕ) : ℚ) := by rw [EqBA1.Cfg.wt, hW a ha]
  have hWb : wt k b = ((W.getD b 0 : ℕ) : ℚ) := by rw [EqBA1.Cfg.wt, hW b hb]
  have hvpos : 0 < W.getD b 0 := by rw [hW b hb]; exact Nat.choose_pos (by omega)
  have hindeq : ((k - 1).choose a = q * (k - 1).choose b)
      ↔ (W.getD a 0 = q * W.getD b 0) := by rw [hW a ha, hW b hb]
  have hnat : R.getD a 0 * (q * W.getD b 0) ^ 2 ≤
      (A.getD b 0 * q + (if W.getD a 0 = q * W.getD b 0 then D else 0)) * (q * W.getD b 0) ^ 2
        + B.getD a 0 * W.getD a 0 ^ 2 := by
    rcases le_or_gt q 10 with hq10 | hq10
    · exact chkAll_spec hchk (by omega) (by omega) hq hq10
    · have h11 := chkTail_spec htail (a := a) (b := b) (by omega) (by omega)
      have hmul : R.getD a 0 ≤ A.getD b 0 * q := by nlinarith [h11, hq10]
      calc R.getD a 0 * (q * W.getD b 0) ^ 2
          ≤ (A.getD b 0 * q) * (q * W.getD b 0) ^ 2 := Nat.mul_le_mul_right _ hmul
        _ ≤ _ := by
            refine le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hT : (0 : ℚ) < ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2 := by
    have h1 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have h2 : (0 : ℚ) < ((W.getD b 0 : ℕ) : ℚ) := by exact_mod_cast hvpos
    positivity
  rw [hWa, hWb]
  refine le_of_mul_le_mul_right ?_ hT
  have hexp : (((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (((W.getD a 0 : ℕ) : ℚ) / ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ))) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0))
      * ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2
      = (((A.getD b 0 : ℕ) : ℚ) * q
          + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0))
        * ((q : ℚ) * ((W.getD b 0 : ℕ) : ℚ)) ^ 2
        + ((B.getD a 0 : ℕ) : ℚ) * ((W.getD a 0 : ℕ) : ℚ) ^ 2 := by
    field_simp
    ring
  rw [hexp]
  have hcast : (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0)
      = ((if W.getD a 0 = q * W.getD b 0 then D else 0 : ℕ) : ℚ) := by
    by_cases h : W.getD a 0 = q * W.getD b 0
    · rw [if_pos (hindeq.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (hindeq.mp hh)), if_neg h, Nat.cast_zero]
  rw [hcast]
  exact_mod_cast hnat

end Tab2

namespace Sys

open JSP773.EqBA1

variable {ι : Type*} {k M N : ℕ}

/-- One row of Appendix A §4's table, fed to `Sys.false_of_weights`. -/
private lemma false_of_table (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (W A B R : List ℕ) (Dv : ℕ)
    (hWlen : W.length = k) (hAlen : A.length = k) (hBlen : B.length = k) (hRlen : R.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hApos : ∀ b < k, 0 < A.getD b 0)
    (hint : ∃ a, 0 < a ∧ a + 1 < k ∧ 0 < B.getD a 0)
    (hchk : Tab.chkAll W A B R Dv = true) (htail : Tab.chkTail A R = true)
    (h2 : 2 * (Dv : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (((R.sum : ℕ) : ℚ) - ((B.sum : ℕ) : ℚ)) - (k : ℚ) * ((A.sum : ℕ) : ℚ)) :
    False := by
  refine S.false_of_weights T hκ rfl (fun b => ((A.getD b 0 : ℕ) : ℚ))
    (fun a => ((B.getD a 0 : ℕ) : ℚ)) (fun a => ((R.getD a 0 : ℕ) : ℚ)) (Dv : ℚ) ?_
    (fun a _ => by positivity) (by positivity) ?_
    (Tab2.one_of_chk hWlen hW hchk htail hAlen hRlen) ?_
  · intro b hb; exact_mod_cast hApos b hb
  · obtain ⟨a, ha0, ha1, haB⟩ := hint
    exact ⟨a, ha0, ha1, by exact_mod_cast haB⟩
  · have eR : ∑ a ∈ range k, ((R.getD a 0 : ℕ) : ℚ) = ((R.sum : ℕ) : ℚ) := by
      rw [← hRlen]; exact Tab2.sum_range_getD_rat R
    have eB : ∑ a ∈ range k, ((B.getD a 0 : ℕ) : ℚ) = ((B.sum : ℕ) : ℚ) := by
      rw [← hBlen]; exact Tab2.sum_range_getD_rat B
    have eA : ∑ b ∈ range k, ((A.getD b 0 : ℕ) : ℚ) = ((A.sum : ℕ) : ℚ) := by
      rw [← hAlen]; exact Tab2.sum_range_getD_rat A
    rw [eR, eB, eA]
    exact h2

/-- **Appendix A §4, the table rows**, two-pole form: `4 ≤ k = ℓ ≤ 12`. -/
theorem false_table_kappa (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : False := by
  interval_cases k
  · exact false_of_table S T hκ Tab.W4 Tab.A4 Tab.B4 Tab.R4 Tab.D4 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B4]⟩ Tab.chk4 Tab.tail4
      (by norm_num [Tab.R4, Tab.B4, Tab.A4, Tab.D4])
  · exact false_of_table S T hκ Tab.W5 Tab.A5 Tab.B5 Tab.R5 Tab.D5 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B5]⟩ Tab.chk5 Tab.tail5
      (by norm_num [Tab.R5, Tab.B5, Tab.A5, Tab.D5])
  · exact false_of_table S T hκ Tab.W6 Tab.A6 Tab.B6 Tab.R6 Tab.D6 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B6]⟩ Tab.chk6 Tab.tail6
      (by norm_num [Tab.R6, Tab.B6, Tab.A6, Tab.D6])
  · exact false_of_table S T hκ Tab.W7 Tab.A7 Tab.B7 Tab.R7 Tab.D7 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B7]⟩ Tab.chk7 Tab.tail7
      (by norm_num [Tab.R7, Tab.B7, Tab.A7, Tab.D7])
  · exact false_of_table S T hκ Tab.W8 Tab.A8 Tab.B8 Tab.R8 Tab.D8 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B8]⟩ Tab.chk8 Tab.tail8
      (by norm_num [Tab.R8, Tab.B8, Tab.A8, Tab.D8])
  · exact false_of_table S T hκ Tab.W9 Tab.A9 Tab.B9 Tab.R9 Tab.D9 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B9]⟩ Tab.chk9 Tab.tail9
      (by norm_num [Tab.R9, Tab.B9, Tab.A9, Tab.D9])
  · exact false_of_table S T hκ Tab.W10 Tab.A10 Tab.B10 Tab.R10 Tab.D10 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B10]⟩ Tab.chk10 Tab.tail10
      (by norm_num [Tab.R10, Tab.B10, Tab.A10, Tab.D10])
  · exact false_of_table S T hκ Tab.W11 Tab.A11 Tab.B11 Tab.R11 Tab.D11 rfl rfl rfl rfl (by decide)
      (by decide) ⟨1, by norm_num, by norm_num, by norm_num [Tab.B11]⟩ Tab.chk11 Tab.tail11
      (by norm_num [Tab.R11, Tab.B11, Tab.A11, Tab.D11])
  · exact false_of_table S T hκ Tab.W12 Tab.A12 Tab.B12 Tab.R12 Tab.D12 rfl rfl rfl rfl (by decide)
      (by decide) ⟨2, by norm_num, by norm_num, by norm_num [Tab.B12]⟩ Tab.chk12 Tab.tail12
      (by norm_num [Tab.R12, Tab.B12, Tab.A12, Tab.D12])

/-- **Appendix A §4, the uniform weights**, two-pole form: `k = ℓ ≥ 13`. -/
theorem false_uniform_kappa (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ)
    (hk : 13 ≤ k) : False := by
  have hbk1 : Uni.bk k 1 = 1 := by
    simp only [Uni.bk, Uni.dst]
    omega
  refine S.false_of_weights T hκ rfl (fun b => Uni.Aval (Uni.bk k b))
    (fun a => Uni.Bval k (Uni.bk k a)) (fun a => Uni.Rval (Uni.bk k a)) 1
    (fun b _ => Uni.Aval_pos _) (fun a _ => Uni.Bval_nonneg hk _) (by norm_num)
    ⟨1, by norm_num, by omega, ?_⟩ (Uni.unif_one hk) (Uni.unif_two hk)
  rw [hbk1, Uni.Bval_mid (k := k) (e := 1) (by omega) (by omega)]
  norm_num

/-- **The two-pole equal-length branch of Appendix A.**  With `κ > 0`, a `Sys` with `k = ℓ` is
impossible: A §3 for `k = 3`, A §4's table for `4 ≤ k ≤ 12`, A §4's uniform weights for `k ≥ 13`. -/
theorem false_equal (S : Sys ι k k M N) {κ : ℚ} (T : Tr S κ) (hκ : 0 < κ) : False := by
  rcases eq_or_lt_of_le S.hk3 with h3 | h4
  · subst h3
    exact S.false_three_kappa T hκ
  · rcases le_or_gt k 12 with h12 | h13
    · exact S.false_table_kappa T hκ (by omega) h12
    · exact S.false_uniform_kappa T hκ (by omega)

end Sys

end JSP773.EqBA2
