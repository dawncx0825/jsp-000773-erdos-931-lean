import JSP773.EqBAM1Cfg

/-!
# Appendix A §4: the weighted count

`Cfg.false_of_weights` is the summation step of Appendix A §4, written once for all `k`:
level-indexed weights `A > 0`, `B ≥ 0`, `R` and a constant `D ≥ 0` satisfying

* (1) `R a ≤ A b * q + B a * (W a / (q * W b))^2 + D * [W a = q * W b]` for all levels `a, b < k`
  and all `q ≥ 1`, where `W a = C(k-1, a)`, and
* (2) `2 D (k-1) ≤ (k-1) * Σ_a (R a - B a) - k * Σ_b A b`

are incompatible with an extremal configuration.  Summing (1) over the marked set turns the three
terms into `n Σ A`, `m Σ B` and `2 m D` and the left side into `m Σ R`; the extremal relation
`(k-1) n = k m` then contradicts (2).  The one strict inequality of the chain comes from the single
unmatched point of A §5, via `Cfg.hglt`.
-/

noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

variable {ι : Type*} {k m n : ℕ}

private lemma sq_eq_one_iff {x : ℚ} : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have : (x - 1) * (x + 1) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- `W a = C(k-1, a)` as a rational number. -/
def wt (k a : ℕ) : ℚ := (((k - 1).choose a : ℕ) : ℚ)

lemma wt_pos {k a : ℕ} (ha : a < k) : 0 < wt k a := by
  have h : 0 < (k - 1).choose a := Nat.choose_pos (by omega)
  rw [wt]
  exact_mod_cast h

/-- Aggregation of a level-indexed weight over the marked set: every `f`-level has `m` points. -/
private lemma sum_levels (C : Cfg ι k m n) (v : ℕ → ℚ) :
    ∑ t ∈ C.E, v (C.idx t) = ∑ a ∈ range k, (m : ℚ) * v a := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := C.idx)
    (fun t ht => mem_range.mpr (C.hidx t ht)) (fun t => v (C.idx t))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      : ∀ t ∈ C.E.filter (fun t => C.idx t = a), v (C.idx t) = v a),
    Finset.sum_const, C.hlevel a (mem_range.mp ha), nsmul_eq_mul]

/-- Aggregation of `B a * r²` over the marked set. -/
private lemma sum_levels_sq (C : Cfg ι k m n) (B : ℕ → ℚ) (hB : ∀ a < k, 0 ≤ B a) :
    ∑ t ∈ C.E, B (C.idx t) * C.r t ^ 2 ≤ ∑ a ∈ range k, (m : ℚ) * B a := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range k) (g := C.idx)
    (fun t ht => mem_range.mpr (C.hidx t ht)) (fun t => B (C.idx t) * C.r t ^ 2)]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' := mem_range.mp ha
  have he : ∑ t ∈ C.E.filter (fun t => C.idx t = a), B (C.idx t) * C.r t ^ 2
      = B a * ∑ t ∈ C.E.filter (fun t => C.idx t = a), C.r t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [he, mul_comm (m : ℚ)]
  exact mul_le_mul_of_nonneg_left (C.hsq a ha') (hB a ha')

/-- The count of points where `|H| = 1`. -/
private lemma card_sq_one (C : Cfg ι k m n) :
    ((C.E.filter fun t => C.r t ^ 2 = 1).card : ℚ) ≤ 2 * m := by
  classical
  have hsub : C.E.filter (fun t => C.r t ^ 2 = 1)
      ⊆ (C.E.filter fun t => C.r t = 1) ∪ (C.E.filter fun t => C.r t = -1) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htE, hr⟩
    rcases sq_eq_one_iff.mp hr with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htE, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htE, h⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (C.E.filter fun t => C.r t = 1).card
      + (C.E.filter fun t => C.r t = -1).card ≤ 2 * m := by
    have := C.hone; have := C.honeg; omega
  have : (C.E.filter fun t => C.r t ^ 2 = 1).card ≤ 2 * m := le_trans this h2
  exact_mod_cast this

/-- **Appendix A §4**: a weight system satisfying (1) and (2) excludes the extremal
configuration. -/
theorem false_of_weights (C : Cfg ι k m n) (A B R : ℕ → ℚ) (D : ℚ)
    (hA : ∀ b < k, 0 < A b) (hB : ∀ a < k, 0 ≤ B a) (hD : 0 ≤ D)
    (h1 : ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      R a ≤ A b * q + B a * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then D else 0))
    (h2 : 2 * D * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (∑ a ∈ range k, R a - ∑ a ∈ range k, B a) - k * ∑ b ∈ range k, A b) :
    False := by
  classical
  -- the pointwise inequality, with `(W a / (q W b))²` replaced by `r²`
  have hpt : ∀ t ∈ C.E, R (C.idx t) ≤ A (C.jdx t) * (C.qq t : ℚ) + B (C.idx t) * C.r t ^ 2
      + (if C.r t ^ 2 = 1 then D else 0) := by
    intro t ht
    have hi := C.hidx t ht
    have hj := C.hjdx t ht
    have hq := C.hq t ht
    have hwb : 0 < wt k (C.jdx t) := wt_pos hj
    have hqne : ((C.qq t : ℚ) * wt k (C.jdx t)) ≠ 0 := by
      have : (0 : ℚ) < (C.qq t : ℚ) := by exact_mod_cast hq
      positivity
    have hrw := C.rW ht
    have hratio : (wt k (C.idx t) / ((C.qq t : ℚ) * wt k (C.jdx t))) ^ 2 = C.r t ^ 2 := by
      rw [div_pow, eq_comm, eq_div_iff (pow_ne_zero 2 hqne)]
      rw [wt, wt]
      exact hrw
    have hind : (if (k - 1).choose (C.idx t) = C.qq t * (k - 1).choose (C.jdx t) then D else 0)
        ≤ (if C.r t ^ 2 = 1 then D else 0) := by
      split_ifs with h1' h2'
      · exact le_refl D
      · exfalso
        apply h2'
        have : wt k (C.idx t) = (C.qq t : ℚ) * wt k (C.jdx t) := by
          rw [wt, wt, h1']; push_cast; ring
        rw [← hratio, this, div_self hqne, one_pow]
      · exact hD
      · exact le_refl 0
    have := h1 (C.idx t) hi (C.jdx t) hj (C.qq t) hq
    rw [hratio] at this
    exact this.trans (by linarith [hind])
  -- sum over the marked set
  have hsum : ∑ t ∈ C.E, R (C.idx t)
      ≤ ∑ t ∈ C.E, (A (C.jdx t) * (C.qq t : ℚ)) + ∑ t ∈ C.E, B (C.idx t) * C.r t ^ 2
        + ∑ t ∈ C.E, (if C.r t ^ 2 = 1 then D else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  have hL : ∑ t ∈ C.E, R (C.idx t) = ∑ a ∈ range k, (m : ℚ) * R a := C.sum_levels R
  have hAsum : ∑ t ∈ C.E, (A (C.jdx t) * (C.qq t : ℚ)) < n * ∑ b ∈ range k, A b := C.hglt A hA
  have hBsum := C.sum_levels_sq B hB
  have hDsum : ∑ t ∈ C.E, (if C.r t ^ 2 = 1 then D else 0) ≤ 2 * m * D := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right C.card_sq_one hD
  -- the three aggregated sums
  set SR := ∑ a ∈ range k, R a with hSR
  set SA := ∑ b ∈ range k, A b with hSA
  set SB := ∑ a ∈ range k, B a with hSB
  have eR : ∑ a ∈ range k, (m : ℚ) * R a = m * SR := by rw [hSR, Finset.mul_sum]
  have eB : ∑ a ∈ range k, (m : ℚ) * B a = m * SB := by rw [hSB, Finset.mul_sum]
  rw [eR] at hL
  rw [eB] at hBsum
  have hchain : (m : ℚ) * SR < n * SA + m * SB + 2 * m * D := by
    rw [← hL]; linarith [hsum, hAsum, hBsum, hDsum]
  -- the extremal degree relation, over ℚ
  have hK : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast C.hk
    linarith
  have hM : (0 : ℚ) < (m : ℚ) := by exact_mod_cast C.hm
  have hdegQ : ((k : ℚ) - 1) * (n : ℚ) = (k : ℚ) * (m : ℚ) := by
    have hk3 := C.hk
    have hc : (((k - 1) * n : ℕ) : ℚ) = ((k * m : ℕ) : ℚ) := by rw [C.hdeg]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hc
    exact hc
  have e1 : ((k : ℚ) - 1) * ((m : ℚ) * SR) < ((k : ℚ) - 1) * ((n : ℚ) * SA)
      + ((k : ℚ) - 1) * ((m : ℚ) * SB) + ((k : ℚ) - 1) * (2 * (m : ℚ) * D) := by
    nlinarith [hchain, hK]
  have e2 : ((k : ℚ) - 1) * ((n : ℚ) * SA) = (k : ℚ) * (m : ℚ) * SA := by
    rw [← mul_assoc, hdegQ]
  have e3 : (m : ℚ) * (2 * D * ((k : ℚ) - 1))
      ≤ (m : ℚ) * (((k : ℚ) - 1) * (SR - SB) - (k : ℚ) * SA) :=
    mul_le_mul_of_nonneg_left h2 hM.le
  rw [e2] at e1
  linarith [e1, e3]

end Cfg

end JSP773.EqBA1
