import JSP773.DCut31

/-!
# §3.1 without the containment hypothesis: the clipped lattice count

`JSP773.DSec1.card_cutPts_ge_area` bounds the lattice points of the strict cut `αa + ρb < T`
below by the area `T²/(2αρ)` of the triangle, but only when the box `[0, Na) × [0, Nb)`
contains that whole triangle (`hNa : T ≤ α * Na`, `hNb : T ≤ ρ * Nb`).  For the four cuts of (8)
those two hypotheses hold only when `k - ℓ ≤ 6`, and they fail for *every* `k` once the box is
truncated to the width `hX`/`hY` need, so `kl_le_total_card` as it stands covers almost none of
the `ℓ ≥ 108` branch.

This file removes the hypothesis.  For *any* box, the count is at least the area of the
**clipped** region `{αx + ρy < T} ∩ [0, Na] × [0, Nb]`, which is

`(T₊² - (T - αNa)₊² - (T - ρNb)₊² + (T - αNa - ρNb)₊²) / (2αρ)`,

up to an error `((T - ρNb)₊ + α)/ρ` coming from the Riemann sum of one clipped row.  The formula
degenerates to `T²/(2αρ)` when the triangle fits (`card_cutPts_ge_clip_of_fits`), and to `Na * Nb`
when the cut covers the whole box, so one statement serves every `(k, ℓ)`.

Main results:
* `sum_max_lower`, `sum_max_upper` — the Riemann sums of a truncated linear function, both ways.
* `le_card_fibre_clip` — one fibre, bounded below by its clipped length.
* `card_cutPts_ge_clip` — the clipped count, with no containment hypothesis.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DClip

open Finset JSP773.DSec1

private lemma sum_range_cast' (m : ℕ) : ∑ a ∈ range m, (a : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### The Riemann sum of a truncated linear function -/

/-- The sum `∑_{a < Na} (S - αa)₊` stops at `M = min Na ⌈S/α⌉`, where the summand is still
positive, and there it is an arithmetic series. -/
lemma sum_max_sub_eq {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    ∑ a ∈ range Na, max (S - α * a) 0
      = (min Na ⌈S / α⌉₊ : ℕ) * S
        - α * ((min Na ⌈S / α⌉₊ : ℕ) * ((min Na ⌈S / α⌉₊ : ℕ) - 1) / 2) := by
  classical
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hMNa : M ≤ Na := Nat.min_le_left _ _
  have hsplit : ∑ a ∈ range Na, max (S - α * a) 0
      = (∑ a ∈ Ico 0 M, max (S - α * a) 0) + ∑ a ∈ Ico M Na, max (S - α * a) 0 := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le M) hMNa, Finset.range_eq_Ico]
  have hzero : ∑ a ∈ Ico M Na, max (S - α * a) 0 = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    have hce : ⌈S / α⌉₊ ≤ a := by omega
    have h1 : S / α ≤ (a : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hce)
    have h2 : S ≤ α * a := by rw [div_le_iff₀ hα] at h1; linarith
    exact max_eq_right (by linarith)
  have hpos : ∑ a ∈ Ico 0 M, max (S - α * a) 0 = ∑ a ∈ range M, (S - α * a) := by
    rw [← Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hca : a < ⌈S / α⌉₊ := lt_of_lt_of_le ha (Nat.min_le_right _ _)
    have h1 : (a : ℝ) < S / α := Nat.lt_ceil.1 hca
    have h2 : α * a < S := by rw [lt_div_iff₀ hα] at h1; linarith
    exact max_eq_left (by linarith)
  rw [hsplit, hzero, hpos, add_zero, Finset.sum_sub_distrib, Finset.sum_const, card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast']

/-- **The sum dominates the clipped area.** -/
lemma sum_max_lower {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 ≤ 2 * α * ∑ a ∈ range Na, max (S - α * a) 0 := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * Na := by positivity
      linarith
    rw [hM0, h1, h2]; norm_num
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2]
      nlinarith [sq_nonneg (α * (M : ℝ) - S)]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2]
      nlinarith [mul_nonneg (mul_nonneg hα.le hα.le) hNa0]

/-- **The sum exceeds the clipped area by at most `2α(S₊ + α)`.** -/
lemma sum_max_upper {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    2 * α * ∑ a ∈ range Na, max (S - α * a) 0
      ≤ max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 + 2 * α * (max S 0 + α) := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * Na := by positivity
      linarith
    rw [hM0, h1, h2]
    have : (0 : ℝ) < α * α := mul_pos hα hα
    norm_num
    nlinarith
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2]
      nlinarith [sq_nonneg (α * (M : ℝ) - S), mul_pos hα hα]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2]
      nlinarith [mul_lt_mul_of_pos_left hNa hα, mul_pos hα hα]

/-! ### One clipped fibre -/

/-- At a fixed first coordinate the admissible second coordinates are at least
`min ((T - c)/ρ) Nb` many -- the length of the fibre **after** the box has cut it. -/
lemma le_card_fibre_clip {ρ : ℝ} (hρ : 0 < ρ) (c T : ℝ) (Nb : ℕ) :
    (max (T - c) 0 - max (T - c - ρ * Nb) 0) / ρ
      ≤ (((range Nb).filter (fun b : ℕ => c + ρ * b < T)).card : ℝ) := by
  classical
  set M : ℕ := min Nb ⌈(T - c) / ρ⌉₊ with hM
  have hsub : range M ⊆ (range Nb).filter (fun b : ℕ => c + ρ * b < T) := by
    intro b hb
    rw [mem_range] at hb
    have hbNb : b < Nb := lt_of_lt_of_le hb (Nat.min_le_left _ _)
    have hbc : b < ⌈(T - c) / ρ⌉₊ := lt_of_lt_of_le hb (Nat.min_le_right _ _)
    have h1 : (b : ℝ) < (T - c) / ρ := Nat.lt_ceil.1 hbc
    have h2 : ρ * b < T - c := by rw [lt_div_iff₀' hρ] at h1; linarith
    exact mem_filter.2 ⟨mem_range.2 hbNb, by linarith⟩
  have hcard : (M : ℝ) ≤ (((range Nb).filter (fun b : ℕ => c + ρ * b < T)).card : ℝ) := by
    have := card_le_card hsub
    rw [card_range] at this
    exact_mod_cast this
  refine le_trans ?_ hcard
  rcases le_or_gt (T - c) 0 with hT | hT
  · have h1 : max (T - c) 0 = 0 := max_eq_right hT
    have h2 : max (T - c - ρ * Nb) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ ρ * Nb := by positivity
      linarith
    rw [h1, h2]
    simp [Nat.cast_nonneg]
  · have h1 : max (T - c) 0 = T - c := max_eq_left hT.le
    rcases le_or_gt (T - c) (ρ * Nb) with hfit | hfit
    · -- the fibre fits in the box: the bound is `(T - c)/ρ ≤ ⌈(T - c)/ρ⌉ = M`
      have hMe : M = ⌈(T - c) / ρ⌉₊ := by
        have : ⌈(T - c) / ρ⌉₊ ≤ Nb := Nat.ceil_le.2 (by rw [div_le_iff₀ hρ]; linarith)
        omega
      have h2 : max (T - c - ρ * Nb) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2, sub_zero, div_le_iff₀ hρ, hMe]
      have := Nat.le_ceil ((T - c) / ρ)
      rw [div_le_iff₀ hρ] at this
      linarith
    · -- the box cuts the fibre: the bound is exactly `Nb`
      have hMe : M = Nb := by
        have : Nb < ⌈(T - c) / ρ⌉₊ := by
          refine Nat.lt_ceil.2 ?_
          rw [lt_div_iff₀ hρ]; linarith
        omega
      have h2 : max (T - c - ρ * Nb) 0 = T - c - ρ * Nb := max_eq_left (by linarith)
      rw [h1, h2, hMe]
      have : T - c - (T - c - ρ * Nb) = ρ * Nb := by ring
      rw [this, mul_comm, mul_div_assoc, div_self (ne_of_gt hρ), mul_one]

/-! ### The clipped count -/

/-- The count as a sum over the first coordinate (the fibre decomposition of `cutPts`). -/
lemma card_cutPts_eq_sum {α ρ T : ℝ} (Na Nb : ℕ) :
    (cutPts α ρ T Na Nb).card
      = ∑ a ∈ range Na, ((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card := by
  classical
  rw [cutPts, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

/-- **The clipped count: `card_cutPts_ge_area` with no containment hypothesis.**

The lattice points of the strict cut `αa + ρb < T` inside *any* box `[0, Na) × [0, Nb)` are at
least the area of the clipped region, up to the one-row error `((T - ρNb)₊ + α)/ρ`.  When the
triangle fits in the box the last two terms of the numerator vanish and this is
`card_cutPts_ge_area`; when the cut covers the box the numerator is `2αρ·Na·Nb`. -/
theorem card_cutPts_ge_clip {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (Na Nb : ℕ) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2 - max (T - ρ * Nb) 0 ^ 2
        + max (T - α * Na - ρ * Nb) 0 ^ 2) / (2 * α * ρ)
        - (max (T - ρ * Nb) 0 + α) / ρ
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
  classical
  have hfib : ∀ a ∈ range Na,
      (max (T - α * a) 0 - max ((T - ρ * Nb) - α * a) 0) / ρ
        ≤ (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
    intro a _
    have h := le_card_fibre_clip hρ (α * a) T Nb
    have e : T - α * a - ρ * Nb = (T - ρ * Nb) - α * a := by ring
    rwa [e] at h
  have hsum : ∑ a ∈ range Na, (max (T - α * a) 0 - max ((T - ρ * Nb) - α * a) 0) / ρ
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
    rw [card_cutPts_eq_sum]
    push_cast
    exact Finset.sum_le_sum hfib
  refine le_trans ?_ hsum
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hL := sum_max_lower hα T Na
  have hU := sum_max_upper hα (T - ρ * Nb) Na
  have e2 : T - α * (Na : ℝ) - ρ * (Nb : ℕ) = T - ρ * (Nb : ℕ) - α * (Na : ℝ) := by ring
  rw [e2, sub_le_iff_le_add, ← add_div, div_le_div_iff₀ (by positivity) hρ]
  have hC : max T 0 ^ 2 - max (T - α * (Na : ℝ)) 0 ^ 2 - max (T - ρ * (Nb : ℕ)) 0 ^ 2
        + max (T - ρ * (Nb : ℕ) - α * (Na : ℝ)) 0 ^ 2
      ≤ 2 * α * ((∑ a ∈ range Na, max (T - α * a) 0
          - ∑ a ∈ range Na, max (T - ρ * (Nb : ℕ) - α * a) 0)
        + (max (T - ρ * (Nb : ℕ)) 0 + α)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hC hρ.le]

/-! ### The one-sided clip: a wide box in `y`, any box in `x` -/

/-- `sum_max_lower` with the slack it actually has: the Riemann sum beats the area by at least
`α·min(S₊, αNa)/2`, which is what makes the final count strict. -/
lemma sum_max_lower_slack {α : ℝ} (hα : 0 < α) (S : ℝ) (Na : ℕ) :
    max S 0 ^ 2 - max (S - α * Na) 0 ^ 2 + α * min (max S 0) (α * Na)
      ≤ 2 * α * ∑ a ∈ range Na, max (S - α * a) 0 := by
  classical
  rw [sum_max_sub_eq hα]
  set M : ℕ := min Na ⌈S / α⌉₊ with hM
  have hNa0 : (0 : ℝ) ≤ Na := Nat.cast_nonneg _
  have hαNa : (0 : ℝ) ≤ α * Na := by positivity
  rcases le_or_gt S 0 with hS | hS
  · have hce : ⌈S / α⌉₊ = 0 :=
      Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg hS hα.le)
    have hM0 : M = 0 := by omega
    have h1 : max S 0 = 0 := max_eq_right hS
    have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
    rw [hM0, h1, h2, min_eq_left hαNa]
    norm_num
  · have hSα : (0 : ℝ) ≤ S / α := by positivity
    have hmaxS : max S 0 = S := max_eq_left hS.le
    rcases le_or_gt (⌈S / α⌉₊) Na with hcase | hcase
    · have hMe : M = ⌈S / α⌉₊ := by omega
      have hle : S / α ≤ (M : ℝ) := by rw [hMe]; exact Nat.le_ceil _
      have hlt : (M : ℝ) < S / α + 1 := by rw [hMe]; exact Nat.ceil_lt_add_one hSα
      have hA : S ≤ α * M := by rw [div_le_iff₀ hα] at hle; linarith
      have hB : α * (M : ℝ) < S + α := by
        have h := mul_lt_mul_of_pos_right hlt hα
        have e : (S / α + 1) * α = S + α := by field_simp
        rw [e] at h; linarith
      have hMNa : (M : ℝ) ≤ (Na : ℝ) := by exact_mod_cast Nat.min_le_left _ _
      have hNa : S ≤ α * Na := by nlinarith
      have h2 : max (S - α * Na) 0 = 0 := max_eq_right (by linarith)
      rw [hmaxS, h2, min_eq_left hNa]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α * (M : ℝ) - S)
        (by linarith : (0:ℝ) ≤ α - (α * (M : ℝ) - S))]
    · have hMe : M = Na := by omega
      have hceNa : (Na : ℝ) < S / α := Nat.lt_ceil.1 hcase
      have hNa : α * Na < S := by rw [lt_div_iff₀ hα] at hceNa; linarith
      have h2 : max (S - α * Na) 0 = S - α * Na := max_eq_left (by linarith)
      rw [hMe, hmaxS, h2, min_eq_right hNa.le]
      nlinarith

/-- **The one-sided clipped count.** When the box is wide enough in `y` (`T ≤ ρNb`) but is allowed
to cut the triangle in `x`, the count is at least the clipped area, with no error term. -/
lemma card_cutPts_ge_clipX {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) {Na Nb : ℕ}
    (hNb : T ≤ ρ * Nb) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2 + α * min (max T 0) (α * Na)) / (2 * α * ρ)
      ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
  classical
  have hfib : ∀ a ∈ range Na, max (T - α * a) 0 / ρ
      ≤ (((range Nb).filter (fun b : ℕ => α * a + ρ * b < T)).card : ℝ) := by
    intro a _
    have h := le_card_fibre_clip hρ (α * a) T Nb
    have hz : max (T - α * a - ρ * Nb) 0 = 0 := by
      refine max_eq_right ?_
      have : (0 : ℝ) ≤ α * (a : ℝ) := by positivity
      linarith
    rwa [hz, sub_zero] at h
  have hsum : ∑ a ∈ range Na, max (T - α * a) 0 / ρ ≤ ((cutPts α ρ T Na Nb).card : ℝ) := by
    rw [card_cutPts_eq_sum]
    push_cast
    exact Finset.sum_le_sum hfib
  refine le_trans ?_ hsum
  rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hρ]
  have h := sum_max_lower_slack hα T Na
  nlinarith [mul_le_mul_of_nonneg_right h hρ.le, hρ, hα]

/-- The strict form: one cut of positive right side counts strictly more than its clipped area. -/
lemma card_cutPts_gt_clipX {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ) {Na Nb : ℕ}
    (hNb : T ≤ ρ * Nb) (hT : 0 < T) (hNa : 0 < Na) :
    (max T 0 ^ 2 - max (T - α * Na) 0 ^ 2) / (2 * α * ρ)
      < ((cutPts α ρ T Na Nb).card : ℝ) := by
  refine lt_of_lt_of_le ?_ (card_cutPts_ge_clipX hα hρ hNb)
  have hNaR : (0 : ℝ) < Na := by exact_mod_cast hNa
  have hmin : 0 < min (max T 0) (α * Na) := by
    refine lt_min ?_ (by positivity)
    rw [max_eq_left hT.le]; exact hT
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  rw [div_lt_div_iff_of_pos_right hd]
  nlinarith [mul_pos hα hmin]

/-! ### The four clipped triangles -/

/-- **The tangent line of the clipped square at `M`.**  For `0 ≤ M ≤ c` the convex function
`x ↦ x₊² - (x - c)₊²` lies above its tangent `2Mx - M²`. -/
lemma tangent_clip {M c x : ℝ} (hM : 0 ≤ M) (hMc : M ≤ c) :
    2 * M * x - M ^ 2 ≤ max x 0 ^ 2 - max (x - c) 0 ^ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · have h1 : max x 0 = 0 := max_eq_right hx
    have h2 : max (x - c) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2]
    nlinarith
  · have h1 : max x 0 = x := max_eq_left hx.le
    rcases le_or_gt x c with hxc | hxc
    · have h2 : max (x - c) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2]
      nlinarith [sq_nonneg (x - M)]
    · have h2 : max (x - c) 0 = x - c := max_eq_left (by linarith)
      rw [h1, h2]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c - M) (by linarith : (0:ℝ) ≤ 2*x - c - M)]

/-- **The four clipped areas beat the square of their mean.**  With `4M = ∑ T r`, `0 ≤ M` and the
box wide enough that `M ≤ αNa`, the four clipped triangles together still cover `4M²`. -/
lemma clip_sum_four {c M : ℝ} {T : Fin 4 → ℝ} (hM : 0 ≤ M) (hMc : M ≤ c)
    (hs : 4 * M = ∑ r, T r) :
    4 * M ^ 2 ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2) := by
  have h : ∀ r : Fin 4, 2 * M * T r - M ^ 2 ≤ max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2 :=
    fun r => tangent_clip hM hMc
  have hsum : ∑ r : Fin 4, (2 * M * T r - M ^ 2)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - c) 0 ^ 2) :=
    Finset.sum_le_sum fun r _ => h r
  have he : ∑ r : Fin 4, (2 * M * T r - M ^ 2) = 2 * M * (∑ r, T r) - 4 * M ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_fin]
  rw [he, ← hs] at hsum
  nlinarith [hsum]

/-- **More columns than equations, with no containment hypothesis in `x`.**

This is `kl_lt_card_cutMons_of_pos` with `hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na` weakened to
`((k' - 3) + (ℓ' - 12)ρ)/2 ≤ α * Na`, which `hkρ` already gives for `Na = k'`.  The box may cut
the four triangles in the `a` direction; the clipped count still exceeds `k'ℓ'`. -/
theorem kl_lt_card_cutMons_clip {p q : ℝ} {k' ℓ' : ℕ} {ρ α : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hk : 0 < (k' : ℝ)) (hρdef : ρ = p / q) (hαdef : α = 1 + 3 / (2 * p))
    (hk3 : 0 ≤ (k' : ℝ) - 3) (hl12 : 0 ≤ (ℓ' : ℝ) - 12) (hkρ : ρ * ((ℓ' : ℝ) - 12) ≤ (k' : ℝ))
    (h9 : 48 * p + 12 * q + 3 * (ℓ' : ℝ) ≤ 2 * p * (ℓ' : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ))
    (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa0 : 0 < Na)
    (hMc : (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ) / 2 ≤ α * Na)
    (hNb : ∀ r, T r ≤ ρ * Nb) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  set M : ℝ := (((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ) / 2 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; linarith [hk3, mul_nonneg hl12 hρ.le]
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  obtain ⟨r₀, -, hr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset (Fin 4)), 0 < T r₀ := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.sum_nonpos fun r hr => hcon r hr) (not_le.2 hTpos)
  have hstep1 : (k' : ℝ) * ℓ' ≤ (2 * M) ^ 2 / (2 * α * ρ) := by
    have := kl_le_area (p := p) (q := q) (k := (k' : ℝ)) (l := (ℓ' : ℝ)) hp hq hk hρdef hαdef hkρ h9
    have he : ((k' : ℝ) - 3) + ((ℓ' : ℝ) - 12) * ρ = 2 * M := by rw [hMdef]; ring
    rwa [he] at this
  have hstep2 : (2 * M) ^ 2 / (2 * α * ρ)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ) := by
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hd]
    have := clip_sum_four (c := α * Na) (M := M) (T := T) hM0 hMc (by rw [hT, hMdef]; ring)
    nlinarith [this]
  have hstep3 : ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ)
      < ∑ r : Fin 4, ((cutPts α ρ (T r) Na Nb).card : ℝ) := by
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · exact le_trans (by
        rw [div_le_div_iff_of_pos_right hd]
        have : (0 : ℝ) ≤ α * min (max (T r) 0) (α * Na) := by
          refine mul_nonneg hα.le (le_min (le_max_right _ _) ?_)
          positivity
        linarith) (card_cutPts_ge_clipX hα hρ (hNb r))
    · exact card_cutPts_gt_clipX hα hρ (hNb r₀) hr₀ hNa0
  have hfin : ((k' * ℓ' : ℕ) : ℝ) < ((∑ r : Fin 4, (cutPts α ρ (T r) Na Nb).card : ℕ) : ℝ) := by
    push_cast
    linarith [hstep1, hstep2, hstep3]
  rw [card_cutMons]
  exact_mod_cast hfin

/-- The old bound is the special case in which the triangle fits in the box. -/
theorem card_cutPts_ge_clip_of_fits {α ρ T : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    {Na Nb : ℕ} (hNa : T ≤ α * Na) (hNb : T ≤ ρ * Nb) :
    max T 0 ^ 2 / (2 * α * ρ) ≤ ((cutPts α ρ T Na Nb).card : ℝ) :=
  card_cutPts_ge_area hα hρ hNa hNb

end JSP773.DClip
