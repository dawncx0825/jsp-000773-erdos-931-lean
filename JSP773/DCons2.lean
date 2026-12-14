import JSP773.DVander

/-!
# Appendix D §2, consequence 2

Peilin Liu: *"On a fixed slack group, `α + ρβ` equals a constant plus `(ρ-1)r`, by (4). Since
`ρ > 1`, the terms with largest `r = r₀` can be isolated by a polynomial of degree `r₀` in this
linear form, vanishing for `0 ≤ r < r₀`. If there are `s` terms with `r = r₀`, it suffices that
`D > c(ρ r₀ + s - 1)`. Indeed, multiply this polynomial by `1, α, …, α^{s-1}` and apply the first
argument on that row."*

Two steps. `eq_zero_of_biv_triangular_moments` is the triangularity: the weights that `i`
applications of `Δ_X` and `j` of `Δ_Y` produce are triangular in `α` and in `β`, so vanishing
against them gives vanishing against every monomial `α^i β^j` in the same range. `consequence_two`
then isolates the row `r = r₀` with `V = ∏_{v < r₀} (X - (κ + (ρ-1)v))` evaluated at `α + ρβ`, and
runs the interpolation of `eq_zero_of_moments` along that row.

The admissible range of `(i, j)` is abstract here (`Allowed`, and the two numeric bounds of
`consequence_two`); in §3 it is `c(i + ρ j) < D`, and `i + j ≤ r₀` with `m + 1 ≤ s₀` gives
`c(i + m + ρ(j)) ≤ c(ρ r₀ + s₀ - 1) < D`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Triangularity.** Vanishing against a product of a triangular family in `α` and one in `β`
gives vanishing against every monomial `α^i β^j` in the same (downward closed) range. -/
theorem eq_zero_of_biv_triangular_moments {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α β d : ι → 𝕜} {P Q : ℕ → 𝕜[X]}
    (hPdeg : ∀ i, (P i).natDegree ≤ i) (hPlc : ∀ i, (P i).coeff i ≠ 0)
    (hQdeg : ∀ j, (Q j).natDegree ≤ j) (hQlc : ∀ j, (Q j).coeff j ≠ 0)
    {Allowed : ℕ → ℕ → Prop}
    (hmono : ∀ i j i' j', i' ≤ i → j' ≤ j → Allowed i j → Allowed i' j')
    (h : ∀ i j, Allowed i j → ∑ t ∈ S, d t * ((P i).eval (α t) * (Q j).eval (β t)) = 0) :
    ∀ i j, Allowed i j → ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0 := by
  intro i j hij
  obtain ⟨c, hc⟩ := mem_span_triangular hPdeg hPlc i (X ^ i) (by simp)
  obtain ⟨e, he⟩ := mem_span_triangular hQdeg hQlc j (X ^ j) (by simp)
  have hA : ∀ t, (α t) ^ i = ∑ a ∈ range (i + 1), c a * (P a).eval (α t) := by
    intro t
    have hcc := congrArg (fun p : 𝕜[X] => p.eval (α t)) hc
    simpa [eval_finset_sum] using hcc
  have hB : ∀ t, (β t) ^ j = ∑ b ∈ range (j + 1), e b * (Q b).eval (β t) := by
    intro t
    have hee := congrArg (fun p : 𝕜[X] => p.eval (β t)) he
    simpa [eval_finset_sum] using hee
  have hz : ∀ a ∈ range (i + 1), ∀ b ∈ range (j + 1),
      ∑ t ∈ S, d t * ((P a).eval (α t) * (Q b).eval (β t)) = 0 := by
    intro a ha b hb
    rw [mem_range] at ha hb
    exact h a b (hmono i j a b (by omega) (by omega) hij)
  calc ∑ t ∈ S, d t * (α t ^ i * β t ^ j)
      = ∑ t ∈ S, ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
          (c a * e b) * (d t * ((P a).eval (α t) * (Q b).eval (β t))) := by
        refine sum_congr rfl fun t _ => ?_
        rw [hA t, hB t, Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = ∑ a ∈ range (i + 1), ∑ b ∈ range (j + 1),
          (c a * e b) * ∑ t ∈ S, d t * ((P a).eval (α t) * (Q b).eval (β t)) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
    _ = 0 := by
        refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
        rw [hz a ha b hb, mul_zero]

/-- **Appendix D §2, consequence 2.** On a fixed slack group, where `α + ρβ = κ + (ρ-1) r`, the
coefficients of the terms with the largest `r` vanish. -/
theorem consequence_two {ι : Type*} [DecidableEq ι] {S : Finset ι} {α β d : ι → 𝕜} {rv : ι → ℕ}
    {κ ρ : 𝕜} (hρ : ρ - 1 ≠ 0)
    (hlin : ∀ t ∈ S, α t + ρ * β t = κ + (ρ - 1) * rv t)
    {r₀ s₀ : ℕ} (hr₀ : ∀ t ∈ S, rv t ≤ r₀)
    (hcard₀ : (S.filter (fun t => rv t = r₀)).card ≤ s₀)
    (hinj : ∀ t ∈ S.filter (fun t => rv t = r₀), ∀ t' ∈ S.filter (fun t => rv t = r₀),
      α t = α t' → t = t')
    (hmom : ∀ i j, j ≤ r₀ → i + j + 1 ≤ r₀ + s₀ →
      ∑ t ∈ S, d t * (α t ^ i * β t ^ j) = 0) :
    ∀ t ∈ S, rv t = r₀ → d t = 0 := by
  classical
  set V : 𝕜[X] := ∏ v ∈ range r₀, (X - C (κ + (ρ - 1) * v)) with hV
  have hVdeg : V.natDegree = r₀ := by
    rw [hV, natDegree_prod _ _ fun v _ => X_sub_C_ne_zero _]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hVev : ∀ t ∈ S, V.eval (α t + ρ * β t)
      = ∏ v ∈ range r₀, ((ρ - 1) * ((rv t : 𝕜) - v)) := by
    intro t ht
    rw [hV, eval_prod, hlin t ht]
    refine prod_congr rfl fun v _ => ?_
    rw [eval_sub, eval_X, eval_C]
    ring
  set Vc : 𝕜 := ∏ v ∈ range r₀, ((ρ - 1) * ((r₀ : 𝕜) - v)) with hVc
  have hVcne : Vc ≠ 0 := by
    rw [hVc]
    refine prod_ne_zero_iff.mpr fun v hv => ?_
    rw [mem_range] at hv
    refine mul_ne_zero hρ (sub_ne_zero.mpr ?_)
    exact fun hcast => absurd (Nat.cast_injective hcast) (by omega)
  -- the weighted relation along the whole group
  have hkey : ∀ m, m + 1 ≤ s₀ → ∑ t ∈ S.filter (fun t => rv t = r₀), d t * α t ^ m = 0 := by
    intro m hm
    have hsum : ∑ t ∈ S, d t * (V.eval (α t + ρ * β t) * α t ^ m) = 0 := by
      have hexp : ∀ t ∈ S, d t * (V.eval (α t + ρ * β t) * α t ^ m)
          = ∑ n ∈ range (r₀ + 1), ∑ i ∈ range (n + 1),
              (V.coeff n * (ρ ^ (n - i) * (n.choose i : 𝕜))) *
                (d t * (α t ^ (i + m) * β t ^ (n - i))) := by
        intro t _
        rw [eval_eq_sum_range, hVdeg, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_pow]
        ring
      rw [sum_congr rfl hexp, Finset.sum_comm]
      refine sum_eq_zero fun n hn => ?_
      rw [Finset.sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hn hi
      rw [← mul_sum, hmom (i + m) (n - i) (by omega) (by omega), mul_zero]
    rw [← sum_filter_add_sum_filter_not S (fun t => rv t = r₀)] at hsum
    have hrest : ∑ t ∈ S.filter (fun t => ¬ rv t = r₀),
        d t * (V.eval (α t + ρ * β t) * α t ^ m) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      rw [mem_filter] at ht
      rw [hVev t ht.1]
      have : ∏ v ∈ range r₀, ((ρ - 1) * ((rv t : 𝕜) - v)) = 0 := by
        refine prod_eq_zero (i := rv t) (mem_range.mpr (lt_of_le_of_ne (hr₀ t ht.1) ht.2)) ?_
        simp
      rw [this, zero_mul, mul_zero]
    rw [hrest, add_zero] at hsum
    have hgrp : ∑ t ∈ S.filter (fun t => rv t = r₀),
        d t * (V.eval (α t + ρ * β t) * α t ^ m)
        = Vc * ∑ t ∈ S.filter (fun t => rv t = r₀), d t * α t ^ m := by
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_filter] at ht
      rw [hVev t ht.1, ht.2, hVc]
      ring
    rw [hgrp] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hVcne
  intro t ht hrt
  refine eq_zero_of_moments hcard₀ hinj (fun m hm => hkey m (by omega)) t ?_
  exact mem_filter.mpr ⟨ht, hrt⟩

end JSP773.DSec1
