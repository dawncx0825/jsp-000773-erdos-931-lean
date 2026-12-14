import JSP773.DArith31
import JSP773.DFinal31

/-!
# §3.1 under the manuscript's own slope hypothesis (1)

The manuscript's standing hypothesis for the whole of appendix D is

  (1)   `1 < ρ = n/m`,   `A/ℓ ≤ ρ < k/B`   with `A = k - 1`, `B = ℓ - 1`,

i.e. `(k-1)/ℓ ≤ ρ` and `ρ(ℓ-1) < k`.  This file works under exactly that, instead of the
branch condition `(k-1)n < km` used in `DFinal31.lean` (which, as the review showed, is
compatible with (1) only when `k ≤ ℓ + 1`).

Under (1) the box fit is free: all four `T r` are `< k` and `< ρℓ`, so `Na = k`, `Nb = ℓ`
discharge `hNa`, `hNb`, `hAk` of `excluded_of_108`.  What is left is `hslice` and `hcut`,
and those are closed here for `s₀ = 1`, i.e. when the lowest-terms numerator satisfies
`k ≤ p`.  `DCut31.lean` is read-only throughout.
-/

namespace JSP773.DThm

open Finset Polynomial JSP773.DSec1 JSP773.DFinal

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- `DmR / m` written in terms of `ρ`. -/
lemma DmR_div {k ℓ m n : ℕ} {ρ : ℝ} (hm : 0 < m) (hρmn : ρ = (n : ℝ) / m) (r : ℕ) :
    ((DmR k ℓ m n r : ℤ) : ℝ) / m
      = ((r : ℝ) - 1) * ((k : ℝ) - 1) + ρ * (2 - (r : ℝ)) * ((ℓ : ℝ) - 1) - 1 - ρ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
  simp only [DmR]
  push_cast
  rw [hρmn]
  field_simp

/-- **Under (1) the cut's right-hand sides are all below `k` and below `ρℓ`.**
This is what makes `Na = k`, `Nb = ℓ` legal, so no containment hypothesis is needed. -/
lemma T_bounds {k ℓ m n : ℕ} {ρ : ℝ} (hm : 0 < m) (hρmn : ρ = (n : ℝ) / m) (hρpos : 0 < ρ)
    (hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ)) (hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ)) (r : Fin 4) :
    ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ ≤ (k : ℝ)
      ∧ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ ≤ ρ * (ℓ : ℝ) := by
  have key := DmR_div (k := k) (ℓ := ℓ) (m := m) (n := n) hm hρmn (r : ℕ)
  fin_cases r <;> rw [key] <;> push_cast <;>
    exact ⟨by nlinarith [hρpos, hL, hU], by nlinarith [hρpos, hL, hU]⟩

/-- **§3.1 under hypothesis (1), for `s₀ = 1`.**  `ρ = n/m = p/q` in lowest terms,
`108 ≤ ℓ ≤ k`, the manuscript's slope window `(k-1)/ℓ ≤ ρ < k/(ℓ-1)`, and `k ≤ p`.
Every hypothesis of `excluded_of_108` is discharged inside. -/
theorem excluded_of_cond1_narrow [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    -- the manuscript's (1), with `A = k - 1` and `B = ℓ - 1`
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    -- `s₀ = 1`
    (hkp : k ≤ pn) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  -- `ρ > 1`
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  -- hypothesis (1), in `ℝ`
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  -- the cut data
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU
  -- `hNa` with `Na = k` : `T r / α ≤ T r ≤ k`
  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1
  -- `hNb` with `Nb = ℓ` : `T r / ρ ≤ ℓ`
  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this
  -- `hkρ`
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  -- `hT`
  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_108 (s₀ := 1) (Na := k) (Nb := ℓ) hf hg hcA hcB hAg hBg hlone
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    (by omega) ?_ ?_
  · exact fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho hkp E r
  · exact hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)



/-! ### The general-`s₀` route: shrink the cut instead of the box

With `T r ≤ D_r/m - 3rρ - 3(s₀-1)` the uniform `hcut` of `excluded_of_cut_count` becomes
provable for **every** `s₀`: the tallest admissible tower over a column of row `r` reaches
`3(s₀-1)m + 3rn`, and that is exactly the margin the shrunk cut leaves.  The price is paid in
the count, which now has to clear `k·ℓ` with `∑ T r` smaller by `12(s₀-1)`. -/

namespace Shift

open JSP773.DClip

/-- **`hcut` for a general `s₀`, from a cut shrunk by `3(s₀-1)`.** -/
theorem hcut_of_cutMons_shift {k ℓ m n Na Nb s₀ : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hα : 1 ≤ α) (hρ1 : 1 ≤ ρ) (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ
      - 3 * ((s₀ : ℝ) - 1)) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt i j hjr hij
  obtain ⟨r, hrval, hcutr⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hjR : (j : ℝ) ≤ (pt.2.2 : ℝ) := by exact_mod_cast hjr
  have hiR : (i : ℝ) + j + 1 ≤ (pt.2.2 : ℝ) + s₀ := by exact_mod_cast hij
  -- the tallest tower reaches `3(s₀-1)m + 3rn`
  have hscalar : (i : ℝ) * 3 + (j : ℝ) * 3 * ρ
      ≤ 3 * ((s₀ : ℝ) - 1) + 3 * (pt.2.2 : ℝ) * ρ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hjR), hiR]
  have htower : (i : ℝ) * 3 * m + (j : ℝ) * 3 * n
      ≤ 3 * ((s₀ : ℝ) - 1) * m + 3 * (pt.2.2 : ℝ) * n := by
    have h := mul_le_mul_of_nonneg_left hscalar hmR.le
    rw [← hmρ]
    nlinarith [h]
  -- the shrunk cut of this row
  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ - 3 * ((s₀ : ℝ) - 1) := by
    have := hTle r
    rw [hrval] at this
    linarith
  have ha0 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg _
  have hαa : (pt.1 : ℝ) ≤ α * pt.1 := by nlinarith
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (pt.2.2 : ℝ) * n
      + 3 * ((s₀ : ℝ) - 1) * m < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ
        - 3 * ((s₀ : ℝ) - 1))
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ)
          - 3 * ((s₀ : ℝ) - 1) * m := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hcastR : ((i * 3 * m + j * 3 * n : ℕ) : ℝ) < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ)
      - (m : ℝ) * pt.1 - (n : ℝ) * pt.2.1 := by
    push_cast
    linarith [htower, hkey]
  have : ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
      < DmR k ℓ m n pt.2.2 - (m : ℤ) * pt.1 - (n : ℤ) * pt.2.1 := by
    have : ((i * 3 * m + j * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 - (m : ℤ) * pt.1 - (n : ℤ) * pt.2.1 : ℤ) : ℝ) := by
      push_cast
      push_cast at hcastR
      linarith
    exact_mod_cast this
  simpa using this

/-- **The clipped count, with the area supplied by the caller.**  Same chain as
`kl_lt_card_cutMons_clip`, but `hT`/`h9`/`hkρ` are replaced by the one inequality they were
used for, so a shrunk `T` can be fed in. -/
theorem kl_lt_card_cutMons_area {k' ℓ' : ℕ} {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    {T : Fin 4 → ℝ} (hTpos : 0 < ∑ r : Fin 4, T r)
    {Na Nb : ℕ} (hNa0 : 0 < Na)
    (hMc : (∑ r : Fin 4, T r) / 4 ≤ α * Na)
    (hNb : ∀ r, T r ≤ ρ * Nb)
    (harea : (k' : ℝ) * ℓ' ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ)) :
    k' * ℓ' < (cutMons α ρ T Na Nb).card := by
  set M : ℝ := (∑ r : Fin 4, T r) / 4 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; linarith
  have hd : (0 : ℝ) < 2 * α * ρ := by positivity
  obtain ⟨r₀, -, hr₀⟩ : ∃ r₀ ∈ (Finset.univ : Finset (Fin 4)), 0 < T r₀ := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.sum_nonpos fun r hr => hcon r hr) (not_le.2 hTpos)
  have hstep1 : (k' : ℝ) * ℓ' ≤ (2 * M) ^ 2 / (2 * α * ρ) := by
    have he : (2 : ℝ) * M = (∑ r : Fin 4, T r) / 2 := by rw [hMdef]; ring
    rw [he]
    exact harea
  have hstep2 : (2 * M) ^ 2 / (2 * α * ρ)
      ≤ ∑ r : Fin 4, (max (T r) 0 ^ 2 - max (T r - α * Na) 0 ^ 2) / (2 * α * ρ) := by
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hd]
    have := clip_sum_four (c := α * Na) (M := M) (T := T) hM0 hMc (by rw [hMdef]; ring)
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

end Shift

/-- **§3.1 under hypothesis (1), for a general `s₀`.**  Same slope window as
`excluded_of_cond1_narrow`, but with no restriction on the lowest-terms numerator: the cut is
shrunk by `3(s₀-1)` (which makes the uniform `hcut` true for `s₀ = ⌊(k-1)/p⌋ + 1`) and the
count is asked to clear `k·ℓ` with that smaller cut.  `hbig` is exactly that count condition;
an exact-arithmetic scan says it holds for every admissible `(k, ℓ, p, q)` with `16 ≤ p`
(and fails for some with `p ≤ 15`). -/
theorem excluded_of_cond1 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hSpos : 12 * (((k - 1) / pn : ℕ) : ℝ) < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    (hbig : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
      ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρmn, le_div_iff₀ hmR]
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hmn
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU
  -- the shrunk cut
  set s₁ : ℕ := (k - 1) / pn with hs1def
  have hs1nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg _
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ - 3 * (s₁ : ℝ)
    with hTdef
  have hTsum : ∑ r, T r
      = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (s₁ : ℝ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hTpos : 0 < ∑ r : Fin 4, T r := by rw [hTsum]; linarith
  have hTl : ∀ r, T r ≤ ρ * (ℓ : ℝ) := by
    intro r
    have h := (hTb r).2
    rw [hTdef]
    simp only
    linarith
  -- the count
  have hMc : (∑ r : Fin 4, T r) / 4 ≤ α * k := by
    rw [hTsum]
    have : (k : ℝ) ≤ α * k := by nlinarith [hkR, hα1]
    linarith
  have harea : (k : ℝ) * (ℓ : ℝ) ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α * ρ), hTsum]
    linarith only [hbig]
  have hgt : k * ℓ < (cutMons α ρ T k ℓ).card := by
    refine Shift.kl_lt_card_cutMons_area (k' := k) (ℓ' := ℓ) hρpos hαpos hTpos hkpos hMc
      (fun r => by push_cast; linarith [hTl r]) ?_
    push_cast
    exact harea
  have hslice : ∀ E r : ℕ, ((range k ×ˢ (range ℓ ×ˢ range (3 + 1))).filter
      (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₁ + 1 := by
    intro E r
    have := slice_card_le (k := k) (ℓ := ℓ) (m := m) (n := n) (A₀ := k) (B₀ := ℓ)
      (P := pn) (Q := qn) hm hn hppos hcop hrho E r
    rw [hs1def]
    exact this
  have hcut : ∀ pt ∈ cutMons α ρ T k ℓ, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + (s₁ + 1) →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
    refine Shift.hcut_of_cutMons_shift (s₀ := s₁ + 1) (by omega) (le_of_lt hmn) hα1 hρ1 hρmn ?_
    intro r
    rw [hTdef]
    push_cast
    linarith
  exact excluded_of_cut_count (s₀ := s₁ + 1) hf hg hcA hcB hAg hBg hlone hkpos
    (by omega) le_rfl hgt (by omega) hslice hcut

/-! ### `hbig` is automatic once `16 ≤ p` -/

/-- With `u = ρℓ ≥ k-1` and `k ≥ 108`, the count condition of `excluded_of_cond1` reduces to
`(35/4)ku ≤ ((5/4)k - 21/4 + (16/9)u)^2`. -/
lemma core_ineq {k u : ℝ} (hk : 108 ≤ k) (hu : k - 1 ≤ u) :
    35 / 4 * k * u ≤ (5 / 4 * k - 21 / 4 + 16 / 9 * u) ^ 2 := by
  nlinarith [sq_nonneg (u - (k - 1)), mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ k),
    mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hu), sq_nonneg k, hu, hk,
    mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ u)]

/-- **The count condition of `excluded_of_cond1` holds whenever `16 ≤ p`.**  Only the lower half
of (1) is used: `ρℓ ≥ k - 1`.  `16 ≤ p` enters twice, as `α ≤ 35/32` and
`12(k-1)/p ≤ (3/4)(k-1)`, and `108 ≤ ℓ` as `24ρ ≤ (2/9)ρℓ`. -/
lemma big_of_p16 {k ℓ pn : ℕ} {ρ α : ℝ} (hl108 : 108 ≤ ℓ) (hk108 : 108 ≤ k) (hp16 : 16 ≤ pn)
    (hρ1 : (1 : ℝ) ≤ ρ) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ)) :
    0 < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)
      ∧ 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
        ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2 := by
  have hpR : (16 : ℝ) ≤ (pn : ℝ) := by exact_mod_cast hp16
  have hpR0 : (0 : ℝ) < (pn : ℝ) := by linarith
  have hkR : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108
  have hlR : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hρ0 : (0 : ℝ) ≤ ρ := by linarith
  -- `12 s₁ ≤ (3/4)(k-1)`
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub h1]; ring
  have hs1 : (((k - 1) / pn : ℕ) : ℝ) ≤ ((k : ℝ) - 1) / (pn : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := k - 1) (n := pn)
    rwa [hk1] at this
  have hs1le : 12 * (((k - 1) / pn : ℕ) : ℝ) ≤ 3 / 4 * ((k : ℝ) - 1) := by
    have h2 : ((k : ℝ) - 1) / (pn : ℝ) ≤ ((k : ℝ) - 1) / 16 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hpR
    linarith
  -- `24 ρ ≤ (2/9) ρ ℓ`
  have h24 : 24 * ρ ≤ 2 / 9 * (ρ * (ℓ : ℝ)) := by nlinarith [hρ0, hlR]
  -- the lower bound on the shrunk sum
  have hSlow : 5 / 4 * (k : ℝ) - 21 / 4 + 16 / 9 * (ρ * (ℓ : ℝ))
      ≤ 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ) := by
    nlinarith [hs1le, h24]
  have hu : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := hL
  have hpos0 : 0 < 5 / 4 * (k : ℝ) - 21 / 4 + 16 / 9 * (ρ * (ℓ : ℝ)) := by linarith
  refine ⟨by linarith, ?_⟩
  -- `8 α ≤ 35/4` and the core inequality
  have hα : α ≤ 35 / 32 := by
    rw [hαdef]
    have : 3 / (2 * (pn : ℝ)) ≤ 3 / 32 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hku : (0 : ℝ) ≤ (k : ℝ) * (ρ * (ℓ : ℝ)) := by nlinarith
  have hstep : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ)) ≤ 35 / 4 * (k : ℝ) * (ρ * (ℓ : ℝ)) := by
    nlinarith [hα, hku]
  have hcore := core_ineq (k := (k : ℝ)) (u := ρ * (ℓ : ℝ)) hkR hu
  nlinarith [hstep, hcore, hSlow, hpos0]

/-- **§3.1 under hypothesis (1), with nothing left to supply, for every `16 ≤ p`.**
`ρ = n/m = p/q` in lowest terms, `108 ≤ ℓ ≤ k`, the manuscript's window
`(k-1)/ℓ ≤ ρ < k/(ℓ-1)`, and `16 ≤ p`.  Every hypothesis of `excluded_of_cut_count` is
discharged inside, for the full `s₀ = ⌊(k-1)/p⌋ + 1`. -/
theorem excluded_of_cond1_p16 [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False := by
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hppos : 0 < pn := by omega
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρdef, le_div_iff₀ hqR]
    have : (qn : ℝ) ≤ (pn : ℝ) := by exact_mod_cast le_of_lt hqp
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  obtain ⟨hSpos, hbig⟩ :=
    big_of_p16 (k := k) (ℓ := ℓ) (pn := pn) (ρ := ρ) (α := 1 + 3 / (2 * (pn : ℝ)))
      hl108 hkN hp16 hρ1 rfl hL
  exact excluded_of_cond1 hf hg hcA hcB hAg hBg hlone (by omega) hq1 hqp hcop hl108 hlk hrho
    hA hB hρdef rfl (by linarith [hSpos]) hbig

end JSP773.DThm
