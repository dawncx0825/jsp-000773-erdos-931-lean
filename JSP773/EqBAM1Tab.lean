import JSP773.EqBAM1Wt
import JSP773.Cert.EqBAM1Data

/-!
# Appendix A §4 for `4 ≤ k ≤ 12`: the nine weight rows

The nine rows of the table in Appendix A §4 (spread over the grid levels in
`JSP773/Cert/EqBAM1Data.lean`) are fed into `Cfg.false_of_weights`.  Inequality (1) is checked by
the kernel for `q ≤ 10`, exactly as in `verify_931_boundary.py`; `q ≥ 11` follows from
`R a ≤ 11 · A b` and the linear term alone.  Inequality (2) is a numeric check on the row sums;
its slacks, after multiplying by `k - 1`, are `0, 0, 6, 4, 4, 3, 2, 5, 2`, matching the source.
-/

noncomputable section

namespace JSP773.EqBA1

open Finset

namespace Cfg

variable {ι : Type*}

/-! ### Reading the Boolean certificates -/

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

/-! ### Row sums -/

private lemma sum_range_getD (l : List ℕ) : ∑ a ∈ range l.length, l.getD a 0 = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
      ring

private lemma sum_range_getD_rat (l : List ℕ) :
    ∑ a ∈ range l.length, ((l.getD a 0 : ℕ) : ℚ) = ((l.sum : ℕ) : ℚ) := by
  rw [← sum_range_getD l]
  exact (Nat.cast_sum _ _).symm

/-! ### From the certificates to inequality (1) -/

private lemma one_of_chk {k : ℕ} {W A B R : List ℕ} {D : ℕ}
    (hWlen : W.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (hAlen : A.length = k) (hRlen : R.length = k) :
    ∀ a < k, ∀ b < k, ∀ q : ℕ, 1 ≤ q →
      ((R.getD a 0 : ℕ) : ℚ) ≤ ((A.getD b 0 : ℕ) : ℚ) * q
        + ((B.getD a 0 : ℕ) : ℚ) * (wt k a / (q * wt k b)) ^ 2
        + (if (k - 1).choose a = q * (k - 1).choose b then (D : ℚ) else 0) := by
  intro a ha b hb q hq
  have hWa : wt k a = ((W.getD a 0 : ℕ) : ℚ) := by rw [wt, hW a ha]
  have hWb : wt k b = ((W.getD b 0 : ℕ) : ℚ) := by rw [wt, hW b hb]
  have hvpos : 0 < W.getD b 0 := by rw [hW b hb]; exact Nat.choose_pos (by omega)
  have hindeq : ((k - 1).choose a = q * (k - 1).choose b)
      ↔ (W.getD a 0 = q * W.getD b 0) := by rw [hW a ha, hW b hb]
  -- the `Nat` inequality, from the certificate (`q ≤ 10`) or the linear term (`q ≥ 11`)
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
  -- clear denominators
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

/-! ### The nine rows -/

private lemma false_of_table {k m n : ℕ} (C : Cfg ι k m n)
    (W A B R : List ℕ) (D : ℕ)
    (hWlen : W.length = k) (hAlen : A.length = k) (hBlen : B.length = k) (hRlen : R.length = k)
    (hW : ∀ a < k, W.getD a 0 = (k - 1).choose a)
    (hApos : ∀ b < k, 0 < A.getD b 0)
    (hchk : Tab.chkAll W A B R D = true) (htail : Tab.chkTail A R = true)
    (h2 : 2 * (D : ℚ) * ((k : ℚ) - 1)
      ≤ ((k : ℚ) - 1) * (((R.sum : ℕ) : ℚ) - ((B.sum : ℕ) : ℚ)) - (k : ℚ) * ((A.sum : ℕ) : ℚ)) :
    False := by
  refine C.false_of_weights (fun b => ((A.getD b 0 : ℕ) : ℚ)) (fun a => ((B.getD a 0 : ℕ) : ℚ))
    (fun a => ((R.getD a 0 : ℕ) : ℚ)) (D : ℚ) ?_ (fun a _ => by positivity) (by positivity)
    (one_of_chk hWlen hW hchk htail hAlen hRlen) ?_
  · intro b hb; exact_mod_cast hApos b hb
  · have eR : ∑ a ∈ range k, ((R.getD a 0 : ℕ) : ℚ) = ((R.sum : ℕ) : ℚ) := by
      rw [← hRlen]; exact sum_range_getD_rat R
    have eB : ∑ a ∈ range k, ((B.getD a 0 : ℕ) : ℚ) = ((B.sum : ℕ) : ℚ) := by
      rw [← hBlen]; exact sum_range_getD_rat B
    have eA : ∑ b ∈ range k, ((A.getD b 0 : ℕ) : ℚ) = ((A.sum : ℕ) : ℚ) := by
      rw [← hAlen]; exact sum_range_getD_rat A
    rw [eR, eB, eA]
    exact h2

/-- **Appendix A §4**, the table rows: the extremal configuration is impossible for
`4 ≤ k ≤ 12`. -/
theorem false_table {k m n : ℕ} (C : Cfg ι k m n) (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : False := by
  interval_cases k
  · exact false_of_table C Tab.W4 Tab.A4 Tab.B4 Tab.R4 Tab.D4 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk4 Tab.tail4 (by norm_num [Tab.R4, Tab.B4, Tab.A4, Tab.D4])
  · exact false_of_table C Tab.W5 Tab.A5 Tab.B5 Tab.R5 Tab.D5 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk5 Tab.tail5 (by norm_num [Tab.R5, Tab.B5, Tab.A5, Tab.D5])
  · exact false_of_table C Tab.W6 Tab.A6 Tab.B6 Tab.R6 Tab.D6 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk6 Tab.tail6 (by norm_num [Tab.R6, Tab.B6, Tab.A6, Tab.D6])
  · exact false_of_table C Tab.W7 Tab.A7 Tab.B7 Tab.R7 Tab.D7 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk7 Tab.tail7 (by norm_num [Tab.R7, Tab.B7, Tab.A7, Tab.D7])
  · exact false_of_table C Tab.W8 Tab.A8 Tab.B8 Tab.R8 Tab.D8 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk8 Tab.tail8 (by norm_num [Tab.R8, Tab.B8, Tab.A8, Tab.D8])
  · exact false_of_table C Tab.W9 Tab.A9 Tab.B9 Tab.R9 Tab.D9 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk9 Tab.tail9 (by norm_num [Tab.R9, Tab.B9, Tab.A9, Tab.D9])
  · exact false_of_table C Tab.W10 Tab.A10 Tab.B10 Tab.R10 Tab.D10 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk10 Tab.tail10 (by norm_num [Tab.R10, Tab.B10, Tab.A10, Tab.D10])
  · exact false_of_table C Tab.W11 Tab.A11 Tab.B11 Tab.R11 Tab.D11 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk11 Tab.tail11 (by norm_num [Tab.R11, Tab.B11, Tab.A11, Tab.D11])
  · exact false_of_table C Tab.W12 Tab.A12 Tab.B12 Tab.R12 Tab.D12 rfl rfl rfl rfl (by decide)
      (by decide) Tab.chk12 Tab.tail12 (by norm_num [Tab.R12, Tab.B12, Tab.A12, Tab.D12])

end Cfg

end JSP773.EqBA1
