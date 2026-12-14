import JSP773.DTailExit
import JSP773.DFiniteDispatch
import JSP773.DTightLists

namespace JSP773.DShortTails
open JSP773.DSec1 JSP773.DFiniteSlope OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

def Rules (k ℓ : ℕ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (k-1)*m ≤ ℓ*n → (ℓ-1)*n < k*m →
    XCons1 (1:K) 1 k ℓ m n → False

private theorem halves {k ℓ : ℕ} (hl : 3 ≤ ℓ) (hk : ℓ < k) (rule : Rules k ℓ) :
    Both k ℓ := by
  classical
  constructor
  · refine ⟨fun D => ?_⟩
    let f := -(D.F + C 1)
    let g := -(D.G + C 1)
    have df : f.natDegree = D.F.natDegree := natDegree_neg_add_one _
    have dg : g.natDegree = D.G.natDegree := natDegree_neg_add_one _
    have hf : 1 ≤ f.natDegree := by rw [df]; exact D.degF_pos
    have hn : 1 ≤ g.natDegree := by rw [dg]; exact D.degF_pos.trans D.deg_le
    obtain ⟨t,lone⟩ := DUn.exists_tstar_marks D.symm_card
    have cons := xCons1_of_lone hf hn (one_ne_zero (α := K)) one_ne_zero lone
    rw [df,dg] at cons
    exact rule _ _ D.degF_pos (D.degF_pos.trans D.deg_le)
      D.lower_degree_bound (D.strict_degree_bound hl hk) cons
  · refine ⟨fun D => ?_⟩
    have hm := D.m_pos
    have hn := hm.trans D.m_le
    have cons : XCons1 (1:K) 1 k ℓ D.m D.n :=
      xCons1_two hm hn (by omega) (by omega) (toInt_natDegree hm D.degF)
        (toInt_natDegree hn D.degG) (toInt_eval_zero hm D.F0) (toInt_eval_zero hn D.G0)
        one_ne_zero one_ne_zero (hmatch_int_of_prod D.matching)
    exact rule _ _ hm hn
      (LCount.lower_bound_of_matching hm hn D.degF D.degG D.F0 D.G0 D.matching)
      (D.strict_bound_of_three hl hk) cons

private theorem cert_5_0 : Valid 5 5 3 0
    [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] (-6) (30) 96 := by decide +kernel

private theorem cert_5_1 : Valid 5 4 2 0
    [(0, 0), (1, 0), (2, 0), (3, 0), (3, 2), (4, 0), (4, 2)] (0) (5) 101 := by decide +kernel

private theorem cert_5_2 : Valid 5 3 1 0
    [(0, 0), (1, 0), (2, 0), (2, 2), (3, 0), (3, 2)] (2) (-6) 54 := by decide +kernel

theorem tail_5 {k : ℕ} (hk : 89 ≤ k) : Both k 5 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 5*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (88:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (-6:ℤ)*(((k:ℤ)-1)*m)+(30:ℤ)*n ≤ 96*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 3) lo hi cons cert_5_0 pos
  have h1 : (0:ℤ)*(((k:ℤ)-1)*m)+(5:ℤ)*n ≤ 101*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 2) lo hi cons cert_5_1 pos
  have h2 : (2:ℤ)*(((k:ℤ)-1)*m)+(-6:ℤ)*n ≤ 54*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_5_2 pos
  omega

private theorem cert_6_0 : Valid 6 4 2 0
    [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2), (3, 1), (4, 0), (4, 2)] (-3) (24) 131 := by decide +kernel

private theorem cert_6_1 : Valid 6 4 2 0
    [(0, 0), (1, 1), (2, 0), (2, 2), (3, 1), (4, 0), (4, 2)] (-1) (12) 101 := by decide +kernel

private theorem cert_6_2 : Valid 6 3 1 1
    [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)] (2) (-6) 73 := by decide +kernel

theorem tail_6 {k : ℕ} (hk : 84 ≤ k) : Both k 6 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 6*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (83:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (-3:ℤ)*(((k:ℤ)-1)*m)+(24:ℤ)*n ≤ 131*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 2) lo hi cons cert_6_0 pos
  have h1 : (-1:ℤ)*(((k:ℤ)-1)*m)+(12:ℤ)*n ≤ 101*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 2) lo hi cons cert_6_1 pos
  have h2 : (2:ℤ)*(((k:ℤ)-1)*m)+(-6:ℤ)*n ≤ 73*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_6_2 pos
  omega

private theorem cert_7_0 : Valid 7 3 1 0
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2)] (0) (8) 96 := by decide +kernel

private theorem cert_7_1 : Valid 7 3 1 0
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2), (3, 4)] (2) (-3) 121 := by decide +kernel

theorem tail_7 {k : ℕ} (hk : 80 ≤ k) : Both k 7 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 7*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (79:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(8:ℤ)*n ≤ 96*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_7_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(-3:ℤ)*n ≤ 121*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_7_1 pos
  omega

private theorem cert_8_0 : Valid 8 4 2 0
    [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2), (3, 1), (4, 0), (4, 2)] (-4) (40) 132 := by decide +kernel

private theorem cert_8_1 : Valid 8 3 1 1
    [(0, 1), (0, 3), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2), (3, 4)] (2) (-4) 121 := by decide +kernel

theorem tail_8 {k : ℕ} (hk : 85 ≤ k) : Both k 8 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 8*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (84:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (-4:ℤ)*(((k:ℤ)-1)*m)+(40:ℤ)*n ≤ 132*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 2) lo hi cons cert_8_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(-4:ℤ)*n ≤ 121*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_8_1 pos
  omega

private theorem cert_9_0 : Valid 9 4 2 0
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (3, 0), (3, 2), (4, 0), (4, 2)] (-5) (60) 205 := by decide +kernel

private theorem cert_9_1 : Valid 9 3 1 0
    [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 4)] (2) (-2) 150 := by decide +kernel

theorem tail_9 {k : ℕ} (hk : 87 ≤ k) : Both k 9 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 9*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (86:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (-5:ℤ)*(((k:ℤ)-1)*m)+(60:ℤ)*n ≤ 205*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 2) lo hi cons cert_9_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(-2:ℤ)*n ≤ 150*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_9_1 pos
  omega

private theorem cert_10_0 : Valid 10 3 1 1
    [(0, 1), (0, 3), (1, 0), (1, 2), (1, 4), (2, 1), (2, 3), (3, 0), (3, 2), (3, 4)] (1) (6) 150 := by decide +kernel

private theorem cert_10_1 : Valid 10 3 1 1
    [(0, 1), (0, 3), (1, 0), (1, 2), (1, 4), (2, 1), (2, 3), (2, 5), (3, 0), (3, 2), (3, 4)] (2) (0) 181 := by decide +kernel

theorem tail_10 {k : ℕ} (hk : 92 ≤ k) : Both k 10 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 10*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (91:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(6:ℤ)*n ≤ 150*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_10_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(0:ℤ)*n ≤ 181*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_10_1 pos
  omega

private theorem cert_11_0 : Valid 11 3 1 0
    [(0, 0), (0, 2), (0, 4), (1, 0), (1, 2), (1, 4), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 4)] (0) (24) 216 := by decide +kernel

private theorem cert_11_1 : Valid 11 3 1 0
    [(0, 0), (0, 2), (0, 4), (1, 0), (1, 2), (1, 4), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 4), (3, 6)] (2) (7) 253 := by decide +kernel

theorem tail_11 {k : ℕ} (hk : 97 ≤ k) : Both k 11 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 11*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (96:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(24:ℤ)*n ≤ 216*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_11_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(7:ℤ)*n ≤ 253*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_11_1 pos
  omega

private theorem cert_12_0 : Valid 12 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (2, 1), (2, 3), (2, 5), (3, 0), (3, 2), (3, 4)] (0) (24) 216 := by decide +kernel

private theorem cert_12_1 : Valid 12 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (2, 1), (2, 3), (2, 5), (3, 0), (3, 2), (3, 4), (3, 6)] (2) (6) 253 := by decide +kernel

private theorem cert_12_2 : Valid 12 3 1 1
    [(0, 1), (0, 3), (1, 0), (1, 2), (1, 4), (2, 1), (2, 3), (2, 5), (3, 0), (3, 2), (3, 4), (3, 6)] (3) (-10) 216 := by decide +kernel

theorem tail_12 {k : ℕ} (hk : 102 ≤ k) : Both k 12 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 12*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (101:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(24:ℤ)*n ≤ 216*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_12_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(6:ℤ)*n ≤ 253*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_12_1 pos
  have h2 : (3:ℤ)*(((k:ℤ)-1)*m)+(-10:ℤ)*n ≤ 216*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_12_2 pos
  omega

private theorem cert_13_0 : Valid 13 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 2), (1, 4), (1, 6), (2, 0), (2, 2), (2, 4), (2, 6), (3, 0), (3, 2), (3, 4), (3, 6)] (1) (32) 383 := by decide +kernel

private theorem cert_13_1 : Valid 13 3 1 0
    [(0, 0), (0, 2), (0, 4), (1, 0), (1, 2), (1, 4), (2, 0), (2, 2), (2, 4), (2, 6), (3, 0), (3, 2), (3, 4), (3, 6)] (2) (10) 294 := by decide +kernel

theorem tail_13 {k : ℕ} (hk : 108 ≤ k) : Both k 13 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 13*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (107:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(32:ℤ)*n ≤ 383*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_13_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(10:ℤ)*n ≤ 294*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_13_1 pos
  omega

private theorem cert_14_0 : Valid 14 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (1, 6), (2, 1), (2, 3), (2, 5), (3, 0), (3, 2), (3, 4), (3, 6)] (1) (22) 294 := by decide +kernel

private theorem cert_14_1 : Valid 14 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (1, 6), (2, 1), (2, 3), (2, 5), (2, 7), (3, 0), (3, 2), (3, 4), (3, 6)] (2) (14) 337 := by decide +kernel

private theorem cert_14_2 : Valid 14 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (1, 6), (2, 1), (2, 3), (2, 5), (2, 7), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (4) (-8) 383 := by decide +kernel

theorem tail_14 {k : ℕ} (hk : 113 ≤ k) : Both k 14 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 14*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (112:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(22:ℤ)*n ≤ 294*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_14_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(14:ℤ)*n ≤ 337*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_14_1 pos
  have h2 : (4:ℤ)*(((k:ℤ)-1)*m)+(-8:ℤ)*n ≤ 383*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_14_2 pos
  omega

private theorem cert_15_0 : Valid 15 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 2), (1, 4), (1, 6), (2, 0), (2, 2), (2, 4), (2, 6), (3, 0), (3, 2), (3, 4), (3, 6)] (0) (48) 384 := by decide +kernel

private theorem cert_15_1 : Valid 15 3 1 0
    [(0, 0), (0, 2), (0, 4), (1, 0), (1, 2), (1, 4), (1, 6), (2, 0), (2, 2), (2, 4), (2, 6), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (3) (4) 384 := by decide +kernel

theorem tail_15 {k : ℕ} (hk : 119 ≤ k) : Both k 15 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 15*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (118:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(48:ℤ)*n ≤ 384*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_15_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(4:ℤ)*n ≤ 384*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_15_1 pos
  omega

private theorem cert_16_0 : Valid 16 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 1), (2, 3), (2, 5), (2, 7), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (2) (30) 485 := by decide +kernel

private theorem cert_16_1 : Valid 16 3 1 1
    [(0, 1), (0, 3), (0, 5), (1, 0), (1, 2), (1, 4), (1, 6), (2, 1), (2, 3), (2, 5), (2, 7), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (3) (2) 384 := by decide +kernel

theorem tail_16 {k : ℕ} (hk : 124 ≤ k) : Both k 16 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 16*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (123:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (2:ℤ)*(((k:ℤ)-1)*m)+(30:ℤ)*n ≤ 485*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_16_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(2:ℤ)*n ≤ 384*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_16_1 pos
  omega

private theorem cert_17_0 : Valid 17 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (1) (60) 599 := by decide +kernel

private theorem cert_17_1 : Valid 17 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 2), (1, 4), (1, 6), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (2) (30) 486 := by decide +kernel

theorem tail_17 {k : ℕ} (hk : 131 ≤ k) : Both k 17 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 17*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (130:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(60:ℤ)*n ≤ 599*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_17_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(30:ℤ)*n ≤ 486*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_17_1 pos
  omega

private theorem cert_18_0 : Valid 18 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 1), (2, 3), (2, 5), (2, 7), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (1) (46) 486 := by decide +kernel

private theorem cert_18_1 : Valid 18 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (4) (8) 599 := by decide +kernel

theorem tail_18 {k : ℕ} (hk : 136 ≤ k) : Both k 18 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 18*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (135:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(46:ℤ)*n ≤ 486*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_18_0 pos
  have h1 : (4:ℤ)*(((k:ℤ)-1)*m)+(8:ℤ)*n ≤ 599*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_18_1 pos
  omega

private theorem cert_19_0 : Valid 19 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8)] (0) (80) 600 := by decide +kernel

private theorem cert_19_1 : Valid 19 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (3) (24) 600 := by decide +kernel

theorem tail_19 {k : ℕ} (hk : 142 ≤ k) : Both k 19 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 19*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (141:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(80:ℤ)*n ≤ 600*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_19_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(24:ℤ)*n ≤ 600*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_19_1 pos
  omega

private theorem cert_20_0 : Valid 20 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (2) (58) 725 := by decide +kernel

private theorem cert_20_1 : Valid 20 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (3) (22) 600 := by decide +kernel

theorem tail_20 {k : ℕ} (hk : 148 ≤ k) : Both k 20 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 20*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (147:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (2:ℤ)*(((k:ℤ)-1)*m)+(58:ℤ)*n ≤ 725*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_20_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(22:ℤ)*n ≤ 600*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_20_1 pos
  omega

private theorem cert_21_0 : Valid 21 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (1) (96) 863 := by decide +kernel

private theorem cert_21_1 : Valid 21 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (2) (58) 726 := by decide +kernel

theorem tail_21 {k : ℕ} (hk : 154 ≤ k) : Both k 21 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 21*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (153:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(96:ℤ)*n ≤ 863*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_21_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(58:ℤ)*n ≤ 726*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_21_1 pos
  omega

private theorem cert_22_0 : Valid 22 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (1) (78) 726 := by decide +kernel

private theorem cert_22_1 : Valid 22 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (4) (32) 863 := by decide +kernel

theorem tail_22 {k : ℕ} (hk : 160 ≤ k) : Both k 22 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 22*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (159:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(78:ℤ)*n ≤ 726*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_22_0 pos
  have h1 : (4:ℤ)*(((k:ℤ)-1)*m)+(32:ℤ)*n ≤ 863*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_22_1 pos
  omega

private theorem cert_23_0 : Valid 23 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10)] (0) (120) 864 := by decide +kernel

private theorem cert_23_1 : Valid 23 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (3) (52) 864 := by decide +kernel

theorem tail_23 {k : ℕ} (hk : 166 ≤ k) : Both k 23 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 23*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (165:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(120:ℤ)*n ≤ 864*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_23_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(52:ℤ)*n ≤ 864*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_23_1 pos
  omega

private theorem cert_24_0 : Valid 24 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (2) (94) 1013 := by decide +kernel

private theorem cert_24_1 : Valid 24 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (3) (50) 864 := by decide +kernel

theorem tail_24 {k : ℕ} (hk : 171 ≤ k) : Both k 24 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 24*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (170:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (2:ℤ)*(((k:ℤ)-1)*m)+(94:ℤ)*n ≤ 1013*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_24_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(50:ℤ)*n ≤ 864*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_24_1 pos
  omega

private theorem cert_25_0 : Valid 25 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (0, 12), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (1) (140) 1175 := by decide +kernel

private theorem cert_25_1 : Valid 25 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (2) (94) 1014 := by decide +kernel

theorem tail_25 {k : ℕ} (hk : 178 ≤ k) : Both k 25 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 25*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (177:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(140:ℤ)*n ≤ 1175*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_25_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(94:ℤ)*n ≤ 1014*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_25_1 pos
  omega

private theorem cert_26_0 : Valid 26 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (1) (118) 1014 := by decide +kernel

private theorem cert_26_1 : Valid 26 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (4) (64) 1175 := by decide +kernel

theorem tail_26 {k : ℕ} (hk : 183 ≤ k) : Both k 26 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 26*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (182:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(118:ℤ)*n ≤ 1014*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_26_0 pos
  have h1 : (4:ℤ)*(((k:ℤ)-1)*m)+(64:ℤ)*n ≤ 1175*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_26_1 pos
  omega

private theorem cert_27_0 : Valid 27 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (0, 12), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12)] (0) (168) 1176 := by decide +kernel

private theorem cert_27_1 : Valid 27 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (3) (88) 1176 := by decide +kernel

theorem tail_27 {k : ℕ} (hk : 189 ≤ k) : Both k 27 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 27*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (188:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (0:ℤ)*(((k:ℤ)-1)*m)+(168:ℤ)*n ≤ 1176*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_27_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(88:ℤ)*n ≤ 1176*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_27_1 pos
  omega

private theorem cert_28_0 : Valid 28 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (0, 13), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 14), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (2) (138) 1349 := by decide +kernel

private theorem cert_28_1 : Valid 28 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (3) (86) 1176 := by decide +kernel

theorem tail_28 {k : ℕ} (hk : 195 ≤ k) : Both k 28 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 28*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (194:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (2:ℤ)*(((k:ℤ)-1)*m)+(138:ℤ)*n ≤ 1349*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_28_0 pos
  have h1 : (3:ℤ)*(((k:ℤ)-1)*m)+(86:ℤ)*n ≤ 1176*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_28_1 pos
  omega

private theorem cert_29_0 : Valid 29 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (0, 12), (0, 14), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 14), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (2, 14), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (1) (192) 1535 := by decide +kernel

private theorem cert_29_1 : Valid 29 3 1 0
    [(0, 0), (0, 2), (0, 4), (0, 6), (0, 8), (0, 10), (0, 12), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8), (2, 10), (2, 12), (2, 14), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (2) (138) 1350 := by decide +kernel

theorem tail_29 {k : ℕ} (hk : 201 ≤ k) : Both k 29 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 29*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (200:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(192:ℤ)*n ≤ 1535*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_29_0 pos
  have h1 : (2:ℤ)*(((k:ℤ)-1)*m)+(138:ℤ)*n ≤ 1350*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_29_1 pos
  omega

private theorem cert_30_0 : Valid 30 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (0, 13), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 14), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14)] (1) (166) 1350 := by decide +kernel

private theorem cert_30_1 : Valid 30 3 1 1
    [(0, 1), (0, 3), (0, 5), (0, 7), (0, 9), (0, 11), (0, 13), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 14), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (2, 15), (3, 0), (3, 2), (3, 4), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14), (3, 16)] (4) (104) 1535 := by decide +kernel

theorem tail_30 {k : ℕ} (hk : 207 ≤ k) : Both k 30 := by
  apply halves (by decide) (by omega)
  intro m n hm hn lo hi cons
  have l : ((k:ℤ)-1)*m ≤ 30*(n:ℤ) := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : (206:ℤ)*m ≤ ((k:ℤ)-1)*m :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h0 : (1:ℤ)*(((k:ℤ)-1)*m)+(166:ℤ)*n ≤ 1350*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_30_0 pos
  have h1 : (4:ℤ)*(((k:ℤ)-1)*m)+(104:ℤ)*n ≤ 1535*m := by
    by_contra! pos
    rw [← mul_assoc] at pos
    exact list_exit hm hn (by omega) (by decide) rfl (by decide : 1 ≤ 1) lo hi cons cert_30_1 pos
  omega

theorem tails_closed : TailInputs where
  row_5 k hk := tail_5 (by omega)
  row_6 k hk := tail_6 (by omega)
  row_7 k hk := tail_7 (by omega)
  row_8 k hk := tail_8 (by omega)
  row_9 k hk := tail_9 (by omega)
  row_10 k hk := tail_10 (by omega)
  row_11 k hk := tail_11 (by omega)
  row_12 k hk := tail_12 (by omega)
  row_13 k hk := tail_13 (by omega)
  row_14 k hk := tail_14 (by omega)
  row_15 k hk := tail_15 (by omega)
  row_16 k hk := tail_16 (by omega)
  row_17 k hk := tail_17 (by omega)
  row_18 k hk := tail_18 (by omega)
  row_19 k hk := tail_19 (by omega)
  row_20 k hk := tail_20 (by omega)
  row_21 k hk := tail_21 (by omega)
  row_22 k hk := tail_22 (by omega)
  row_23 k hk := tail_23 (by omega)
  row_24 k hk := tail_24 (by omega)
  row_25 k hk := tail_25 (by omega)
  row_26 k hk := tail_26 (by omega)
  row_27 k hk := tail_27 (by omega)
  row_28 k hk := tail_28 (by omega)
  row_29 k hk := tail_29 (by omega)
  row_30 k hk := tail_30 (by omega)

end JSP773.DShortTails
