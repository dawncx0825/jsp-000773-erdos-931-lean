import JSP773.DDeltaColumns
import JSP773.DShiftTop
import JSP773.DFiniteSlope

namespace JSP773.DFiniteSlope
open JSP773.DDeltaCut JSP773.DSec1 Finset OAI.NumberTheory.Vojta.Unbounded.Four Polynomial
attribute [local instance] Classical.decEq

def Wins (k ℓ q : ℕ) : Prop := 3*fee (ℓ-1:ℕ) q < delta k (ℓ-1:ℕ)

private theorem winX {k ℓ q p m n : ℕ} (hl : 5 ≤ ℓ) (hh : ℓ ≤ 55) (hk : ℓ < k)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (lo : (k-1)*m ≤ ℓ*n) (hi : (ℓ-1)*n < k*m)
    (hq : 0 < q) (cop : Nat.Coprime p q) (eq : n*q = m*p)
    (cons : XCons1 (1:K) 1 k ℓ m n) (win : Wins k ℓ q) : False := by
  obtain ⟨A,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ℓ ≠ 0 by omega)
  unfold Wins at win
  rw [Nat.cast_succ] at win
  obtain ⟨u,hu⟩ := columns_of_delta (B := B) (K := A) (n := n) (by omega) (by omega) hm hq win
  exact shifted_cubic_X hm hn (by omega) lo hi hq cop eq cons hu

theorem exclude_delta {k ℓ q p : ℕ} (hl : 5 ≤ ℓ) (hh : ℓ ≤ 55) (hk : ℓ < k)
    (hq : 0 < q) (cop : Nat.Coprime p q) (win : Wins k ℓ q) :
    (∀ D : OnePoleData k ℓ, D.G.natDegree*q = D.F.natDegree*p → False) ∧
    (∀ D : TwoPoleData k ℓ, D.n*q = D.m*p → False) := by
  have hl3 : 3 ≤ ℓ := by omega
  constructor
  · intro D eq
    let f := -(D.F + C 1)
    let g := -(D.G + C 1)
    have df : f.natDegree = D.F.natDegree := natDegree_neg_add_one _
    have dg : g.natDegree = D.G.natDegree := natDegree_neg_add_one _
    have hf : 1 ≤ f.natDegree := by rw [df]; exact D.degF_pos
    have hn : 1 ≤ g.natDegree := by rw [dg]; exact D.degF_pos.trans D.deg_le
    obtain ⟨t,lone⟩ := DUn.exists_tstar_marks D.symm_card
    have cons := xCons1_of_lone hf hn (one_ne_zero (α := K)) one_ne_zero lone
    rw [df,dg] at cons
    exact winX hl hh hk D.degF_pos (D.degF_pos.trans D.deg_le)
      D.lower_degree_bound (D.strict_degree_bound hl3 hk) hq cop eq cons win
  · intro D eq
    have hm := D.m_pos
    have hn := hm.trans D.m_le
    have cons : XCons1 (1:K) 1 k ℓ D.m D.n :=
      xCons1_two hm hn (by omega) (by omega) (toInt_natDegree hm D.degF)
        (toInt_natDegree hn D.degG) (toInt_eval_zero hm D.F0) (toInt_eval_zero hn D.G0)
        one_ne_zero one_ne_zero (hmatch_int_of_prod D.matching)
    exact winX hl hh hk hm hn
      (LCount.lower_bound_of_matching hm hn D.degF D.degG D.F0 D.G0 D.matching)
      (D.strict_bound_of_three hl3 hk) hq cop eq cons win

theorem win_from {a k ℓ q Q : ℕ} (hl : 5 ≤ ℓ) (lo : a ≤ k) (hq : 0 < q) (hQ : Q ≤ q)
    (ok : 0 < delta a (ℓ-1:ℕ) ∧ threshold (ℓ-1:ℕ) (delta a (ℓ-1:ℕ)) = Q) :
    Wins k ℓ q := by
  have h1 := (fee_lt_iff (B := ((ℓ-1:ℕ):ℤ)) (q := q) (by omega) (by omega) ok.1).mpr
    (show threshold (ℓ-1:ℕ) (delta a (ℓ-1:ℕ)) ≤ (q:ℤ) by omega)
  refine h1.trans_le ?_
  unfold delta
  have hx : 0 ≤ ((ℓ-1:ℕ):ℤ)/2-1 := by omega
  have := mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ k by omega) hx
  omega

end JSP773.DFiniteSlope
