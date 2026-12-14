import JSP773.DReduced
import JSP773.DShort

namespace JSP773.DFiniteSlope
open JSP773.DSec1 JSP773.DDeltaCut Finset Polynomial OAI.NumberTheory.Vojta.Unbounded.Four
attribute [local instance] Classical.decEq

/-- An explicit check for the finite exceptions. Entries are (q,p), in pole order. -/
def complete (k ℓ : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let B := ℓ-1
  let d := delta k B
  decide (0 < d) &&
    (List.range (threshold B d).toNat).all fun q =>
      let a := (k-1)*q/ℓ
      let b := k*q/B
      (List.range (b+1-a)).all fun i =>
        let p := a+i
        decide (1 ≤ q ∧ q < p ∧ Nat.Coprime p q ∧ (k-1)*q ≤ p*ℓ ∧ p*B < k*q ∧
          2*p*ℓ < 48*p+12*q+3*ℓ → (q,p) ∈ xs)

def Removed (k ℓ q p : ℕ) : Prop :=
  ¬Ranked k ℓ p q →
    (∀ D : OnePoleData k ℓ, D.G.natDegree*q = D.F.natDegree*p → False) ∧
    (∀ D : TwoPoleData k ℓ, D.n*q = D.m*p → False)

theorem replayCell {k ℓ : ℕ} (hl : 5 ≤ ℓ) (xs : List (ℕ × ℕ))
    (full : complete k ℓ xs = true)
    (remove : ∀ q p, (q,p) ∈ xs → Removed k ℓ q p) : ShortNeed k ℓ := by
  intro q p mem h
  apply remove
  simp only [residual, mem_filter, mem_product, mem_range, mem_Ico] at mem
  obtain ⟨⟨_,hq,_⟩,hp,co,lo,hi,h9⟩ := mem
  simp only [complete, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at full
  have hq' : q < (threshold (ℓ-1:ℕ) (delta k (ℓ-1:ℕ))).toNat := by
    have hn := mt (fee_lt_iff (B := (ℓ-1:ℕ)) (q := q) (by omega) (by omega) full.1).mpr
      (not_lt.mpr h)
    omega
  have ha : (k-1)*q/ℓ ≤ p := by
    exact (Nat.div_le_div_right lo).trans (by rw [Nat.mul_div_cancel _ (by omega : 0 < ℓ)])
  have hb := (Nat.le_div_iff_mul_le (by omega : 0 < ℓ-1)).mpr hi.le
  have out := full.2 q hq' (p-((k-1)*q/ℓ)) (by omega)
  rw [Nat.add_sub_of_le ha] at out
  exact out ⟨hq,hp,co,lo,hi,h9⟩

theorem removeRank {k ℓ q p : ℕ} (r : Ranked k ℓ p q) : Removed k ℓ q p :=
  fun h => (h r).elim

theorem removeCount {A B q p : ℕ} (w x u v : ℕ)
    (good : 3 ≤ B+1 ∧ B+1 < A+1 ∧ 0 < q ∧ 0 < p ∧ Nat.Coprime p q ∧
      A*q ≤ p*(B+1) ∧ p*B < (A+1)*q ∧ ((w=3 ∧ x=1) ∨ (w=4 ∧ x=2)))
    (win : Hn (A+1) u * Hn (B+1) (v+B*w) < scountF A B q p w x 1 u v q) :
    Removed (A+1) (B+1) q p := by
  obtain ⟨hl,hk,hq,hp,cop,lo,hi,hw⟩ := good
  have out : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n*q=m*p → XCons1 (1:K) 1 (A+1) (B+1) m n → False :=
    fun _ _ hm hn eq cons => reduced_shift_X hw hm hn (by omega) (by rwa [Nat.mul_comm (B+1)])
      (by rwa [Nat.mul_comm B]) hq hp cop eq cons win
  intro _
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
    exact out _ _ D.degF_pos (D.degF_pos.trans D.deg_le) eq cons
  · intro D eq
    have hm := D.m_pos
    have hn := hm.trans D.m_le
    exact out _ _ hm hn eq (xCons1_two hm hn (by omega) (by omega) (toInt_natDegree hm D.degF)
      (toInt_natDegree hn D.degG) (toInt_eval_zero hm D.F0) (toInt_eval_zero hn D.G0)
      one_ne_zero one_ne_zero (hmatch_int_of_prod D.matching))

#check replayCell
#print axioms replayCell
#check removeCount
#print axioms removeCount
#check reduced_shift_X
#print axioms reduced_shift_X
end JSP773.DFiniteSlope
