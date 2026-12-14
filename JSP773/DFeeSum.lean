import JSP773.DDeltaCut

namespace JSP773.DDeltaCut
open Finset

private lemma blocks (q h : ℕ) (hq : 0 < q) :
    2 * (∑ i ∈ range (q*h), ((i/q:ℕ):ℤ)) = (q:ℤ)*h*(h-1:ℤ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add]
    have sm : (∑ i ∈ range q, (((q*h+i)/q:ℕ):ℤ)) = (q:ℤ)*h := by
      calc
        _ = ∑ _i ∈ range q, (h:ℤ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
        _ = _ := by simp
    rw [sm, mul_add, ih]
    push_cast
    ring

theorem sum_fee (B q : ℕ) (hq : 0 < q) :
    (∑ i ∈ range (2*B), ((i/q:ℕ):ℤ)) = fee B q := by
  let h := 2*B/q
  let t := 2*B%q
  have e : q*h+t = 2*B := Nat.div_add_mod (2*B) q
  have ht : t < q := Nat.mod_lt _ hq
  have sm : (∑ i ∈ range t, (((q*h+i)/q:ℕ):ℤ)) = (t:ℤ)*h := by
    calc
      _ = ∑ _i ∈ range t, (h:ℤ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt ((mem_range.mp hi).trans ht), add_zero]
      _ = _ := by simp
  have he : (h:ℤ) = 2*(B:ℤ)/q := by unfold h; push_cast; rfl
  have te : (t:ℤ) = 2*(B:ℤ)-h*q := by
    have ee : (q:ℤ)*h+t=2*B := by exact_mod_cast e
    linarith
  have split : (∑ i ∈ range (2*B), ((i/q:ℕ):ℤ)) =
      (∑ i ∈ range (q*h), ((i/q:ℕ):ℤ)) + (t:ℤ)*h := by
    rw [← e, sum_range_add, sm]
  have even := show 2*((h:ℤ)*(h-1:ℤ)/2) = (h:ℤ)*(h-1:ℤ) from by
    have hm : (h:ℤ)*(h-1:ℤ)%2 = 0 := by
      rw [Int.mul_emod, Int.sub_emod]
      rcases show (h:ℤ)%2 = 0 ∨ (h:ℤ)%2 = 1 by omega with z|z <;> rw [z] <;> norm_num
    omega
  rw [split,te]
  unfold fee
  dsimp only
  rw [← he]
  have em := congrArg (fun x : ℤ => (q:ℤ)*x) even
  linarith only [blocks q h hq, em]

end JSP773.DDeltaCut
