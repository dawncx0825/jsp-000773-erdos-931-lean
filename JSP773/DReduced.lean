import JSP773.DShiftTop
import JSP773.DShiftFast

noncomputable section
namespace JSP773.DSec1
open Polynomial Finset JSP773.Strict
variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

private def rotateC (z : ℕ × ℕ × ℕ) := (z.2.1,z.2.2,z.1)
private def rotateB (z : ℕ × ℕ × ℕ) := (z.2.2,z.1,z.2.1)

private lemma boundX {A B m n q u v w x : ℕ} (hw : (w=3 ∧ x=1) ∨ (w=4 ∧ x=2)) (hm : 1 ≤ m)
    (lo : A*m ≤ (B+1)*n) (hi : B*n < (A+1)*m)
    {z : ℕ × ℕ × ℕ} (hz : z ∈ shCols A B m n w x 1 u v q) :
    z.2.1 < A+1 := by
  have l : (A:ℤ)*m ≤ ((B:ℤ)+1)*n := by exact_mod_cast lo
  have h : (B:ℤ)*n < ((A:ℤ)+1)*m := by exact_mod_cast hi
  have hp := shCols_pos hm hz
  have hr := shCols_r_le hz
  by_contra! hh
  have g : ((A:ℤ)+1)*m ≤ (z.2.1:ℤ)*m := by exact_mod_cast Nat.mul_le_mul_right m hh
  have b : 0 ≤ (z.2.2:ℤ)*n := by positivity
  have pm : (0:ℤ) < m := by exact_mod_cast hm
  have pn : (0:ℤ) ≤ n := by positivity
  unfold slackT at hp
  generalize z.1 = r at hr hp
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases r <;> norm_num at hp <;> linarith only [hp,h,l,g,b,pm,pn]


/-- Compute the columns only at the reduced slope. Transfer the tie condition
    and the strict margin by multiplying the two slack values across. -/
theorem reduced_shift_X {A B m n q p u v w x : ℕ}
    (hw : (w=3 ∧ x=1) ∨ (w=4 ∧ x=2)) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hb : 0 < B) (lo : A*q ≤ (B+1)*p) (hi : B*p < (A+1)*q)
    (hq : 0 < q) (hp : 0 < p) (cop : Nat.Coprime p q) (eq : n*q = m*p)
    (cons : XCons1 (1:𝕜) 1 (A+1) (B+1) m n)
    (win : Hn (A+1) u * Hn (B+1) (v+B*w) < scountF A B q p w x 1 u v q) : False := by
  classical
  let C := shCols A B q p w x 1 u v q
  let S := C.image rotateC
  have box : ∀ z ∈ S, z.1 < A+1 ∧ z.2.1 < B := by
    intro z hz
    obtain ⟨x',hx,rfl⟩ := mem_image.mp hz
    exact ⟨boundX hw hq lo hi hx,shCols_b_lt hx⟩
  have hr : ∀ z ∈ S, z.2.2 ≤ w := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact shCols_r_le hx
  have hu : ∀ z ∈ S, (z.1+(A+1-1)*z.2.2)%2 = u%2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact shCols_parX hx
  have hv : ∀ z ∈ S, (z.2.1+(B+1-1)*z.2.2)%2 = (v+B*w)%2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h1 := shCols_parY hx
    have h2 : B*(w-x.1) + B*x.1 = B*w := by rw [← Nat.mul_add, Nat.sub_add_cancel (shCols_r_le hx)]
    change (x.2.2+B*x.1)%2 = (v+B*w)%2
    omega
  have count : Hn (A+1) u * Hn (B+1) (v+B*w) < S.card := by
    have hi' : Function.Injective rotateC := Function.LeftInverse.injective (g := rotateB) (fun _ => rfl)
    rw [show S.card = C.card from card_image_of_injective _ hi']
    unfold C
    rw [card_shCols_fast _ _ _ _ _ _ _ _ _ _ hp hq]
    exact win
  have hx : 1 ≤ x := by omega
  have hw' : x + 1 + 1 = w := by omega
  obtain ⟨R,hR,ne,hT,supp⟩ := centeredTop (1:𝕜) 1 hm hn (Nat.succ_pos A) hb
    hx (le_refl 1) hw' S box hr hu hv count
  refine topX w x 1 1 hx le_rfl le_rfl (by omega) (by omega) (by omega)
    hm hn one_ne_zero one_ne_zero (Ag := A) rfl cons (Nat.succ_pos A) hb
    (.inl le_rfl) hR ne hT (fun a b r h => ⟨(supp a b r h).1,(supp a b r h).2.1⟩) ?_
  intro a b r hr0 ne0 maxr i lt
  let z := (r,a,b)
  let G := C.filter fun z' => slackT A B m n w x 1 z' = slackT A B m n w x 1 z
  have inv : ∀ y ∈ S, rotateB y ∈ C := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hx
  have hz : z ∈ G := mem_filter.mpr ⟨inv (a,b,r)
    ((supp a b r ne0).2.2 (fun a' b' h => maxr a' b' r hr0 h)),rfl⟩
  have trans : ∀ y, (q : ℤ) * slackT A B m n w x 1 y = (m : ℤ) * slackT A B q p w x 1 y := by
    intro y
    have e : (n:ℤ)*q = (m:ℤ)*p := by exact_mod_cast eq
    unfold slackT
    linear_combination (((w:ℤ)-y.1-1)*B-1-y.2.2) * e
  have ht : ∀ y ∈ G, ∀ z' ∈ G, slackT A B q p w x 1 y = slackT A B q p w x 1 z' := by
    intro y hy z' hz'
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
    rw [← trans, ← trans, (mem_filter.mp hy).2, (mem_filter.mp hz').2]
  have mg := shifted_margin hq hq cop (show p*q = q*p from Nat.mul_comm ..)
    (G := G) (filter_subset _ _) ht hz
  have le : i < G.card := by
    refine lt_of_lt_of_le lt (card_le_card_of_injOn rotateB ?_ ?_)
    · intro y hy
      obtain ⟨box',hyne,hye⟩ := mem_filter.mp hy
      have yr := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp box').2).2)
      refine mem_filter.mpr ⟨inv y ((supp _ _ _ hyne).2.2 ?_),?_⟩
      · intro a' b' h
        exact (maxr a' b' y.2.2 yr h).trans_eq hye.symm
      · have es := (expo_eq_iff_slack_eq hm hn (x := x) (y := 1)
          (by omega : x ≤ w) (by omega) (p := y) (q := (a,b,r)) yr hr0).mp hye
        rw [slack_eq_slackT,slack_eq_slackT] at es
        exact es
    · exact (show Function.Injective rotateB from
        Function.LeftInverse.injective (g := rotateC) (fun _ => rfl)).injOn
  rw [slack_eq_slackT]
  have hc : shC w x 1 = w := by unfold shC; omega
  rw [hc] at mg
  rw [show w+1-1=w by omega]
  push_cast
  have em : (i:ℤ) ≤ (G.card:ℤ)-1 := by omega
  have tt := mul_le_mul_of_nonneg_right em (show (0:ℤ) ≤ (w:ℤ)*q by positivity)
  have hh : (i:ℤ)*w*q < slackT A B q p w x 1 z := by linarith only [tt,mg]
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ q by positivity)
  rw [show (r,a,b) = z from rfl, trans]
  have pm : (0:ℤ) < m := by omega
  convert mul_lt_mul_of_pos_left hh pm using 1
  ring

end JSP773.DSec1
