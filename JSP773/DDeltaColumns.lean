import JSP773.DUni42
import JSP773.DFeeSum

namespace JSP773.DDeltaCut
open Finset JSP773.DSec1

private def num (B : ℕ) (z : ℕ × ℕ) := (z.1*B+z.2)/2
private abbrev Y (B : ℕ) := shLay B B 3

private def Layout (B : ℕ) : Prop :=
  (Y B).card = 2*B ∧ (Y B).image (num B) = range (2*B) ∧
  (∀ z ∈ Y B, shJ B 3 1 z.1 z.2 = 2*(B:ℤ)-1-2*num B z) ∧
  (∑ z ∈ Y B, shJ B 3 1 z.1 z.2) = 0 ∧
  (∑ z ∈ Y B, ((z.1:ℤ)-1)) = (B:ℤ) - (B:ℤ)%2

private instance (B : ℕ) : Decidable (Layout B) := by unfold Layout; infer_instance

private lemma numbering {B : ℕ} (h : Layout B) : Set.InjOn (num B) (Y B) := by
  apply card_image_iff.mp
  rw [h.2.1, card_range, h.1]

private lemma same {B q : ℕ} (h : Layout B) {z z' : ℕ × ℕ}
    (hz : z ∈ Y B) (hz' : z' ∈ Y B)
    (e : shBin B 3 1 q z = shBin B 3 1 q z') :
    num B z % q = num B z' % q := by
  unfold shBin shMod at e
  rw [h.2.2.1 z hz,h.2.2.1 z' hz'] at e
  push_cast at e
  have e' : (2*(B:ℤ)-1-2*num B z) ≡ (2*(B:ℤ)-1-2*num B z') [ZMOD 2*(q:ℤ)] := e
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp e'
  have hh : (num B z:ℤ) ≡ (num B z':ℤ) [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-d, by linarith only [hd]⟩
  have hk : (num B z:ℤ) % q = (num B z':ℤ) % q := hh
  exact_mod_cast hk

private lemma feeBound {B q : ℕ} (h : Layout B) (c : ℤ) :
    ((shFib B 3 1 q B c).card.choose 2:ℤ) ≤
    ∑ z ∈ shFib B 3 1 q B c, ((num B z/q:ℕ):ℤ) := by
  let X := shFib B 3 1 q B c
  have sub : X ⊆ Y B := filter_subset _ _
  let key : ℕ × ℕ → ℤ := fun z => -(num B z:ℤ)
  have inj : ∀ z ∈ X, ∀ z' ∈ X, key z = key z' → z = z' := by
    intro z hz z' hz' he
    apply numbering h (sub hz) (sub hz')
    unfold key at he
    omega
  rw [← sum_topRk X key inj, Nat.cast_sum]
  refine sum_le_sum fun z hz => ?_
  have eq : ∀ a ∈ X, num B a % q = num B z % q := by
    intro a ha
    exact same h (sub ha) (sub hz) ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  have aux : ∀ a ∈ X, ∀ b ∈ X, num B a/q = num B b/q → num B a = num B b := by
    intro a ha b hb he
    have ea := Nat.div_add_mod (num B a) q
    rw [he,eq a ha,← eq b hb,Nat.div_add_mod] at ea
    exact ea.symm
  have le : topRk X key z ≤ (range (num B z/q)).card := by
    apply card_le_card_of_injOn (fun a => num B a/q)
    · intro a ha
      obtain ⟨ha',hlt⟩ := mem_filter.mp ha
      unfold key at hlt
      have lt : num B a < num B z := by omega
      exact mem_range.mpr (lt_of_le_of_ne (Nat.div_le_div_right lt.le)
        (fun e => lt.ne (aux a ha' z hz e)))
    · intro a ha b hb he
      have ha' := (mem_filter.mp ha).1
      have hb' := (mem_filter.mp hb).1
      exact numbering h (sub ha') (sub hb') (aux a ha' b hb' he)
  rw [card_range] at le
  exact_mod_cast le

private lemma money {B q K m n : ℕ} (h : Layout B) (hm : 0 < m) (hq : 0 < q) :
    m * ((((B:ℤ)-B%2)*K-2*B)-3*fee B q) ≤
    (m:ℤ)*layTot K B m n 3 1 1 B q := by
  let G := shBin B 3 1 q
  let bins := (Y B).image G
  have maps : ∀ z ∈ Y B, G z ∈ bins := fun _ hz => mem_image_of_mem G hz
  let V := fun z : ℕ × ℕ => shV K B m n 3 1 1 z.1 z.2
  let U := fun z : ℕ × ℕ => ((num B z/q:ℕ):ℤ)
  have su : ∑ z ∈ Y B, U z = fee B q := by
    rw [← sum_fee B q hq, ← h.2.1, sum_image (numbering h)]
  have sv : ∑ z ∈ Y B, V z = m * (((B:ℤ)-B%2)*K-2*B) := by
    have sr := h.2.2.2.2
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h.1] at sr
    push_cast at sr
    unfold V shV
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, sum_const,
      nsmul_eq_mul, h.2.2.2.1, h.1]
    push_cast
    rw [show (∑ x ∈ Y B, (x.1:ℤ)) = (B:ℤ) - (B:ℤ)%2 + 2*B by omega]
    ring
  have total : ∑ z ∈ Y B, (V z - 3*m*U z) =
      m * ((((B:ℤ)-B%2)*K-2*B)-3*fee B q) := by
    rw [sum_sub_distrib, ← mul_sum, su,sv]
    ring
  rw [← total, ← sum_fiberwise_of_maps_to maps]
  refine le_trans ?_ (layTot_ge hm maps (shFib B 3 1 q B) (fun _ _ => Subset.rfl))
  refine sum_le_sum fun c _ => ?_
  rw [sum_sub_distrib, ← mul_sum]
  apply sub_le_sub_left
  have hc : (shC 3 1 1:ℤ) = 3 := by decide
  rw [hc]
  exact mul_le_mul_of_nonneg_left (feeBound h c) (by positivity)

private lemma overflow {B q K m n : ℕ} (h : Layout B) (hm : 0 < m) (hq : 0 < q)
    (win : 3*fee B q < delta ((K:ℤ)+1) B) :
    ∃ u, Erows K B u B 3 1 1 < (shCols K B m n 3 1 1 u B q).card := by
  have hh : (Hc B B:ℤ) = (B:ℤ)/2 + 1 := by unfold Hc; omega
  have id : ((B:ℤ)-B%2)*K-2*B-3*fee B q =
      ((K:ℤ)+1)*Hc B B + delta ((K:ℤ)+1) B - 3*fee B q := by
    rw [hh]
    unfold delta
    have hp : (B:ℤ)%2 = B - 2*((B:ℤ)/2) := by omega
    rw [hp]; ring
  have hi := money (K := K) (n := n) h hm hq
  rw [id] at hi
  have lt : ((K:ℤ)+1)*Hc B B < (layTot K B m n 3 1 1 B q:ℤ) :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le (mul_lt_mul_of_pos_left (by omega)
      (show (0:ℤ) < m by exact_mod_cast hm)) hi) (by positivity)
  have hn : (K+1)*Hc B B < layTot K B m n 3 1 1 B q := by exact_mod_cast lt
  rw [← scount_pair, ← Hc_sum_parity K, add_mul] at hn
  by_cases he : Hc K 0 * Hc B B < scount K B m n 3 1 1 0 B q
  · exact ⟨0, by rw [Erows_311, card_shCols]; exact he⟩
  · exact ⟨1, by rw [Erows_311, card_shCols]; omega⟩

private lemma layout4 : Layout 4 := by decide +kernel
private lemma layout5 : Layout 5 := by decide +kernel
private lemma layout6 : Layout 6 := by decide +kernel
private lemma layout7 : Layout 7 := by decide +kernel
private lemma layout8 : Layout 8 := by decide +kernel
private lemma layout9 : Layout 9 := by decide +kernel
private lemma layout10 : Layout 10 := by decide +kernel
private lemma layout11 : Layout 11 := by decide +kernel
private lemma layout12 : Layout 12 := by decide +kernel
private lemma layout13 : Layout 13 := by decide +kernel
private lemma layout14 : Layout 14 := by decide +kernel
private lemma layout15 : Layout 15 := by decide +kernel
private lemma layout16 : Layout 16 := by decide +kernel
private lemma layout17 : Layout 17 := by decide +kernel
private lemma layout18 : Layout 18 := by decide +kernel
private lemma layout19 : Layout 19 := by decide +kernel
private lemma layout20 : Layout 20 := by decide +kernel
private lemma layout21 : Layout 21 := by decide +kernel
private lemma layout22 : Layout 22 := by decide +kernel
private lemma layout23 : Layout 23 := by decide +kernel
private lemma layout24 : Layout 24 := by decide +kernel
private lemma layout25 : Layout 25 := by decide +kernel
private lemma layout26 : Layout 26 := by decide +kernel
private lemma layout27 : Layout 27 := by decide +kernel
private lemma layout28 : Layout 28 := by decide +kernel
private lemma layout29 : Layout 29 := by decide +kernel
private lemma layout30 : Layout 30 := by decide +kernel
private lemma layout31 : Layout 31 := by decide +kernel
private lemma layout32 : Layout 32 := by decide +kernel
private lemma layout33 : Layout 33 := by decide +kernel
private lemma layout34 : Layout 34 := by decide +kernel
private lemma layout35 : Layout 35 := by decide +kernel
private lemma layout36 : Layout 36 := by decide +kernel
private lemma layout37 : Layout 37 := by decide +kernel
private lemma layout38 : Layout 38 := by decide +kernel
private lemma layout39 : Layout 39 := by decide +kernel
private lemma layout40 : Layout 40 := by decide +kernel
private lemma layout41 : Layout 41 := by decide +kernel
private lemma layout42 : Layout 42 := by decide +kernel
private lemma layout43 : Layout 43 := by decide +kernel
private lemma layout44 : Layout 44 := by decide +kernel
private lemma layout45 : Layout 45 := by decide +kernel
private lemma layout46 : Layout 46 := by decide +kernel
private lemma layout47 : Layout 47 := by decide +kernel
private lemma layout48 : Layout 48 := by decide +kernel
private lemma layout49 : Layout 49 := by decide +kernel
private lemma layout50 : Layout 50 := by decide +kernel
private lemma layout51 : Layout 51 := by decide +kernel
private lemma layout52 : Layout 52 := by decide +kernel
private lemma layout53 : Layout 53 := by decide +kernel
private lemma layout54 : Layout 54 := by decide +kernel

/-- All shifted cells have 5 ≤ ℓ ≤ 55. The odd-J layers have v = B mod 2. -/
theorem columns_of_delta {K B m n q : ℕ} (lo : 4 ≤ B) (hi : B ≤ 54)
    (hm : 0 < m) (hq : 0 < q) (win : 3*fee B q < delta ((K:ℤ)+1) B) :
    ∃ u, Erows K B u B 3 1 1 < (shCols K B m n 3 1 1 u B q).card := by
  refine overflow ?_ hm hq win
  interval_cases B
  · exact layout4
  · exact layout5
  · exact layout6
  · exact layout7
  · exact layout8
  · exact layout9
  · exact layout10
  · exact layout11
  · exact layout12
  · exact layout13
  · exact layout14
  · exact layout15
  · exact layout16
  · exact layout17
  · exact layout18
  · exact layout19
  · exact layout20
  · exact layout21
  · exact layout22
  · exact layout23
  · exact layout24
  · exact layout25
  · exact layout26
  · exact layout27
  · exact layout28
  · exact layout29
  · exact layout30
  · exact layout31
  · exact layout32
  · exact layout33
  · exact layout34
  · exact layout35
  · exact layout36
  · exact layout37
  · exact layout38
  · exact layout39
  · exact layout40
  · exact layout41
  · exact layout42
  · exact layout43
  · exact layout44
  · exact layout45
  · exact layout46
  · exact layout47
  · exact layout48
  · exact layout49
  · exact layout50
  · exact layout51
  · exact layout52
  · exact layout53
  · exact layout54

end JSP773.DDeltaCut
