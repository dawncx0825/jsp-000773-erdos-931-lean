import JSP773.DShiftTop
import JSP773.DFiniteSlope

namespace JSP773.DShortTails
open Finset JSP773.DSec1 Polynomial OAI.NumberTheory.Vojta.Unbounded.Four
attribute [local instance] Classical.decEq

private lemma width {k ℓ m n w x : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hl : 1 ≤ ℓ) (hw : x+1+1 = w) (hx : 1 ≤ x)
    (lo : (k-1)*m ≤ ℓ*n) (hi : (ℓ-1)*n < k*m)
    {z : ℕ × ℕ × ℕ} (hr : z.2.2 ≤ w) (pos : 0 < slack k ℓ m n w x 1 z) :
    z.1 < k := by
  have l : ((k:ℤ)-1)*m ≤ (ℓ:ℤ)*n := by
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]; exact_mod_cast lo
  have h : ((ℓ:ℤ)-1)*n < (k:ℤ)*m := by
    rw [show (ℓ:ℤ)-1 = ((ℓ-1:ℕ):ℤ) by omega]; exact_mod_cast hi
  by_contra! bad
  have g : (k:ℤ)*m ≤ (z.1:ℤ)*m := by exact_mod_cast Nat.mul_le_mul_right m bad
  have b : 0 ≤ (z.2.1:ℤ)*n := by positivity
  have pm : (0:ℤ) < m := by exact_mod_cast hm
  have pn : (0:ℤ) < n := by exact_mod_cast hn
  have xm := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ x by omega) pm.le
  subst w
  unfold slack at pos
  push_cast at pos
  by_cases e : z.2.2 ≤ x+1
  · have p := mul_le_mul_of_nonneg_right h.le (show 0 ≤ (x:ℤ)+1-z.2.2 by omega)
    have r : 0 ≤ (z.2.2:ℤ)*m := by positivity
    linarith only [pos,p,r,g,b,pn]
  · rw [show (z.2.2:ℤ) = x+1+1 by omega] at pos
    linarith only [pos,l,xm,pm,g,b]

set_option maxRecDepth 4096 in
private lemma no_class {k ℓ m n w x v u : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hw : x+1+1 = w) (hx : 1 ≤ x)
    (lo : (k-1)*m ≤ ℓ*n) (hi : (ℓ-1)*n < k*m)
    (cons : XCons1 (1:K) 1 k ℓ m n)
    {S : Finset (ℕ × ℕ)} {idx : ℕ → ℕ → ℕ}
    (valid : ∀ t ∈ S, t.1 ≤ w ∧ t.2 < 100 ∧ (t.2+(ℓ-1)*t.1)%2 = v%2)
    (inj : ∀ t ∈ S, ∀ s ∈ S, idx t.1 t.2 = idx s.1 s.2 → t = s)
    (count : Hn k u * Hn ℓ v < (colsOf k ℓ m n w x 1 w idx S u).card) : False := by
  let M := colsOf k ℓ m n w x 1 w idx S u
  have box : ∀ z ∈ M, z.1 < k ∧ z.2.1 < 100 := by
    intro z hz
    obtain ⟨hr,hb,_⟩ := valid _ (colsOf_layer hz)
    exact ⟨width hm hn hk hl hw hx lo hi hr
      (lt_of_le_of_lt (by positivity) (colsOf_cut hm hz)),hb⟩
  have hr : ∀ z ∈ M, z.2.2 ≤ w := fun _ hz => (valid _ (colsOf_layer hz)).1
  have hv : ∀ z ∈ M, (z.2.1+(ℓ-1)*z.2.2)%2 = v%2 :=
    fun _ hz => (valid _ (colsOf_layer hz)).2.2
  obtain ⟨R,hR,ne,hT,supp⟩ := centeredTop (1:K) 1 hm hn hk (by decide : 0 < 100)
    hx le_rfl hw M box hr (fun _ hz => colsOf_par hz) hv count
  refine topX w x 1 1 hx le_rfl le_rfl (by omega) (by omega) (by omega)
    hm hn one_ne_zero one_ne_zero (Ag := k-1) (by omega) cons hk (by decide : 0 < 100)
    (.inl le_rfl) hR ne hT (fun a b r h => ⟨(supp a b r h).1,(supp a b r h).2.1⟩) ?_
  intro a b r hr0 ne0 maxr i lt
  by_contra! bad
  rw [Nat.add_sub_cancel] at bad
  let G := (range k ×ˢ (range 100 ×ˢ range (w+1))).filter fun z =>
    (R z.1 z.2.1).coeff z.2.2 ≠ 0 ∧ expo k ℓ m n w z = expo k ℓ m n w (a,b,r)
  have mem : ∀ z ∈ G, z ∈ M := by
    intro z hz
    obtain ⟨box',zne,ze⟩ := mem_filter.mp hz
    simp only [mem_product,mem_range] at box'
    have zr : z.2.2 ≤ w := Nat.le_of_lt_succ box'.2.2
    exact (supp _ _ _ zne).2.2 fun i' j' h => (maxr i' j' z.2.2 zr h).trans_eq ze.symm
  have le : G.card ≤ (range i).card := by
    apply card_le_card_of_injOn (fun z => idx z.2.2 z.2.1)
    · intro z hz
      have hc := colsOf_cut hm (mem z hz)
      have he := (expo_eq_iff_slack_eq hm hn (x := x) (y := 1)
        (by omega) (by omega) (p := z) (q := (a,b,r)) (hr _ (mem z hz)) hr0).mp
          (mem_filter.mp hz).2.2
      rw [he] at hc
      apply mem_range.mpr
      by_contra! h
      have ge : i*w*m ≤ w*idx z.2.2 z.2.1*m :=
        Nat.mul_le_mul_right _ (by rw [Nat.mul_comm i]; exact Nat.mul_le_mul_left _ h)
      exact (not_lt.mpr (show ((i*w*m:ℕ):ℤ) ≤ ↑(w*idx z.2.2 z.2.1*m) by exact_mod_cast ge))
        (hc.trans_le bad)
    · intro z hz z' hz' e
      have ep := inj _ (colsOf_layer (mem z hz)) _ (colsOf_layer (mem z' hz')) e
      have er : z.2.2 = z'.2.2 := congrArg Prod.fst ep
      have eb : z.2.1 = z'.2.1 := congrArg Prod.snd ep
      have same := (mem_filter.mp hz).2.2.trans (mem_filter.mp hz').2.2.symm
      unfold expo at same
      rw [er,eb] at same
      have ea : z.1 = z'.1 := Nat.eq_of_mul_eq_mul_right hm (by omega)
      exact Prod.ext ea (Prod.ext eb er)
  rw [card_range] at le
  exact (not_lt.mpr le) lt

def idxL (L : List (ℕ × ℕ)) (r b : ℕ) := L.idxOf (r,b)
def ca (x : ℕ) (t : ℕ × ℕ) : ℤ := (t.1:ℤ)-x
def cb (ℓ w : ℕ) (t : ℕ × ℕ) : ℤ := ((w:ℤ)-t.1-1)*((ℓ:ℤ)-1)-1-t.2
def cc (w x : ℕ) (L : List (ℕ × ℕ)) (t : ℕ × ℕ) : ℤ := x+(w:ℤ)*idxL L t.1 t.2

def Valid (ℓ w x v : ℕ) (L : List (ℕ × ℕ)) (a b c : ℤ) : Prop :=
  (∀ t ∈ L.toFinset, t.1 ≤ w ∧ t.2 < 100 ∧ (t.2+(ℓ-1)*t.1)%2 = v%2) ∧
  (∀ t ∈ L.toFinset, ∀ s ∈ L.toFinset, idxL L t.1 t.2 = idxL L s.1 s.2 → t = s) ∧
  (∑ t ∈ L.toFinset, ca x t) - (Hn ℓ v:ℤ) = a ∧
  (∑ t ∈ L.toFinset, cb ℓ w t) = b ∧
  (∑ t ∈ L.toFinset, cc w x L t) + (Hn ℓ v:ℤ) = c

instance (ℓ w x v : ℕ) (L : List (ℕ × ℕ)) (a b c : ℤ) :
    Decidable (Valid ℓ w x v L a b c) := by unfold Valid; infer_instance

theorem list_exit {k ℓ m n w x v : ℕ} {L : List (ℕ × ℕ)} {a b c : ℤ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hw : x+1+1 = w) (hx : 1 ≤ x)
    (lo : (k-1)*m ≤ ℓ*n) (hi : (ℓ-1)*n < k*m)
    (cons : XCons1 (1:K) 1 k ℓ m n) (good : Valid ℓ w x v L a b c)
    (win : c*m < a*((k:ℤ)-1)*m+b*n) : False := by
  obtain ⟨valid,inj,ha,hb,hc⟩ := good
  let S := L.toFinset
  let Q := layerQ k ℓ m n w x 1 w (idxL L)
  have sq : ∑ t ∈ S, Q t =
      (∑ t ∈ S, ca x t)*((k:ℤ)-1)*m + (∑ t ∈ S, cb ℓ w t)*n -
      (∑ t ∈ S, cc w x L t)*m := by
    simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Q, layerQ, slack,ca,cb,cc]
    push_cast
    ring
  have bound : ((k:ℤ)*Hn ℓ v)*m < ∑ t ∈ S, Q t := by
    rw [sq]
    rw [← ha,← hb,← hc] at win
    unfold S
    linarith only [win]
  have count : k*Hn ℓ v < ∑ t ∈ S, layerCnt m (Q t) := by
    have hh := lt_of_mul_lt_mul_right (bound.trans_le
      (sum_layerQ_le hm k ℓ n w x 1 w (idxL L) S)) (by positivity)
    exact_mod_cast hh
  unfold Q at count
  rw [← colsOf_card_add, show k * Hn ℓ v = Hn k 0 * Hn ℓ v + Hn k 1 * Hn ℓ v by rw [← add_mul,Hn_add]] at count
  by_cases g : Hn k 0 * Hn ℓ v < (colsOf k ℓ m n w x 1 w (idxL L) S 0).card
  · exact no_class hm hn hk hl hw hx lo hi cons valid inj g
  · have z : Hn k 1 * Hn ℓ v < (colsOf k ℓ m n w x 1 w (idxL L) S 1).card := by omega
    exact no_class hm hn hk hl hw hx lo hi cons valid inj z

end JSP773.DShortTails
