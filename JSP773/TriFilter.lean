import JSP773.TriC4Base

/-! Filter the expansion table by label *before* row aggregation.
Filtering commutes with scaling and truncation. For a label in range the
weighted sum on every row is unchanged, so the soundness argument can
use the smaller table throughout. -/
namespace JSP773.TriC1
open JSP773.TriC0

private lemma grp_scale (a b : Nat) (s : Bool) (m : Nat) (l : List Ent) :
    scaleEnts s m (filterGrp a b l) = filterGrp a b (scaleEnts s m l) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [scaleEnts, filterGrp]
    split <;> simp only [scaleEnts, ih]

private lemma grp_cap (a b cap : Nat) (l : List Ent) :
    filterCap cap (filterGrp a b l) = filterGrp a b (filterCap cap l) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.sp ≤ cap <;> by_cases g : (a ≤ e.grp && e.grp < b) = true <;>
      simp only [filterCap, filterGrp, h, g, Bool.false_eq_true, ite_true, ite_false, ih]

private lemma grp_rows (a b : Nat) (u v : Bool) (f g : List Nat) (cap : Nat)
    (js : List Jet) (rs : List (List Row)) (ls : List (List Ent)) :
    rowsET u v f g cap js rs (ls.map (filterGrp a b)) =
      (rowsET u v f g cap js rs ls).map (filterGrp a b) := by
  induction js generalizing rs ls with
  | nil => simp [rowsET]
  | cons j js ih =>
    cases rs with
    | nil => simp [rowsET]
    | cons r rs =>
      cases ls with
      | nil => simp [rowsET]
      | cons l ls =>
        simp only [List.map_cons, rowsET]
        split <;> simp only [List.map_cons, grp_cap, grp_scale, ih]

variable {c : Cert}

private lemma grp_result {a b code cap : Nat} (pT qT : List Nat) (ha : a ≤ code) (hb : code < b)
    (ls : List (List Ent)) (hs : ∀ l ∈ ls, ∀ e ∈ l, EntOK' c cap e) :
    denK (wtψ code pT qT) (normEnts (mergeAll (ls.map (filterGrp a b)))) =
      denK (wtψ code pT qT) (normEnts (mergeAll ls)) ∧
    ∀ e ∈ normEnts (mergeAll (ls.map (filterGrp a b))), EntOK' c cap e := by
  constructor
  · rw [denK_normEnts, denK_normEnts, denK_mergeAll, denK_mergeAll, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun l hl => denK_filterGrp pT qT ha hb l (hs l hl))
  · refine mem_normEnts (entOK'_shapeInv c cap) _ (mem_mergeAll (entOK'_shapeInv c cap) _ ?_)
    intro l hl e he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact hs m hm e (mem_filterGrp _ _ _ he)

theorem blockFilter_sound (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y p q g0 g1 : Nat) (D₁ D₂ : List Nat)
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w) (hcapge : c.w - X - Y - 1 ≤ capT)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (small : List (List Ent)) (ht : Ltab.map (filterGrp g0 g1) = small)
    (hblk : blockOKT c small centF centG X Y = true)
    (hg0 : g0 ≤ codeOf c D₁ D₂) (hg1 : codeOf c D₁ D₂ < g1)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  have wf := wf_of_certWF hWF
  by_cases hlab : LabOK c D₁ ∧ LabOK c D₂
  swap
  · exact specCoef_eq_zero_of_lab wf centF centG X Y p q hlab
  obtain ⟨hlab₁, hlab₂⟩ := hlab
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hpX : p ≤ X * p := Nat.le_mul_of_pos_left p hX
  have hqY : q ≤ Y * q := Nat.le_mul_of_pos_left q hY
  have hcomm : X * p + Y * q = p * X + q * Y := by ring
  have hXY : X + Y < c.w := by omega
  have hcap : D₁.sum + D₂.sum ≤ c.w - X - Y - 1 := by omega
  have hguard : (X == 0 || Y == 0 || decide (c.w ≤ X + Y)) = false := by
    have h1 : (X == 0) = false := by simp; omega
    have h2 : (Y == 0) = false := by simp; omega
    have h3 : decide (c.w ≤ X + Y) = false := by simp; omega
    rw [h1, h2, h3]
    rfl
  rw [blockOKT, hguard, ite_eq_right (show ¬(false = true) by simp)] at hblk
  have hmem : (p, q) ∈ pqList c.w X Y := mem_pqList hp hq (by omega) (by omega) (by omega)
  have hpq := (List.all_eq_true.1 hblk) (p, q) hmem
  subst small
  let f := facTab centF c.s c.A X c.w
  let g := facTab centG c.t0 c.B Y c.w
  have hs : ∀ l ∈ rowsET centF centG f g (c.w - X - Y - 1) c.jets c.rows Ltab,
      ∀ e ∈ l, EntOK' c capT e := by
    rw [hL]
    exact entOK'_rowsET wf two centF centG f g capT _ hcapT _ _ wf.jets
  obtain ⟨hd,he⟩ := grp_result (powList p c.w) (powList q c.w) hg0 hg1 _ hs
  rw [← denK_blockE_eq_spec wf two Ltab capT hL hcapT centF centG X Y p q (c.w - X - Y - 1)
      hlab₁ hlab₂ hcap hcapge hone, buildET, ← hd]
  refine scan_match_sound wf (X * p + Y * q) _ _ hlab₁ hlab₂ (by omega) hcapT (by omega) _
    (normEnts_norm _) he (fun e0 rest hE => ?_)
  rw [buildET, grp_rows, hE] at hpq
  exact hpq

#print axioms blockFilter_sound
end JSP773.TriC1

namespace JSP773.TriC4
open JSP773.TriC0 JSP773.TriC1

abbrev MarkBlock := Bool × Bool × Nat × Nat

/-- A block excludes all coefficients in its allowed weight range. -/
def Cleared (c : Cert) (b : MarkBlock) : Prop :=
  ∀ (p q : Nat) (D₁ D₂ : List Nat),
    1 ≤ b.2.2.1 → 1 ≤ b.2.2.2 → 1 ≤ p → 1 ≤ q →
    p * b.2.2.1 + q * b.2.2.2 + D₁.sum + D₂.sum < c.w →
    specCoef c b.1 b.2.1 b.2.2.1 b.2.2.2 p q D₁ D₂ = 0

def ClearedList (c : Cert) (bs : List MarkBlock) := ∀ b ∈ bs, Cleared c b

theorem from_all {c : Cert} {tab : List (List Ent)} {cap : Nat}
    (hw : certWF c = true) (ht : tab = expandAll true c.shF c.shG cap c.jets)
    (hc : cap < c.w) {bs : List MarkBlock} (ok : bs.all (blockOKA c true tab cap) = true) :
    ClearedList c bs := by
  rintro ⟨u,v,X,Y⟩ hb p q D₁ D₂ hX hY hp hq htr
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  change p * X + q * Y + D₁.sum + D₂.sum < c.w at htr
  have h : blockOKA1 c true tab cap u v X Y = true := List.all_eq_true.mp ok _ hb
  unfold blockOKA1 at h
  split at h
  · exact block_sound c true tab cap u v X Y p q D₁ D₂ hw ht hc (by assumption) hX hY hp hq
      (by simp) h htr
  · exact block_sound c true _ (capOf c X Y) u v X Y p q D₁ D₂ hw rfl
      (by unfold capOf; omega) (le_refl _) hX hY hp hq (by simp) h htr

theorem cleared_step {c : Cert} {l : List MarkBlock} {a b N : Nat} (hN : a + b = N)
    (h₁ : ClearedList c (l.take a)) (h₂ : ClearedList c ((l.drop a).take b)) :
    ClearedList c (l.take N) := by
  subst N
  intro x hx
  rw [List.take_add, List.mem_append] at hx
  exact hx.elim (h₁ x) (h₂ x)

theorem cleared_done {c : Cert} {l : List MarkBlock} {N : Nat}
    (h : ClearedList c (l.take N)) (hl : l.length ≤ N) : ClearedList c l := by
  rwa [List.take_of_length_le hl] at h

theorem cleared_slice {c : Cert} {l : List MarkBlock} {b : MarkBlock}
    (heq : l = [b]) (h : Cleared c b) : ClearedList c l := by
  subst l
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem ecode_bound {o top : Nat} (sh : List Nat)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ o → sh.getD (i-1) 0 ≤ top)
    (ds : List Nat) (hl : ∀ i ∈ ds, 1 ≤ i ∧ i ≤ o) : ecode sh ds ≤ top * ds.sum := by
  induction ds with
  | nil => simp [ecode]
  | cons i ds ih =>
    obtain ⟨hi, hi'⟩ := hl i (by simp)
    have hle : top ≤ top * i := Nat.le_mul_of_pos_right top hi
    rw [ecode, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add ((h i hi hi').trans hle) (ih fun a ha => hl a (by simp [ha]))

end JSP773.TriC4
