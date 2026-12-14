import JSP773.TriC1Agg

/-!
# Appendix C (k = ℓ = 3): the soundness bridge for the `marks` certificate (task T8)

**The aggregated checker of `JSP773.TriC0` returning `true` implies the per-term specification.**

`blockOKT` / `blockOKG` / `chunkOKT` evaluate, for one level pair `(r, h)` and one `(X, Y)`, a
heavily rearranged form of the quantity `specCoef` of plan_C §1.4 step 4: the rows are aggregated
by `k` first (stage 0), the label expansion of each `B_k` is taken from a table hoisted out of the
block (stage 1) and truncated, the contributions are merged into one key-sorted list, and the
`(p, q)`-evaluation is a single scan (stage 2).  The theorems below turn a `decide +kernel` run of
those checkers into the linear identities `specCoef … = 0` that the Appendix C maths needs.

Main results:
* `block_sound` — one block, a table built at any `capT` admitting the block's truncation;
* `blockG_sound` — the same for the `grp`-segmented `blockOKG` (the layout `sample_C.md` §4.3
  recommends for keeping each `decide +kernel` inside its memory budget);
* `marks_sound` — the statement frozen in `sample_C.md` §4.2, `capT = capMax c`;
* `marks_sound_chunk` — `chunkOKT`, one declaration for a list of blocks.

All computations below are checked in Lean.  `maxHeartbeats` is lifted only in the
machine-generated §4.1 certificate files (`JSP773/Cert/R1623*`); that removes the kernel's time
budget and changes nothing the kernel checks, so it affects neither `#print axioms` nor what the
certificates establish.
-/

namespace JSP773.TriC1

open JSP773.TriC0

variable {c : Cert}

/-! ## Reading `checkScan` -/

/-- The weight `checkScan` gives an entry when scanning the class `g`. -/
def φScan (w lim : Nat) (pT qT : List Nat) (g : Nat) (e : Ent) : Int :=
  if e.grp = g then
    (if lim + e.sp < w then ((e.p : Int) - e.n) * ((pT.getD e.u2 0 * qT.getD e.v2 0 : Nat) : Int)
      else 0)
  else 0

/-- **`checkScan` checks every label class.**  A `true` means that each maximal run of equal `grp`
sums to zero, hence that the whole class does — no sortedness of `E` is needed. -/
lemma checkScan_sound (w lim : Nat) (pT qT : List Nat) :
    ∀ (L : List Ent), NormL L → ∀ (g P N : Nat), checkScan w lim pT qT L g P N = true →
      ∀ g' : Nat, (if g' = g then ((P : Int) - N) else 0) + sumBy (φScan w lim pT qT g') L = 0
  | [], _, g, P, N, h, g' => by
    have hPN : P = N := by simpa [checkScan] using h
    rw [sumBy_nil, add_zero, hPN]
    split <;> simp
  | e :: es, hN, g, P, N, h, g' => by
    have hNes : NormL es := fun y hy => hN y (by simp [hy])
    have hNe : e.p = 0 ∨ e.n = 0 := hN e (by simp)
    rw [checkScan] at h
    rw [sumBy_cons, φScan]
    split at h
    · -- the entry continues the current run
      rename_i hgrp
      have hgrp' : e.grp = g := by simpa using hgrp
      split at h
      · rename_i hlt
        rw [if_pos hlt]
        split at h
        · rename_i hn
          have hn' : e.n = 0 := by simpa using hn
          have IH := checkScan_sound w lim pT qT es hNes g _ N h g'
          by_cases hg' : g' = g
          · rw [if_pos hg'] at IH
            rw [if_pos hg', if_pos (hgrp'.trans hg'.symm), hn']
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
            linarith [IH]
        · rename_i hn
          have hp' : e.p = 0 := hNe.resolve_right (by simpa using hn)
          have IH := checkScan_sound w lim pT qT es hNes g P _ h g'
          by_cases hg' : g' = g
          · rw [if_pos hg'] at IH
            rw [if_pos hg', if_pos (hgrp'.trans hg'.symm), hp']
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
            linarith [IH]
      · rename_i hlt
        rw [if_neg hlt]
        have IH := checkScan_sound w lim pT qT es hNes g P N h g'
        by_cases hg' : g' = g
        · rw [if_pos hg'] at IH
          rw [if_pos hg', if_pos (hgrp'.trans hg'.symm)]
          linarith [IH]
        · rw [if_neg hg'] at IH
          rw [if_neg hg', if_neg (fun hc => hg' (hc.symm.trans hgrp'))]
          linarith [IH]
    · -- the run ends here: the accumulated run had to be zero
      rename_i hgrp
      have hgrp' : ¬ e.grp = g := by simpa using hgrp
      split at h
      · rename_i hPN
        have hPN' : P = N := by simpa using hPN
        have hfirst : (if g' = g then ((P : Int) - N) else 0) = 0 := by
          rw [hPN']
          split <;> simp
        rw [hfirst, zero_add]
        split at h
        · rename_i hlt
          rw [if_pos hlt]
          split at h
          · rename_i hn
            have hn' : e.n = 0 := by simpa using hn
            have IH := checkScan_sound w lim pT qT es hNes e.grp _ 0 h g'
            by_cases hg' : g' = e.grp
            · rw [if_pos hg'] at IH
              rw [if_pos hg'.symm, hn']
              push_cast at IH ⊢
              linarith [IH]
            · rw [if_neg hg'] at IH
              rw [if_neg (fun hc => hg' hc.symm)]
              linarith [IH]
          · rename_i hn
            have hp' : e.p = 0 := hNe.resolve_right (by simpa using hn)
            have IH := checkScan_sound w lim pT qT es hNes e.grp 0 _ h g'
            by_cases hg' : g' = e.grp
            · rw [if_pos hg'] at IH
              rw [if_pos hg'.symm, hp']
              push_cast at IH ⊢
              linarith [IH]
            · rw [if_neg hg'] at IH
              rw [if_neg (fun hc => hg' hc.symm)]
              linarith [IH]
        · rename_i hlt
          rw [if_neg hlt]
          have IH := checkScan_sound w lim pT qT es hNes e.grp 0 0 h g'
          by_cases hg' : g' = e.grp
          · rw [if_pos hg'] at IH
            rw [if_pos hg'.symm]
            push_cast at IH ⊢
            linarith [IH]
          · rw [if_neg hg'] at IH
            rw [if_neg (fun hc => hg' hc.symm)]
            linarith [IH]
      · exact absurd h (by simp)

/-! ## The invariant of the merged list of a block -/

/-- Every entry of the merged list `E` of a block is the entry of some label pair.  (The bidegree
`(u, v)` varies with the `B_k` the entry came from, so only the label data survives.) -/
def EntOK' (c : Cert) (cap : Nat) (e : Ent) : Prop :=
  ∃ D₁ D₂ : List Nat, LabOK c D₁ ∧ LabOK c D₂ ∧ D₁.sum + D₂.sum ≤ cap ∧
    e.grp = codeOf c D₁ D₂ ∧ e.sp = D₁.sum + D₂.sum ∧
    e.u2 < 32 ∧ e.v2 < 32 ∧ e.key = e.grp * 1024 + e.u2 * 32 + e.v2

lemma entOK'_shapeInv (c : Cert) (cap : Nat) : ShapeInv (EntOK' c cap) := by
  rintro x e hs ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨D₁, D₂, h1, h2, h3, by rw [hs.grp, h4], by rw [hs.sp, h5], by rw [hs.u2]; exact h6,
    by rw [hs.v2]; exact h7, by rw [hs.key, h8, hs.grp, hs.u2, hs.v2]⟩

lemma entOK'_of_entOK {cap u0 v0 n₁ n₂ : Nat} (hu : u0 < 32) (hv : v0 < 32) {e : Ent}
    (h : EntOK c cap u0 v0 n₁ n₂ e) : EntOK' c cap e := by
  obtain ⟨D₁, D₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨D₁, D₂, h1, h2, h3, h6, h7, by omega, by omega, h10⟩

/-- The key splits into `(grp, u₂, v₂)`. -/
lemma entOK'_key {cap : Nat} {e : Ent} (h : EntOK' c cap e) :
    e.key / 1024 = e.grp ∧ e.key / 32 % 32 = e.u2 ∧ e.key % 32 = e.v2 := by
  obtain ⟨-, -, -, -, -, -, h6, h7, h8⟩ := h
  exact ⟨by omega, by omega, by omega⟩

/-- `checkScan`'s per-entry weight is the key-indexed weight, on a list of well-formed entries
whose target class is not truncated away. -/
lemma sumBy_eq_denK (hWF : WF c) {capT lim : Nat} (pT qT : List Nat) {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ capT)
    (hcapT : capT < c.w) (htr : lim + (D₁.sum + D₂.sum) < c.w) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK' c capT e) →
      sumBy (φScan c.w lim pT qT (codeOf c D₁ D₂)) L = denK (wtψ (codeOf c D₁ D₂) pT qT) L
  | [], _ => by simp
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK' c capT y := fun y hy => hL y (by simp [hy])
    have he := hL e (by simp)
    obtain ⟨E₁, E₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ := he
    obtain ⟨k1, k2, k3⟩ := entOK'_key (hL e (by simp))
    rw [sumBy_cons, denK_cons, sumBy_eq_denK hWF pT qT hlab₁ hlab₂ hsum hcapT htr es hes,
      φScan, wtψ, k1, k2, k3]
    by_cases hg : e.grp = codeOf c D₁ D₂
    · obtain ⟨p1, p2⟩ := codeOf_inj hWF h1 h2 hlab₁ hlab₂ (by omega) (by omega) (h4 ▸ hg)
      have hsp : e.sp = D₁.sum + D₂.sum := by
        rw [h5, p1.sum_eq, p2.sum_eq]
      rw [if_pos hg, if_pos (by omega : lim + e.sp < c.w), if_pos hg]
      ring
    · rw [if_neg hg, if_neg hg]
      ring

/-- Restricting to a range of label classes keeps the class under study. -/
lemma denK_filterGrp {capT g g0 g1 : Nat} (pT qT : List Nat) (hg0 : g0 ≤ g) (hg1 : g < g1) :
    ∀ L : List Ent, (∀ e ∈ L, EntOK' c capT e) →
      denK (wtψ g pT qT) (filterGrp g0 g1 L) = denK (wtψ g pT qT) L
  | [], _ => rfl
  | e :: es, hL => by
    have hes : ∀ y ∈ es, EntOK' c capT y := fun y hy => hL y (by simp [hy])
    obtain ⟨k1, -, -⟩ := entOK'_key (hL e (by simp))
    rw [filterGrp]
    split
    · rename_i hk
      rw [denK_cons, denK_cons, denK_filterGrp pT qT hg0 hg1 es hes]
    · rename_i hk
      rw [denK_filterGrp pT qT hg0 hg1 es hes, denK_cons]
      have hz : wtψ g pT qT e.key = 0 := by
        rw [wtψ, if_neg]
        rw [k1]
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        omega
      rw [hz]
      ring

/-! ## The merged list of a block -/

lemma entOK'_rowsET (hWF : WF c) (two : Bool) (centF centG : Bool) (fTab gTab : List Nat)
    (capT cap : Nat) (hcapT : capT < c.w) :
    ∀ (js : List Jet) (rss : List (List Row)), (∀ j ∈ js, jetWF c j = true) →
      ∀ L ∈ rowsET centF centG fTab gTab cap js rss (expandAll two c.shF c.shG capT js),
        ∀ e ∈ L, EntOK' c capT e
  | [], rss, _, L, hL => by simp [rowsET] at hL
  | j :: js, [], _, L, hL => by simp [rowsET] at hL
  | j :: js, rs :: rss, hjets, L, hL => by
    have hIH := entOK'_rowsET hWF two centF centG fTab gTab capT cap hcapT js rss
      (fun x hx => hjets x (by simp [hx]))
    obtain ⟨hju, hjv, hjms⟩ := jetWF_spec (hjets j (by simp))
    have ctx : Ctx c capT j.u j.v := ⟨hWF, by have := hWF.w32; omega, by have := hWF.w32; omega,
      hcapT⟩
    have hexp := expandPoly_spec ctx two j.ms
      (fun m hm => ⟨(hjms m hm).1, (hjms m hm).2.1, (hjms m hm).2.2.1, (hjms m hm).2.2.2⟩)
    rw [expandAll_cons, rowsET] at hL
    split at hL
    · exact hIH L hL
    · rcases List.mem_cons.1 hL with rfl | hL
      · intro e he
        refine entOK'_of_entOK (by have := hWF.w32; omega) (by have := hWF.w32; omega)
          (mem_scaleEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ _ _ ?_ e he)
        intro y hy
        exact mem_normEnts (entOK_shapeInv c capT j.u j.v j.u j.v) _ hexp.1 y
          (mem_filterCap _ _ hy)
      · exact hIH L hL

lemma entOK'_blockE (hWF : WF c) (two : Bool) (centF centG : Bool) (fTab gTab : List Nat)
    (capT cap : Nat) (hcapT : capT < c.w) (Ltab : List (List Ent))
    (hL : Ltab = expandAll two c.shF c.shG capT c.jets) :
    ∀ e ∈ normEnts (buildET centF centG fTab gTab cap c.jets c.rows Ltab), EntOK' c capT e := by
  refine mem_normEnts (entOK'_shapeInv c capT) _ ?_
  rw [buildET, hL]
  exact mem_mergeAll (entOK'_shapeInv c capT) _
    (entOK'_rowsET hWF two centF centG fTab gTab capT cap hcapT c.jets c.rows hWF.jets)

/-- **The merged list of a block denotes the specification.** -/
lemma denK_blockE_eq_spec (hWF : WF c) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (hL : Ltab = expandAll two c.shF c.shG capT c.jets) (hcapT : capT < c.w)
    (centF centG : Bool) (X Y p q cap : Nat) {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ cap) (hcap : cap ≤ capT)
    (hone : two = false → D₁ = []) :
    denK (wtψ (codeOf c D₁ D₂) (powList p c.w) (powList q c.w))
        (normEnts (buildET centF centG (facTab centF c.s c.A X c.w)
          (facTab centG c.t0 c.B Y c.w) cap c.jets c.rows Ltab))
      = specCoef c centF centG X Y p q D₁ D₂ := by
  rw [denK_normEnts, buildET, denK_mergeAll, hL,
    denK_rowsET hWF two centF centG X Y p q capT cap hcapT hlab₁ hlab₂ hsum hcap hone
      c.jets c.rows hWF.rlen.symm hWF.jets hWF.rows,
    specCoef_eq_range, specList_eq_range c centF centG X Y p q D₁ D₂ c.jets c.rows hWF.rlen.symm]

/-! ## Out-of-range labels -/

lemma specCoef_eq_zero_of_lab (hWF : WF c) (centF centG : Bool) (X Y p q : Nat) {D₁ D₂ : List Nat}
    (hbad : ¬ (LabOK c D₁ ∧ LabOK c D₂)) : specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  rw [specCoef_eq_range]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  have hkl : k < c.jets.length := List.mem_range.1 hk
  have hjmem : c.jets.getD k ⟨0, 0, []⟩ ∈ c.jets := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
    exact List.getElem_mem hkl
  obtain ⟨-, -, hms⟩ := jetWF_spec (hWF.jets _ hjmem)
  rw [specTermJ, foldl_add_eq_sum]
  simp only [zero_add]
  rw [List.sum_eq_zero fun y hy => ?_]
  · ring
  · rw [List.mem_map] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    obtain ⟨-, -, hlc, hld⟩ := hms m hm
    rcases not_and_or.1 hbad with hb | hb
    · rw [LabOK] at hb
      push_neg at hb
      obtain ⟨i, hi, hni⟩ := hb
      have hnot : ¬ (1 ≤ i ∧ i ≤ c.o) := by
        rintro ⟨h1, h2⟩
        exact absurd (hni h1) (by omega)
      rw [subCoef_eq_zero_of_not_mem m.c D₁ i hi (fun hc => hnot (hlc i hc))]
      ring
    · rw [LabOK] at hb
      push_neg at hb
      obtain ⟨i, hi, hni⟩ := hb
      have hnot : ¬ (1 ≤ i ∧ i ≤ c.o) := by
        rintro ⟨h1, h2⟩
        exact absurd (hni h1) (by omega)
      rw [subCoef_eq_zero_of_not_mem m.d D₂ i hi (fun hc => hnot (hld i hc))]
      ring

/-! ## The bridge -/

/-- Reading `checkScan` on the whole merged list of a block. -/
lemma scan_match_sound (hWF : WF c) {capT : Nat} (lim : Nat) (pT qT : List Nat)
    {D₁ D₂ : List Nat}
    (hlab₁ : LabOK c D₁) (hlab₂ : LabOK c D₂) (hsum : D₁.sum + D₂.sum ≤ capT)
    (hcapT : capT < c.w) (htr : lim + (D₁.sum + D₂.sum) < c.w) (E : List Ent)
    (hN : NormL E) (hstr : ∀ e ∈ E, EntOK' c capT e)
    (hm : ∀ e0 rest, E = e0 :: rest →
      checkScan c.w lim pT qT (e0 :: rest) e0.grp 0 0 = true) :
    denK (wtψ (codeOf c D₁ D₂) pT qT) E = 0 := by
  rw [← sumBy_eq_denK hWF pT qT hlab₁ hlab₂ hsum hcapT htr E hstr]
  cases E with
  | nil => simp
  | cons e0 rest =>
    have hscan := checkScan_sound c.w lim pT qT (e0 :: rest) hN e0.grp 0 0
      (hm e0 rest rfl) (codeOf c D₁ D₂)
    have hz : (if (codeOf c D₁ D₂) = e0.grp then ((0 : Nat) : Int) - ((0 : Nat) : Int) else 0)
        = 0 := by
      split <;> simp
    linarith [hscan, hz]

/-- **The bridge, one block.**  `capT` is the truncation the hoisted table was built at; any value
admitting this block's own truncation `c.w - X - Y - 1` works. -/
theorem block_sound (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w) (hcapge : c.w - X - Y - 1 ≤ capT)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hblk : blockOKT c Ltab centF centG X Y = true)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  have wf := wf_of_certWF hWF
  by_cases hlab : LabOK c D₁ ∧ LabOK c D₂
  swap
  · exact specCoef_eq_zero_of_lab wf centF centG X Y p q hlab
  obtain ⟨hlab₁, hlab₂⟩ := hlab
  -- numeric facts
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hpX : p ≤ X * p := Nat.le_mul_of_pos_left p hX
  have hqY : q ≤ Y * q := Nat.le_mul_of_pos_left q hY
  have hcomm : X * p + Y * q = p * X + q * Y := by ring
  have hXY : X + Y < c.w := by omega
  have hcap : D₁.sum + D₂.sum ≤ c.w - X - Y - 1 := by omega
  -- the guard of `blockOKT`
  have hguard : (X == 0 || Y == 0 || decide (c.w ≤ X + Y)) = false := by
    have h1 : (X == 0) = false := by simp; omega
    have h2 : (Y == 0) = false := by simp; omega
    have h3 : decide (c.w ≤ X + Y) = false := by simp; omega
    rw [h1, h2, h3]
    rfl
  rw [blockOKT, hguard, if_neg (show ¬(false = true) by simp)] at hblk
  have hmem : (p, q) ∈ pqList c.w X Y := mem_pqList hp hq (by omega) (by omega) (by omega)
  have hpq := (List.all_eq_true.1 hblk) (p, q) hmem
  rw [← denK_blockE_eq_spec wf two Ltab capT hL hcapT centF centG X Y p q (c.w - X - Y - 1)
    hlab₁ hlab₂ hcap hcapge hone]
  refine scan_match_sound wf (X * p + Y * q) _ _ hlab₁ hlab₂ (by omega) hcapT (by omega) _
    (normEnts_norm _)
    (entOK'_blockE wf two centF centG _ _ capT (c.w - X - Y - 1) hcapT Ltab hL)
    (fun e0 rest hE => ?_)
  rw [hE] at hpq
  exact hpq

/-- **The bridge, one block restricted to a range of label classes** (`blockOKG`): the layout of
`sample_C.md` §4.3, which splits a block into independent declarations along `grp`. -/
theorem blockG_sound (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (centF centG : Bool) (X Y p q g0 g1 : Nat) (D₁ D₂ : List Nat)
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w) (hcapge : c.w - X - Y - 1 ≤ capT)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hblk : blockOKG c Ltab centF centG X Y g0 g1 = true)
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
  rw [blockOKG, hguard, if_neg (show ¬(false = true) by simp)] at hblk
  have hmem : (p, q) ∈ pqList c.w X Y := mem_pqList hp hq (by omega) (by omega) (by omega)
  have hpq := (List.all_eq_true.1 hblk) (p, q) hmem
  have hstr := entOK'_blockE wf two centF centG (facTab centF c.s c.A X c.w)
    (facTab centG c.t0 c.B Y c.w) capT (c.w - X - Y - 1) hcapT Ltab hL
  rw [← denK_blockE_eq_spec wf two Ltab capT hL hcapT centF centG X Y p q (c.w - X - Y - 1)
      hlab₁ hlab₂ hcap hcapge hone,
    ← denK_filterGrp (powList p c.w) (powList q c.w) hg0 hg1 _ hstr]
  refine scan_match_sound wf (X * p + Y * q) _ _ hlab₁ hlab₂ (by omega) hcapT (by omega) _
    (fun x hx => normEnts_norm _ x (mem_filterGrp _ _ _ hx))
    (fun x hx => hstr x (mem_filterGrp _ _ _ hx)) (fun e0 rest hE => ?_)
  rw [hE] at hpq
  exact hpq

/-! ## The frozen statement -/

lemma blocksOf_spec {c : Cert} {cF cG : Bool} {X Y : Nat} (h : (cF, cG, X, Y) ∈ blocksOf c) :
    certWF c = true ∧ 1 ≤ X ∧ 1 ≤ Y ∧ X + Y < c.w := by
  rw [blocksOf] at h
  split at h
  · rename_i hw
    rw [blockList, List.mem_flatMap] at h
    obtain ⟨bF, -, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨bG, -, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨X0, -, h⟩ := h
    rw [List.mem_filterMap] at h
    obtain ⟨Y0, -, h⟩ := h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, hx, hy⟩ := h
      subst hx
      subst hy
      exact ⟨hw, by omega, by omega, hlt⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **`marks_sound`, the statement frozen in `sample_C.md` §4.2.**  The aggregated checker
`blockOKT`, run against the table hoisted out of the blocks, implies the per-term specification
`specCoef` of plan_C §1.4 step 4.  One statement for both routes: the one-sided route only ever
needs the instances with `D₁ = []`. -/
theorem marks_sound (c : Cert) (two : Bool) (Ltab : List (List Ent))
    (hL : Ltab = expandAll two c.shF c.shG (capMax c) c.jets)
    (hblk : ∀ b ∈ blocksOf c, blockOKT c Ltab b.1 b.2.1 b.2.2.1 b.2.2.2 = true)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hone : two = false → D₁ = [])
    (hblock : (centF, centG, X, Y) ∈ blocksOf c)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 := by
  obtain ⟨hWF, hX, hY, hXY⟩ := blocksOf_spec hblock
  have hw3 : 3 ≤ c.w := (wf_of_certWF hWF).w3
  exact block_sound c two Ltab (capMax c) centF centG X Y p q D₁ D₂ hWF hL
    (by rw [capMax]; omega) (by rw [capMax]; omega) hX hY hp hq hone
    (hblk (centF, centG, X, Y) hblock) htr

/-- **`chunkOKT`**: many blocks in one `decide +kernel` declaration. -/
theorem marks_sound_chunk (c : Cert) (two : Bool) (Ltab : List (List Ent)) (capT : Nat)
    (bs : List (Bool × Bool × Nat × Nat))
    (hWF : certWF c = true) (hL : Ltab = expandAll two c.shF c.shG capT c.jets)
    (hcapT : capT < c.w)
    (hchunk : chunkOKT c Ltab bs = true)
    (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q) (hone : two = false → D₁ = [])
    (hcapge : c.w - X - Y - 1 ≤ capT)
    (hmem : (centF, centG, X, Y) ∈ bs)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoef c centF centG X Y p q D₁ D₂ = 0 :=
  block_sound c two Ltab capT centF centG X Y p q D₁ D₂ hWF hL hcapT hcapge hX hY hp hq hone
    ((List.all_eq_true.1 hchunk) (centF, centG, X, Y) hmem) htr

#print axioms marks_sound
#print axioms blockG_sound

end JSP773.TriC1
