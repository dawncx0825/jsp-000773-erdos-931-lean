import JSP773.TriH0
import JSP773.TriC1
import JSP773.TriD1
import JSP773.TriD3

/-!
# The general §5 format: the soundness bridge of the marked-point checker (the `hmark` half, step 1)

`marksG_sound` is the general-format counterpart of `JSP773.TriC1.marks_sound`: the aggregated
checker `JSP773.TriH.marksOKG`, run against the table hoisted out of the blocks, implies the
per-term specification `JSP773.TriH.specCoefG`.

The bridge is a reduction, not a new proof: `specCoefG_eq_specCoef` identifies `specCoefG` with
`JSP773.TriC0.specCoef` of the *aggregated* certificate `JSP773.TriH.certAt`, whose rows carry the
row aggregate itself and whose `A`, `B` are set to the level powers `X`, `Y`, so that the two-level
row factor `JSP773.TriC0.facI false _ X X 0` is `binom 0 0 = 1`.  Everything the two-level checker
does — the base-`β` label code, the balanced merge, the truncation, the `(p, q)` scan, the
permutation invariance of a label class — then applies verbatim through
`JSP773.TriC1.block_sound`.

The levels `X = 0` and `Y = 0` are free: `JSP773.TriD.sideOK` checks that every level exponent is
`≥ 1`, so `JSP773.TriH.facIG` vanishes at `Z = 0` and the whole row aggregate with it
(`specCoefG_eq_zero_of_X_zero`, `_of_Y_zero`).  That is the general-format replacement for
`JSP773.TriC2.specCoef_eq_zero_of_Xzero`, which needs `1 ≤ c.s` — a hypothesis the general data
violates for even `k`.
-/

namespace JSP773.TriH

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9 JSP773.TriD JSP773.TriC1

/-! ## List helpers -/

private theorem foldl_congr' {α β : Type*} : ∀ (l : List α) (f g : β → α → β),
    (∀ z x, x ∈ l → f z x = g z x) → ∀ z, l.foldl f z = l.foldl g z
  | [], _, _, _, _ => rfl
  | x :: l, f, g, h, z => by
    rw [List.foldl_cons, List.foldl_cons, h z x (by simp),
      foldl_congr' l f g (fun z' y hy => h z' y (by simp [hy]))]

private theorem foldl_add_eq_zero {α : Type*} (G : α → Int) : ∀ (l : List α),
    (∀ x ∈ l, G x = 0) → ∀ z : Int, l.foldl (fun acc x => acc + G x) z = z
  | [], _, _ => rfl
  | x :: l, h, z => by
    rw [List.foldl_cons, h x (by simp), add_zero,
      foldl_add_eq_zero G l (fun y hy => h y (by simp [hy])) z]

private theorem getD_map_range {α : Type*} (F : Nat → α) (n k : Nat) (d : α) (hk : k < n) :
    ((List.range n).map F).getD k d = F k := by
  have h : ((List.range n).map F)[k]? = some (F k) := by
    rw [List.getElem?_map, List.getElem?_range hk]
    rfl
  rw [List.getD_eq_getElem?_getD, h]
  rfl

private theorem toNat_sub_toNat_neg (z : Int) :
    ((z.toNat : Int) - ((-z).toNat : Int)) = z := by omega

/-! ## The aggregated certificate -/

@[simp] theorem certAt_w (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).w = c.w := rfl

@[simp] theorem certAt_jets (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).jets = c.jets := rfl

@[simp] theorem certAt_rows (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    (certAt c S T lf lg X Y).rows
      = (List.range c.jets.length).map
          (fun k => [rowOfInt (rowAggG c S T lf lg X Y k)]) := rfl

theorem certAt_rows_getD (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat)
    (hk : k < c.jets.length) :
    (certAt c S T lf lg X Y).rows.getD k [] = [rowOfInt (rowAggG c S T lf lg X Y k)] :=
  getD_map_range _ _ k _ hk

/-- **The row aggregate of the aggregated certificate is the general row aggregate.**  At
`centF = centG = false` and `A = X`, `B = Y` the two-level row factor of the single row `a = b = 0`
is `binom 0 0 = 1`. -/
theorem rowAgg_certAt (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) (X Y k : Nat)
    (hk : k < c.jets.length) :
    rowAgg (certAt c S T lf lg X Y) false false X Y k = rowAggG c S T lf lg X Y k := by
  show ((certAt c S T lf lg X Y).rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn)
        * (if X < (certAt c S T lf lg X Y).A then 0
            else (binom r.a (X - (certAt c S T lf lg X Y).A) : Int))
        * (if Y < (certAt c S T lf lg X Y).B then 0
            else (binom r.b (Y - (certAt c S T lf lg X Y).B) : Int))) 0 * 1 * 1
    = rowAggG c S T lf lg X Y k
  rw [certAt_rows_getD c S T lf lg X Y k hk]
  show (0 + ((((rowAggG c S T lf lg X Y k).toNat : Nat) : Int)
      - ((((-(rowAggG c S T lf lg X Y k)).toNat : Nat)) : Int))
      * (if X < X then 0 else (binom 0 (X - X) : Int))
      * (if Y < Y then 0 else (binom 0 (Y - Y) : Int))) * 1 * 1
    = rowAggG c S T lf lg X Y k
  rw [if_neg (Nat.lt_irrefl X), if_neg (Nat.lt_irrefl Y), Nat.sub_self, Nat.sub_self]
  rw [show binom 0 0 = 1 from rfl, toNat_sub_toNat_neg]
  ring

/-- **The general specification is the two-level specification of the aggregated certificate.** -/
theorem specCoefG_eq_specCoef (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y p q : Nat) (D₁ D₂ : List Nat) :
    specCoefG c S T lf lg X Y p q D₁ D₂
      = specCoef (certAt c S T lf lg X Y) false false X Y p q D₁ D₂ := by
  rw [specCoefG, specCoef]
  refine foldl_congr' _ _ _ (fun z k hk => ?_) 0
  have hk' : k < c.jets.length := by
    rw [List.mem_range] at hk
    exact hk
  show z + rowAggG c S T lf lg X Y k * _ * _ * _
    = z + rowAgg (certAt c S T lf lg X Y) false false X Y k * _ * _ * _
  rw [rowAgg_certAt c S T lf lg X Y k hk', certAt_jets]

/-! ## The well-formedness of the aggregated certificate -/

theorem certWFX_spec {c : Cert} (h : certWFX c = true) :
    3 ≤ c.w ∧ c.w < 32 ∧ c.shF = powersFrom (c.w + 1) 1 c.o ∧
      c.shG = powersFrom (c.w + 1) ((c.w + 1) ^ c.o) c.o ∧ ∀ j ∈ c.jets, jetWF c j = true := by
  rw [certWFX] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **The aggregated certificate passes `JSP773.TriC1.certWF`.**  Its rows carry no function
factor, so the row bound `a, b ≤ w` that the original general-format certificate violates
(`JSP773/Cert/TriDI026.lean` has a row with `a = 10` and `w = 5`) holds for it. -/
theorem certWF_certAt {c : Cert} (hG : certWFG c = true) (hX : certWFX c = true)
    (S T : SideG) (lf lg : Int × Int × Nat) (X Y : Nat) :
    certWF (certAt c S T lf lg X Y) = true := by
  obtain ⟨-, ho, -, -⟩ := certWFG_spec hG
  obtain ⟨hw3, hw32, hshF, hshG, hjets⟩ := certWFX_spec hX
  rw [certWF]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hw3, hw32⟩, ho⟩, hshF⟩, hshG⟩, ?_⟩, ?_⟩, ?_⟩
  · show ((List.range c.jets.length).map _).length = c.jets.length
    rw [List.length_map, List.length_range]
  · exact fun j hj => hjets j hj
  · intro rs hrs r hr
    rw [certAt_rows, List.mem_map] at hrs
    obtain ⟨k, -, rfl⟩ := hrs
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## The free levels `X = 0` and `Y = 0` -/

theorem facIG_zero {lev : Int × Int × Nat} (h : 1 ≤ lev.2.2) (str a : Nat) :
    facIG lev str 0 a = 0 := by
  rw [facIG, if_pos (by omega)]

private theorem rowAggG_eq_zero_of_facF (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ a, facIG lf S.str X a = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.a]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem rowAggG_eq_zero_of_facG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y k : Nat) (h : ∀ b, facIG lg T.str Y b = 0) : rowAggG c S T lf lg X Y k = 0 := by
  have h0 : (c.rows.getD k []).foldl
      (fun acc r => acc + ((r.cp : Int) - r.cn) * facIG lf S.str X r.a
        * facIG lg T.str Y r.b) 0 = 0 :=
    foldl_add_eq_zero _ _ (fun r _ => by rw [h r.b]; ring) 0
  rw [rowAggG, h0]
  ring

private theorem specCoefG_eq_zero_of_rowAggG (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (h : ∀ k, rowAggG c S T lf lg X Y k = 0) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  rw [specCoefG]
  refine foldl_add_eq_zero _ _ (fun k _ => ?_) 0
  show rowAggG c S T lf lg X Y k * _ * _ * _ = 0
  rw [h k]
  ring

/-- At `X = 0` the general specification vanishes for free: every level exponent is positive. -/
theorem specCoefG_eq_zero_of_X_zero (c : Cert) {S : SideG} (T : SideG) (hS : sideOK S = true)
    {lf : Int × Int × Nat} (hlf : lf ∈ S.levs) (lg : Int × Int × Nat) (Y p q : Nat)
    (D₁ D₂ : List Nat) : specCoefG c S T lf lg 0 Y p q D₁ D₂ = 0 := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hS
  have he : 1 ≤ lf.2.2 := hexp lf.2.2 (List.mem_map.2 ⟨lf, hlf, rfl⟩)
  exact specCoefG_eq_zero_of_rowAggG c S T lf lg 0 Y p q D₁ D₂
    (fun k => rowAggG_eq_zero_of_facF c S T lf lg 0 Y k (fun a => facIG_zero he S.str a))

/-- At `Y = 0` the general specification vanishes for free. -/
theorem specCoefG_eq_zero_of_Y_zero (c : Cert) (S : SideG) {T : SideG} (hT : sideOK T = true)
    (lf : Int × Int × Nat) {lg : Int × Int × Nat} (hlg : lg ∈ T.levs) (X p q : Nat)
    (D₁ D₂ : List Nat) : specCoefG c S T lf lg X 0 p q D₁ D₂ = 0 := by
  obtain ⟨-, -, -, -, hexp, -, -⟩ := sideOK_spec hT
  have he : 1 ≤ lg.2.2 := hexp lg.2.2 (List.mem_map.2 ⟨lg, hlg, rfl⟩)
  exact specCoefG_eq_zero_of_rowAggG c S T lf lg X 0 p q D₁ D₂
    (fun k => rowAggG_eq_zero_of_facG c S T lf lg X 0 k (fun b => facIG_zero he T.str b))

/-! ## The block list -/

theorem mem_blocksG {c : Cert} {S T : SideG} {lf lg : Int × Int × Nat} {X Y : Nat}
    (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hXY : X + Y < c.w) :
    (lf, lg, X, Y) ∈ blocksG c S T := by
  rw [blocksG, List.mem_flatMap]
  refine ⟨lf, hlf, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨lg, hlg, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨X - 1, List.mem_range.2 (by omega), ?_⟩
  rw [List.mem_filterMap]
  refine ⟨Y - 1, List.mem_range.2 (by omega), ?_⟩
  rw [if_pos (show (X - 1 + 1) + (Y - 1 + 1) < c.w by omega)]
  have h1 : X - 1 + 1 = X := by omega
  have h2 : Y - 1 + 1 = Y := by omega
  rw [h1, h2]

/-! ## The bridge -/

/-- **The bridge, one chunk of blocks.**  `JSP773.TriC1.block_sound`, applied to the aggregated
certificate of the block and read back through `specCoefG_eq_specCoef`. -/
theorem marksG_sound_chunk (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (bs : List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat))
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hchunk : chunkOKGen c S T Ltab bs = true)
    {lf lg : Int × Int × Nat} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hmem : 1 ≤ X → 1 ≤ Y → (lf, lg, X, Y) ∈ bs)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · exact specCoefG_eq_zero_of_X_zero c T hS hlf lg Y p q D₁ D₂
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · exact specCoefG_eq_zero_of_Y_zero c S hT lf hlg X p q D₁ D₂
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  have hw3 : 3 ≤ c.w := (certWFX_spec hWX).1
  rw [specCoefG_eq_specCoef]
  refine block_sound (certAt c S T lf lg X Y) true Ltab (capMax c) false false X Y p q D₁ D₂
    (certWF_certAt hG hWX S T lf lg X Y) hL (by simp only [capMax, certAt_w]; omega)
    (by simp only [capMax, certAt_w]; omega)
    hX hY hp hq (by simp) ?_ htr
  exact (List.all_eq_true.1 hchunk) (lf, lg, X, Y) (hmem hX hY)

/-- **The bridge** (the general-format `JSP773.TriC1.marks_sound`): the aggregated checker
`marksOKG`, run against the table hoisted out of the blocks, implies the per-term specification
`specCoefG` at every level pair of the two sides, every level power and every pair of
multiplicities whose weighted order falls below `w`. -/
theorem marksG_sound (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hblk : marksOKG c S T Ltab = true)
    {lf lg : Int × Int × Nat} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  refine marksG_sound_chunk c S T Ltab (blocksG c S T) hG hWX hS hT hL hblk hlf hlg
    X Y p q D₁ D₂ hp hq (fun hX hY => ?_) htr
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  exact mem_blocksG hlf hlg hX hY (by omega)

#print axioms specCoefG_eq_specCoef
#print axioms certWF_certAt
#print axioms marksG_sound

end JSP773.TriH
