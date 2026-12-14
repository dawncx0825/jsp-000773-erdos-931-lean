import JSP773.TriH5
import JSP773.TriBounded

noncomputable section
namespace JSP773.TriH
open MvPolynomial JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3 JSP773.TriD JSP773.TriE

private theorem foldl_add_eq_zero {α : Type*} (G : α → Int) : ∀ (l : List α),
    (∀ x ∈ l, G x = 0) → ∀ z : Int, l.foldl (fun acc x => acc + G x) z = z
  | [], _, _ => rfl
  | x :: l, h, z => by
    rw [List.foldl_cons, h x (by simp), add_zero,
      foldl_add_eq_zero G l (fun y hy => h y (by simp [hy])) z]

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


/-- The factors at the two levels force every smaller exponent to vanish.
    This also reduces the weight needed in the expansion table. -/
theorem bounded_sound (c : Cert) (S T : SideG)
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hblk : BoundedMarks c S T)
    {lf lg : Int × Int × Nat} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs)
    (X Y p q : Nat) (D₁ D₂ : List Nat) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < c.w) :
    specCoefG c S T lf lg X Y p q D₁ D₂ = 0 := by
  by_cases hx : X < lf.2.2
  · exact specCoefG_eq_zero_of_rowAggG c S T lf lg X Y p q D₁ D₂ fun k =>
      rowAggG_eq_zero_of_facF c S T lf lg X Y k fun a => by rw [facIG, if_pos hx]
  by_cases hy : Y < lg.2.2
  · exact specCoefG_eq_zero_of_rowAggG c S T lf lg X Y p q D₁ D₂ fun k =>
      rowAggG_eq_zero_of_facG c S T lf lg X Y k fun b => by rw [facIG, if_pos hy]
  have hX : 1 ≤ X := ((sideOK_spec hS).2.2.2.2.1 lf.2.2
    (List.mem_map.2 ⟨lf, hlf, rfl⟩)).trans (le_of_not_gt hx)
  have hY : 1 ≤ Y := ((sideOK_spec hT).2.2.2.2.1 lg.2.2
    (List.mem_map.2 ⟨lg, hlg, rfl⟩)).trans (le_of_not_gt hy)
  have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
  have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hlf
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 hlg
  have ok := hblk i hi j hj
  rw [boundedIdx, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hgi, hgj,
    boundedAt, List.all_eq_true] at ok
  have hmem : (lf,lg,X,Y) ∈ blocksGPair c S T lf lg := by
    rw [blocksGPair, List.mem_flatMap]
    refine ⟨X-1, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_filterMap]
    refine ⟨Y-1, List.mem_range.2 (by omega), ?_⟩
    rw [if_pos (show (X-1+1)+(Y-1+1)<c.w by omega), Nat.sub_add_cancel hX, Nat.sub_add_cancel hY]
  specialize ok (lf,lg,X,Y) hmem
  simp only [hx, hy, or_self, if_false] at ok
  rw [specCoefG_eq_specCoef]
  exact block_sound (certAt c S T lf lg X Y) true _ (boundG c lf lg) false false X Y p q D₁ D₂
    (certWF_certAt hG hWX S T lf lg X Y) rfl (by simp only [boundG, certAt_w]; omega)
    (by simp only [boundG, certAt_w]; omega)
    hX hY hp hq (by simp) ok htr

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem ordGE_JvalG_bounded (c : Cert) (S T : SideG)
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hSM : sideMarkOK S = true) (hTM : sideMarkOK T = true)
    (bnd : ℕ) (hbnd : bndOK c S T bnd = true)
    (hblk : BoundedMarks c S T)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hgne : ∀ l ∈ levVR T, g - ((l.1 : Int) : RatFunc 𝕜) ≠ 0)
    (hmf : IsMarkS S f τ) (hmg : IsMarkS T g τ) : RF.OrdGE τ 0 (JvalG S T c f g) := by
  obtain ⟨lf, p, hlf, hp, hpord, hufne, huf, hresf⟩ := mark_dataG hS hSM hf hfne hmf
  obtain ⟨lg, q, hlg, hq, hqord, hugne, hug, hresg⟩ := mark_dataG hT hTM hg hgne hmg
  have hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hSM).1 lf hlf)
  have hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 ((sideMarkOK_spec hTM).1 lg hlg)
  refine ordGE_JvalG_mark c S T lf lg bnd (jetOK_of_certWFG hG)
    (fun k => bndOK_spec hbnd hlf hlg k) (markValG S T lf lg f g τ p q)
    (preRest S lf f) (preRest T lg g) (Or.inr (le_of_eq hpord.symm))
    (Or.inr (le_of_eq hqord.symm))
    (fun i hi => markValG_S_ordGE S T lf lg f g τ p q hRf hresf hi)
    (fun i hi => markValG_T_ordGE S T lf lg f g τ p q hRg hresg hi)
    hufne hugne huf hug
    (JvalG_mark_expand c S T hlf hlg bnd (jetOK_of_certWFG hG) (fun k => bndOK_spec hbnd hlf hlg k)
      hRf hRg f g τ p q)
    (fun Xf Yg D₁ D₂ hlt =>
      bounded_sound c S T hG hWX hS hT hblk hlf hlg Xf Yg p q D₁ D₂ hp hq hlt)

#check bounded_sound
#print axioms bounded_sound
#check ordGE_JvalG_bounded
#print axioms ordGE_JvalG_bounded
end JSP773.TriH
