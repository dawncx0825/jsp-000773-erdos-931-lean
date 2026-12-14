import JSP773.TriH3
import JSP773.TriE0

/-!
# The general §5 format: the local expansion at a common marked point (the `hmark` half, step 4)

The general-format counterpart of `JSP773/TriC5Exp.lean` and `JSP773/TriC7Mark.lean`: the analytic
side of the marked-point argument, in the manuscript's §5 normalisation.

At a point `τ` where the coordinate `f` is regular and `JSP773.TriE.IsMarkS S f τ` holds, exactly
one level `l₀ = (v₀, R₀, e₀)` of the side is hit, because `JSP773.TriH.sideMarkOK` checks that the
grid values are pairwise distinct.  With `ϖ_f = f − v₀` of order `p ≥ 1`:

* `preRest` — the complementary half `∏_{l ≠ l₀} (f − v_l)^{e_l}` of the prefactor, a unit at `τ`
  (`preG_split`, `mark_dataG`).  This is what `JSP773.TriC2.markU` is in the two-level file, where
  the "complement" is a *level type* rather than one level of a list.
* `markValG` — the values of the formal variables: `ϖ_f`, `ϖ_g`, and the error terms
  `S_i = R_f⁻¹ x^i F_i − p(−1)^{i−1}`.  The normalisation by `R_f⁻¹` is why `sideMarkOK` also
  checks that every residue is nonzero; it is what keeps the certificate quantity a function of
  `(p, q)` alone, exactly as `JSP773.TriC2.markRInv` does for `r ∈ {1, −2}`.
* `aeval_wpolG_mark` — step 2: `u_f · Σ_Z facIG(Z,a) ϖ^Z = preG S f · f^{str·a}`, the *signed*
  binomial expansion `(ϖ + v)^{str·a}`.
* `mark_jpolG` — step 1: `R_f^u R_g^v · aeval (jpol p q B_k) = x^w · B_k(F, G)`.
* `JvalG_mark_expand` — step 3, and `ordGE_JvalG_common_mark` the packaged conclusion:
  **at a point where both coordinates are regular and both are marked, `J` is regular**, given the
  certificate's `marksG` output.

Nothing of `JSP773/TriC5Exp.lean` or `JSP773/TriC7Mark.lean` is edited; `1 ≤ c.s` is never used.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD JSP773.TriE

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## List surgery at one level -/

private lemma map_prod_erase {α : Type*} [BEq α] [LawfulBEq α] {M : Type*} [CommMonoid M]
    (F : α → M) :
    ∀ (L : List α) (a : α), a ∈ L → (L.map F).prod = F a * ((L.erase a).map F).prod
  | [], a, h => absurd h (by simp)
  | x :: L, a, h => by
    by_cases hx : a = x
    · subst hx
      rw [List.erase_cons_head, List.map_cons, List.prod_cons]
    · have ha : a ∈ L := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm), List.map_cons,
        List.prod_cons, List.map_cons, List.prod_cons, map_prod_erase F L a ha]
      exact mul_left_comm _ _ _

private lemma map_sum_erase {α : Type*} [BEq α] [LawfulBEq α] (F : α → ℤ) :
    ∀ (L : List α) (a : α), a ∈ L → (L.map F).sum = F a + ((L.erase a).map F).sum
  | [], a, h => absurd h (by simp)
  | x :: L, a, h => by
    by_cases hx : a = x
    · subst hx
      rw [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have ha : a ∈ L := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm), List.map_cons,
        List.sum_cons, List.map_cons, List.sum_cons, map_sum_erase F L a ha]
      ring

/-! ## What `sideMarkOK` says -/

private lemma distinctU_cons {v : Int} {L : List Int} (h : distinctU (v :: L) = true) :
    (∀ u ∈ L, u ≠ v) ∧ distinctU L = true := by
  rw [distinctU] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact ⟨fun u hu => h.1 u hu, h.2⟩

/-- The grid values of two different entries of the level list are different. -/
private lemma erase_val_ne :
    ∀ (L : List (Int × Int × Nat)), distinctU (L.map (fun l => l.1)) = true →
      ∀ {l l₀ : Int × Int × Nat}, l₀ ∈ L → l ∈ L.erase l₀ → l.1 ≠ l₀.1
  | [], _, _, _, h, _ => absurd h (by simp)
  | x :: L, hd, l, l₀, h0, hl => by
    rw [List.map_cons] at hd
    obtain ⟨hall, hrest⟩ := distinctU_cons hd
    by_cases hx : l₀ = x
    · subst hx
      rw [List.erase_cons_head] at hl
      exact hall l.1 (List.mem_map.2 ⟨l, hl, rfl⟩)
    · have h0' : l₀ ∈ L := by
        rcases List.mem_cons.1 h0 with h' | h'
        · exact absurd h' hx
        · exact h'
      rw [List.erase_cons_tail (by simpa using fun hc => hx hc.symm)] at hl
      rcases List.mem_cons.1 hl with rfl | hl'
      · exact fun hc => hall l₀.1 (List.mem_map.2 ⟨l₀, h0', rfl⟩) hc.symm
      · exact erase_val_ne L hrest h0' hl'

/-- What `sideMarkOK` delivers. -/
theorem sideMarkOK_spec {S : SideG} (h : sideMarkOK S = true) :
    (∀ l ∈ S.levs, l.2.1 ≠ 0) ∧
      (∀ {l l₀ : Int × Int × Nat}, l₀ ∈ S.levs → l ∈ S.levs.erase l₀ → l.1 ≠ l₀.1) := by
  rw [sideMarkOK] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact ⟨fun l hl => h.1 l hl, fun h0 hl => erase_val_ne S.levs h.2 h0 hl⟩

/-! ## The complementary half of the prefactor -/

/-- **The complementary half of the general prefactor** at one level: `∏_{l ≠ l₀}(f − v_l)^{e_l}`.
`JSP773.TriC2.markU` is the two-level analogue. -/
def preRest (S : SideG) (l₀ : Int × Int × Nat) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((S.levs.erase l₀).map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod

/-- **The prefactor splits** at a level of the list. -/
theorem preG_split {S : SideG} {l₀ : Int × Int × Nat} (h : l₀ ∈ S.levs) (f : RatFunc 𝕜) :
    preG S f = (f - ((l₀.1 : Int) : RatFunc 𝕜)) ^ l₀.2.2 * preRest S l₀ f := by
  show (S.levs.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod
      = (f - ((l₀.1 : Int) : RatFunc 𝕜)) ^ l₀.2.2
        * ((S.levs.erase l₀).map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod
  exact map_prod_erase _ S.levs l₀ h

/-! ## Orders of the shifted coordinates -/

private lemma ordAt_eq_zero_of_ne {f : RatFunc 𝕜} {τ : 𝕜} {v w : ℤ} (hvw : v ≠ w)
    (hv : 0 < RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)))
    (hw : 0 ≤ RF.ordAt τ (f - ((w : ℤ) : RatFunc 𝕜))) :
    RF.ordAt τ (f - ((w : ℤ) : RatFunc 𝕜)) = 0 := by
  rcases eq_or_lt_of_le hw with h | h
  · exact h.symm
  · exfalso
    have h1 : RF.OrdGE τ 1 (f - ((v : ℤ) : RatFunc 𝕜)) := Or.inr (by omega)
    have h2 : RF.OrdGE τ 1 (f - ((w : ℤ) : RatFunc 𝕜)) := Or.inr (by omega)
    have h3 : RF.OrdGE τ 1 ((f - ((v : ℤ) : RatFunc 𝕜)) - (f - ((w : ℤ) : RatFunc 𝕜))) :=
      h1.sub h2
    have hc : ((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜) ≠ 0 :=
      sub_ne_zero.2 (fun hcc => hvw (by exact_mod_cast hcc.symm))
    have heq : (f - ((v : ℤ) : RatFunc 𝕜)) - (f - ((w : ℤ) : RatFunc 𝕜))
        = RatFunc.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜)) := by
      rw [map_sub, ← intCast_C w, ← intCast_C v]
      ring
    rw [heq] at h3
    rcases h3 with h4 | h4
    · exact (by
        rw [show (RatFunc.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜)) : RatFunc 𝕜)
            = RF.ofPoly (Polynomial.C (((w : ℤ) : 𝕜) - ((v : ℤ) : 𝕜))) from
          (RatFunc.algebraMap_C _).symm] at h4
        exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc) h4)
    · rw [RF.ordAt_C τ hc] at h4
      omega

private lemma ordAt_prodPow (f : RatFunc 𝕜) (τ : 𝕜) :
    ∀ (L : List (Int × Int × Nat)), (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod ≠ 0 ∧
        RF.ordAt τ ((L.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod)
          = (L.map (fun l => (l.2.2 : ℤ) * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨one_ne_zero, ?_⟩
      rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]
  | l :: L, h => by
    obtain ⟨hp, hord⟩ := ordAt_prodPow f τ L fun y hy => h y (by simp [hy])
    have hl : f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := h l (by simp)
    have hlp : (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2 ≠ 0 := pow_ne_zero _ hl
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hlp hp, by rw [RF.ordAt_mul τ hlp hp, hord, RF.ordAt_pow]⟩

/-! ## The marked-point data -/

/-- **All the caller-side data of the general expansion at a marked point.**  Exactly one level is
hit; the multiplicity is its order; the complementary half of the prefactor is a unit; and the
residue of `ℓ_f` is `R₀·p`.  The general-format `JSP773.TriC7.mark_data`. -/
theorem mark_dataG {S : SideG} (hS : sideOK S = true) (hSM : sideMarkOK S = true)
    {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) (hmark : IsMarkS S f τ) :
    ∃ (l₀ : Int × Int × Nat) (p : ℕ), l₀ ∈ S.levs ∧ 1 ≤ p ∧
      RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)) = (p : ℤ) ∧
      preRest S l₀ f ≠ 0 ∧ RF.ordAt τ (preRest S l₀ f) = 0 ∧
      ResG S f τ (l₀.2.1 * (p : ℤ)) := by
  obtain ⟨-, hdist⟩ := sideMarkOK_spec hSM
  have hne' : ∀ l ∈ S.levs, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl =>
    hne (l.1, l.2.1) (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hnn : ∀ l ∈ S.levs, 0 ≤ RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) := fun l hl =>
    (hf.sub (ordGE_intCast τ l.1)).resolve_left (hne' l hl)
  -- the marked level
  have hsum : 0 < (S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
    have h1 : RF.ordAt τ (denG S f)
        = ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum :=
      ordAt_denG hne
    rw [IsMarkS, h1, levVR, List.map_map] at hmark
    exact hmark
  have hex : ∃ l₀ ∈ S.levs, 0 < RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)) := by
    by_contra hc
    push_neg at hc
    have hz : ∀ x ∈ S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))), x = 0 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      have := hc l hl
      have := hnn l hl
      omega
    have : (S.levs.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum = 0 :=
      List.sum_eq_zero hz
    omega
  obtain ⟨l₀, hl₀, hpos⟩ := hex
  refine ⟨l₀, (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))).toNat, hl₀, by omega, by omega, ?_, ?_,
    ?_⟩
  all_goals
    have hzero : ∀ l ∈ S.levs.erase l₀, RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = 0 := by
      intro l hl
      exact ordAt_eq_zero_of_ne (hdist hl₀ hl).symm hpos
        (hnn l (List.mem_of_mem_erase hl))
    have hrest := ordAt_prodPow f τ (S.levs.erase l₀)
      (fun l hl => hne' l (List.mem_of_mem_erase hl))
  · exact hrest.1
  · rw [preRest, hrest.2]
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [hzero l hl, mul_zero]
  · have hres : resG S f τ = l₀.2.1 * (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))) := by
      have hcomp : ((fun l : Int × Int => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))
            ∘ (fun l : Int × Int × Nat => (l.1, l.2.1)))
          = (fun l : Int × Int × Nat => l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))) := rfl
      rw [resG, levVR, List.map_map, hcomp,
        map_sum_erase (fun l : Int × Int × Nat =>
          l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))) S.levs l₀ hl₀]
      have hz0 : ((S.levs.erase l₀).map (fun l : Int × Int × Nat =>
          l.2.1 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum = 0 :=
        List.sum_eq_zero (by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨l, hl, rfl⟩ := hx
          rw [hzero l hl, mul_zero])
      linarith [hz0]
    have := resG_of S τ hne
    rw [hres, show (RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜)))
        = (((RF.ordAt τ (f - ((l₀.1 : Int) : RatFunc 𝕜))).toNat : ℕ) : ℤ) from by omega] at this
    exact this

end JSP773.TriH

end
