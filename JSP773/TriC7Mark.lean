import JSP773.TriC5Exp
import JSP773.TriC1Def
import JSP773.TriC3Core

/-!
# Appendix C (k = ℓ = 3): the caller-side marked-point facts (plan_C §1.4, caller half)

`JSP773.TriC2.ordGE_Jval_mark_expand` reduces the regularity **(M)** of `J` at a common marked
point to data that only the *caller* can supply, because it depends on the coordinates and not on
the certificate:

* the **level** `centF : Bool` — `true` at the centre level `f(τ) = 0` (where `r = −2`), `false` at
  an outer level `f(τ) = ±1` (where `r = 1`) — and the **multiplicity** `p`;
* `hwf` — `ϖ_f` (which is `f` at the centre level and `f² − 1` at an outer level) vanishes to
  order exactly `p`;
* `huf`, `hufne` — the complementary half of the prefactor, `markU c.s c.A centF f`, is a unit at
  `τ` (order `0`, nonzero);
* `hS` — via `JSP773.TriC2.markVal_S_ordGE`, which needs the residue
  `Res f τ (markR centF * p)` of plan_C §1.4.

`mark_data` produces all of that from `IsMarkC f τ` alone, and `ordGE_Jval_common_mark` is the
packaged form: *at a point where both coordinates are regular and both are marked, `J` is regular*,
given the certificate's `marks` output.

The key arithmetic fact is that at a point where `f` is regular **at most one** of
`ord_τ f`, `ord_τ (f − 1)`, `ord_τ (f + 1)` is positive — the three values `0, 1, −1` are distinct,
and `ordAt_eq_zero_aux` turns each pair of them into a constant that would have to vanish.

Also here: `certOK_of_wf`, which derives the algebraic shape check
`JSP773.TriC2.certOK` from the two well-formedness checks the certificate layers already replay
(`JSP773.TriC1.certWF` supplies `3 ≤ w` and the row bound, `JSP773.TriC3.certWF3` the exact
bidegrees, the isobaric weight and `1 ≤ s, t₀, A, B`); none of the three subsumes the others, but
the first two together do imply the third.  And `ph_smul`, the homogeneity of `JSP773.TriC3.ph`,
which the slope endpoints of `triple-middle` need.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC7

open JSP773.TriC0 JSP773.TriC2

/-! ## `certOK` from `certWF` and `certWF3` -/

private lemma natSum_eq_sum : ∀ l : List ℕ, JSP773.TriC3.natSum l = l.sum
  | [] => by rw [JSP773.TriC3.natSum, List.sum_nil]
  | i :: l => by rw [JSP773.TriC3.natSum, List.sum_cons, natSum_eq_sum l]

private lemma monoOK_of_monoWF {c : Cert} {j : Jet} {m : Mono}
    (h : JSP773.TriC3.monoWF c.w c.o j.u j.v (JSP773.TriC3.facN c.w) m = true) :
    monoOK c j m = true := by
  rw [JSP773.TriC3.monoWF] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, hc1⟩, hd1⟩, -⟩ := h
  rw [monoOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hu, hv⟩, ?_⟩, hc1⟩, hd1⟩
  rw [← natSum_eq_sum, ← natSum_eq_sum]
  exact hw

/-- **The algebraic shape check from the two well-formedness checks.**  `JSP773.TriC2.certOK` asks
for `3 ≤ w`, `1 ≤ s, t₀, A, B, o`, the row grouping, the exact bidegree and isobaric weight of every
monomial, and the row bound `a, b ≤ w`.  `JSP773.TriC1.certWF` has the first, the row grouping and
the row bound; `JSP773.TriC3.certWF3` has the positivity and the monomial shape. -/
theorem certOK_of_wf {c : Cert} (h1 : JSP773.TriC1.certWF c = true)
    (h3 : JSP773.TriC3.certWF3 c = true) : certOK c = true := by
  rw [JSP773.TriC1.certWF] at h1
  rw [JSP773.TriC3.certWF3] at h3
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h1 h3
  obtain ⟨⟨⟨⟨⟨⟨⟨hw3, -⟩, -⟩, -⟩, -⟩, hlen⟩, -⟩, hrows⟩ := h1
  obtain ⟨⟨⟨⟨⟨⟨⟨-, ho⟩, hs⟩, ht0⟩, hA⟩, hB⟩, -⟩, hjets⟩ := h3
  rw [certOK]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hs, ht0⟩, hA⟩, hB⟩, ho⟩, hw3⟩, hlen⟩, ?_⟩, hrows⟩
  rw [JSP773.TriC3.jetsWF] at hjets
  simp only [List.all_eq_true] at hjets
  intro j hj
  rw [jetOK]
  simp only [List.all_eq_true]
  intro m hm
  exact monoOK_of_monoWF (hjets j hj m hm)

/-! ## Homogeneity of `ph` -/

/-- **`JSP773.TriC3.ph` is homogeneous of degree `P.length − 1`.**  Needed because the `ends` facts
of `triple-middle` are stated at the reduced endpoint `(4, 5)` resp. `(3, 4)` while the assembly
meets an arbitrary multiple `(4t, 5t)` resp. `(3t, 4t)` of it. -/
theorem ph_smul : ∀ (P : List ℤ) (M N t : ℤ),
    JSP773.TriC3.ph P (t * M) (t * N) = t ^ (P.length - 1) * JSP773.TriC3.ph P M N
  | [], M, N, t => by rw [JSP773.TriC3.ph, JSP773.TriC3.ph, mul_zero]
  | [p], M, N, t => by
      rw [JSP773.TriC3.ph, JSP773.TriC3.ph, JSP773.TriC3.ph, JSP773.TriC3.ph]
      simp
  | p :: q :: Q, M, N, t => by
      have ih := ph_smul (q :: Q) M N t
      show p * (t * M) ^ (q :: Q).length + t * N * JSP773.TriC3.ph (q :: Q) (t * M) (t * N)
        = t ^ ((p :: q :: Q).length - 1)
          * (p * M ^ (q :: Q).length + N * JSP773.TriC3.ph (q :: Q) M N)
      rw [ih]
      simp only [List.length_cons, Nat.add_sub_cancel, mul_pow]
      ring

/-! ## The marked-point data -/

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma C_ne_zero_rf {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]

private lemma ordGE_one' (τ : 𝕜) : RF.OrdGE τ 0 (1 : RatFunc 𝕜) :=
  Or.inr (le_of_eq (ordAt_one' τ).symm)

/-- If `x − y` is a nonzero constant and `x` vanishes at `τ`, then `y` does not. -/
private lemma ordAt_eq_zero_aux {τ : 𝕜} {x y : RatFunc 𝕜} {c : 𝕜} (hc : c ≠ 0)
    (hxy : x - y = RatFunc.C c) (hx : 0 < RF.ordAt τ x) (hy0 : 0 ≤ RF.ordAt τ y) :
    RF.ordAt τ y = 0 := by
  rcases eq_or_lt_of_le hy0 with h | h
  · exact h.symm
  · exfalso
    have h1 : RF.OrdGE τ 1 x := Or.inr (by omega)
    have h2 : RF.OrdGE τ 1 y := Or.inr (by omega)
    have h3 : RF.OrdGE τ 1 (x - y) := h1.sub h2
    rw [hxy] at h3
    rcases h3 with h4 | h4
    · exact C_ne_zero_rf hc h4
    · rw [RF.ordAt_C τ hc] at h4
      omega

/-- **All the caller-side data of `ordGE_Jval_mark_expand` for one coordinate.**  At a marked point
of a coordinate that is regular there, the level `cen`, the multiplicity `p ≥ 1`, the exact order of
`ϖ_f`, the unit property of the complementary prefactor half, and the residue `r·p` of `ℓ_f`. -/
theorem mark_data (s A : ℕ) {f : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hf1 : f - 1 ≠ 0) (hf2 : f + 1 ≠ 0)
    (hmark : IsMarkC f τ) :
    ∃ (cen : Bool) (p : ℕ), 1 ≤ p ∧
      RF.ordAt τ (if cen then f else f ^ 2 - 1) = (p : ℤ) ∧
      markU s A cen f ≠ 0 ∧ RF.ordAt τ (markU s A cen f) = 0 ∧
      Res f τ (markR cen * (p : ℤ)) := by
  have hone : RF.OrdGE τ 0 (1 : RatFunc 𝕜) := ordGE_one' τ
  have hwne : (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
    intro hcon
    refine hf1 ?_
    have h : (f - 1) * (f + 1) = 0 := by linear_combination hcon
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' hf2
  have hab : RF.ordAt τ (f ^ 2 - 1) = RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) := by
    rw [show (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) from by ring, RF.ordAt_mul τ hf1 hf2]
  have hc0 : 0 ≤ RF.ordAt τ f := hf.resolve_left hfne
  have ha : 0 ≤ RF.ordAt τ (f - 1) := (hf.sub hone).resolve_left hf1
  have hb : 0 ≤ RF.ordAt τ (f + 1) := (hf.add hone).resolve_left hf2
  have hsplit : RF.ordAt τ (f * (f ^ 2 - 1)) = RF.ordAt τ f + RF.ordAt τ (f ^ 2 - 1) :=
    RF.ordAt_mul τ hfne hwne
  rw [IsMarkC, hsplit, hab] at hmark
  have hres := res_of τ hfne hf1 hf2
  by_cases hcen : 0 < RF.ordAt τ f
  · -- centre level: `f(τ) = 0`, `r = −2`
    have ha0 : RF.ordAt τ (f - 1) = 0 := by
      refine ordAt_eq_zero_aux (c := (1 : 𝕜)) one_ne_zero ?_ hcen ha
      rw [show (RatFunc.C (1 : 𝕜) : RatFunc 𝕜) = 1 from map_one _]
      ring
    have hb0 : RF.ordAt τ (f + 1) = 0 := by
      refine ordAt_eq_zero_aux (c := (-1 : 𝕜)) (by norm_num) ?_ hcen hb
      rw [show (RatFunc.C (-1 : 𝕜) : RatFunc 𝕜) = -1 from by rw [map_neg, map_one]]
      ring
    refine ⟨true, (RF.ordAt τ f).toNat, by omega, ?_, ?_, ?_, ?_⟩
    · show RF.ordAt τ f = (((RF.ordAt τ f).toNat : ℕ) : ℤ)
      omega
    · show ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) ≠ 0
      exact pow_ne_zero A hwne
    · show RF.ordAt τ ((f ^ 2 - 1 : RatFunc 𝕜) ^ A) = 0
      rw [RF.ordAt_pow, hab, ha0, hb0]
      ring
    · have hN : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f
          = markR true * ((RF.ordAt τ f).toNat : ℤ) := by
        simp only [markR]
        omega
      rw [hN] at hres
      exact hres
  · -- outer level: `f(τ) = ±1`, `r = 1`
    have hc0' : RF.ordAt τ f = 0 := by omega
    refine ⟨false, (RF.ordAt τ (f ^ 2 - 1)).toNat, by omega, ?_, ?_, ?_, ?_⟩
    · show RF.ordAt τ (f ^ 2 - 1) = (((RF.ordAt τ (f ^ 2 - 1)).toNat : ℕ) : ℤ)
      omega
    · show (f ^ s) ≠ 0
      exact pow_ne_zero s hfne
    · show RF.ordAt τ (f ^ s) = 0
      rw [RF.ordAt_pow, hc0', mul_zero]
    · have hN : RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f
          = markR false * ((RF.ordAt τ (f ^ 2 - 1)).toNat : ℤ) := by
        simp only [markR]
        omega
      rw [hN] at hres
      exact hres

/-- **(M) at a common marked point, with the caller side discharged.**  `hmarks` is exactly the
output of the `marks` certificate replay (`JSP773.TriC4.marks_low` / `marks_middle` /
`marks_high`). -/
theorem ordGE_Jval_common_mark (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.OrdGE τ 0 f) (hfne : f ≠ 0) (hf1 : f - 1 ≠ 0) (hf2 : f + 1 ≠ 0)
    (hg : RF.OrdGE τ 0 g) (hgne : g ≠ 0) (hg1 : g - 1 ≠ 0) (hg2 : g + 1 ≠ 0)
    (hmarks : ∀ (centF centG : Bool) (X Y p q : ℕ) (D₁ D₂ : List ℕ),
      1 ≤ X → 1 ≤ Y → 1 ≤ p → 1 ≤ q → p * X + q * Y + D₁.sum + D₂.sum < c.w →
      specCoef c centF centG X Y p q D₁ D₂ = 0)
    (hmf : IsMarkC f τ) (hmg : IsMarkC g τ) : RF.OrdGE τ 0 (Jval c f g) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨cenF, p, hp, hpord, hufne, huf, hresf⟩ := mark_data c.s c.A hf hfne hf1 hf2 hmf
  obtain ⟨cenG, q, hq, hqord, hugne, hug, hresg⟩ := mark_data c.t0 c.B hg hgne hg1 hg2 hmg
  have hvf : markVal cenF cenG f g τ p q Var.wf = (if cenF then f else f ^ 2 - 1) := rfl
  have hvg : markVal cenF cenG f g τ p q Var.wg = (if cenG then g else g ^ 2 - 1) := rfl
  refine ordGE_Jval_mark_expand c hc cenF cenG (p := p) (q := q) ?_ ?_
    (fun i hi => markVal_S_ordGE cenF cenG f g τ p q hresf hi)
    (fun i hi => markVal_T_ordGE cenF cenG f g τ p q hresg hi)
    hufne hugne huf hug
    (fun X Y D₁ D₂ hX hY hlt => hmarks cenF cenG X Y p q D₁ D₂ hX hY hp hq hlt)
  · refine Or.inr (le_of_eq ?_)
    rw [hvf, hpord]
  · refine Or.inr (le_of_eq ?_)
    rw [hvg, hqord]

end JSP773.TriC7

end
