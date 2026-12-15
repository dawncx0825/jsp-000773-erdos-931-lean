import JSP773.TriC7Coord
import JSP773.TriC2
import JSP773.TriC3
import JSP773.TriC3Low
import JSP773.TriC4Middle
import JSP773.TriC6Cert
import JSP773.EqBMile

/-!
# Appendix C (k = ℓ = 3): the assembly (plan_C §1.7, §2.3)

Everything between the proved machinery and the two frozen targets, with the two pieces that are
still in flight (`JSP773/TriC6Lead*.lean` and `JSP773/TriC4Marks*.lean`) carried as the explicit
hypotheses `MarksC` and `MiddleEndsJne`.

* `MarksC c` — the output of the `marks` certificate replay (task T15): `JSP773.TriC4.marks_low`,
  `marks_middle`, `marks_high` have exactly this shape.  Together with `certOK c = true` (which
  `JSP773.TriC7.certOK_of_wf` reduces to `certWF c` plus the already proved `certWF3 c`) these are
  the only hypotheses of this file that are still owed by another agent — apart from the two closed
  endpoints below.
* `MiddleEndsJne 𝕜` — **the two closed endpoints** `ρ = 5/4` and `ρ = 4/3` of `triple-middle`.
  `JSP773.TriC6.Jval_ne_zero_of_cert` needs a *strictly interior* slope (at an endpoint several
  `(I, J′)` classes tie and only their sum vanishes), so the case split below isolates the two
  endpoints and takes `J ≠ 0` there as a hypothesis; it is the `ends`-based variant of
  `JSP773.TriC6.RowsOK` built from `JSP773.TriC3.endsOK` / `ends_sound` together with
  `endsOK_middle_lo` / `endsOK_middle_hi`.  Everything else about `J ≠ 0` is supplied:
  `JSP773.TriC6.Jval_ne_zero_low`, `Jval_ne_zero_high` and `Jval_ne_zero_of_cert` at `certMiddle`.

* `onePole_of_cert` / `twoPole_of_cert` — `JSP773.TriC2.exclusion_onePole` / `exclusion_twoPole`
  with the marked-point hypothesis `hmark` discharged by `JSP773.TriC7.ordGE_Jval_common_mark`.
* `range_data` — **the per-range certificate choice** of plan_C §2.3.  Appendix A's milestones give
  `1 ≤ m < n` and `2n < 3m`, i.e. `ρ = n/m ∈ (1, 3/2)`; the three certificates cover
  `(1, 5/4)`, `[5/4, 4/3]` and `(4/3, 3/2)`.  The case split is the integer trichotomy of
  `4n` against `5m` and then of `3n` against `4m`, which covers `(1, 3/2)` exactly in five cases:
  `4n < 5m` (low), `4n = 5m` (the endpoint `5/4`), `5m < 4n ∧ 3n < 4m` (middle interior),
  `3n = 4m` (the endpoint `4/3`), `4m < 3n` (high).
* `onePole_empty_of` / `twoPole_empty_of` — the two frozen targets, modulo `MarksC`, `certOK` and
  `MiddleEndsJne`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC7

open Polynomial JSP773.TriC0 JSP773.TriC2

/-- **The output of the `marks` certificate replay** (plan_C §1.4 step 4, task T15), as the
assembly consumes it: `JSP773.TriC4.marks_low` / `marks_middle` / `marks_high`. -/
def MarksC (c : Cert) : Prop :=
  ∀ (centF centG : Bool) (X Y p q : ℕ) (D₁ D₂ : List ℕ),
    1 ≤ X → 1 ≤ Y → 1 ≤ p → 1 ≤ q → p * X + q * Y + D₁.sum + D₂.sum < c.w →
    specCoef c centF centG X Y p q D₁ D₂ = 0

/-- **OWED: `J ≠ 0` at the two closed endpoints `ρ = 5/4` and `ρ = 4/3` of `triple-middle`.**

`JSP773.TriC6.Jval_ne_zero_of_cert` covers every slope *strictly inside* a certificate's range, so
the three open ranges `(1, 5/4)`, `(5/4, 4/3)`, `(4/3, 3/2)` are done
(`JSP773.TriC6.Jval_ne_zero_low`, `Jval_ne_zero_of_cert` at `certMiddle`, `Jval_ne_zero_high`).
At the two endpoints several `(I, J′)` classes tie for the leading degree and only their sum
vanishes, which is `JSP773.TriC3.endsOK` / `ends_sound` with `endsOK_middle_lo` /
`endsOK_middle_hi`; that is an `ends`-based variant of `JSP773.TriC6.RowsOK` and is being built by
another agent.  `JSP773.TriC6.leadInf_Jval` takes its row hypothesis abstractly, so the variant
slots in and then this predicate is discharged by one application of `JSP773.TriC6.Jval_ne_zero`
(whose `hP` is `JSP773.TriC3.middle_leading_ne_zero`, whose range is already closed).

`4 n = 5 m` is `ρ = 5/4` and `3 n = 4 m` is `ρ = 4/3`. -/
def MiddleEndsJne (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : Prop :=
  ∀ (f g : RatFunc 𝕜) (m n : ℕ), 1 ≤ m → 1 ≤ n →
    (4 * (n : ℤ) = 5 * (m : ℤ) ∨ 3 * (n : ℤ) = 4 * (m : ℤ)) →
    RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval certMiddle f g ≠ 0

/-! ## One certificate, generic coefficient field -/

section generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

/-- **One pole, one certificate.**  `JSP773.TriC2.exclusion_onePole` with (M) discharged. -/
theorem onePole_of_cert (c : Cert) (hcOK : certOK c = true) (hmarks : MarksC c)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkC f τ ↔ IsMarkC g τ))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hfne, hf1, hf2, -⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, -⟩ := coord_ne (by omega : 1 ≤ n) hginf
  exact exclusion_onePole c hcOK hm hmn hfreg hgreg hfinf hginf hslack hmatch
    (fun τ hmf hmg => ordGE_Jval_common_mark c hcOK (hfreg τ) hfne hf1 hf2
      (hgreg τ) hgne hg1 hg2 hmarks hmf hmg) hJne

/-- **Two poles, one certificate.**  `JSP773.TriC2.exclusion_twoPole` with (M) discharged. -/
theorem twoPole_of_cert (c : Cert) (hcOK : certOK c = true) (hmarks : MarksC c)
    {f g : RatFunc 𝕜} {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackOK c m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkC f τ ↔ IsMarkC g τ))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hfne, hf1, hf2, -⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, -⟩ := coord_ne (by omega : 1 ≤ n) hginf
  exact exclusion_twoPole c hcOK hm hmn hfreg hgreg hfinf hginf hf0 hg0 hslack hmatch
    (fun τ hτ hmf hmg => ordGE_Jval_common_mark c hcOK (hfreg τ hτ) hfne hf1 hf2
      (hgreg τ hτ) hgne hg1 hg2 hmarks hmf hmg) hJne

end generic

/-! ## The frozen field -/

section frozen

open OAI.NumberTheory.Vojta.Unbounded.Four

attribute [local instance] Classical.decEq

/-- **Leaf.** The marked points of `f = F + 2` are the zeros of `numPoly 3 0 0 F`. -/
lemma isMarkC_triP_numPoly {F : K[X]} (hF : 1 ≤ F.natDegree) (τ : K) :
    IsMarkC (triP F) τ ↔ (numPoly 3 0 0 F).eval τ = 0 := by
  have h : (∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : K) * (τ - 0) ^ 0))
      = ∏ i ∈ Finset.Icc (1 : ℕ) 3, (F.eval τ + (i : K)) :=
    Finset.prod_congr rfl fun i _ => by rw [pow_zero, mul_one]
  rw [isMarkC_triP hF, eval_numPoly, h]

/-- **Leaf.** The frozen `matching` field produces the single admissible unmatched point. -/
lemma exists_lone_tri (D : OnePoleData 3 3) :
    ∃ δ : K, ∀ τ : K, τ ≠ δ →
      ((numPoly 3 0 0 D.F).eval τ = 0 ↔ (numPoly 3 0 0 D.G).eval τ = 0) := by
  obtain ⟨hfin, hcard⟩ := D.matching
  have hsub := (Set.ncard_le_one hfin).1 hcard
  have hex : ∃ δ : K, ∀ τ ∈ xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G), τ = δ := by
    rcases Set.eq_empty_or_nonempty (xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G)) with h | h
    · refine ⟨0, fun τ hτ => ?_⟩
      rw [h] at hτ
      simp at hτ
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun τ hτ => hsub τ hτ x hx⟩
  obtain ⟨δ, hδ⟩ := hex
  refine ⟨δ, fun τ hτ => ?_⟩
  have hnot : τ ∉ xorZeros (numPoly 3 0 0 D.F) (numPoly 3 0 0 D.G) := fun h => hτ (hδ τ h)
  rw [xorZeros, Set.mem_setOf_eq] at hnot
  push_neg at hnot
  refine ⟨hnot.1, fun h => ?_⟩
  by_contra hF
  exact hnot.2 hF h

/-! ## The per-range certificate choice (plan_C §2.3) -/

/-- **The case split on the slope** (plan_C §2.3).  From `1 ≤ m < n` and `2n < 3m` — Appendix A's
milestones for `k = ℓ = 3`, i.e. `ρ = n/m ∈ (1, 3/2)` — one of the three certificates applies, with
its slack inequality and its `J ≠ 0`.  Five cases: the three open ranges are
`JSP773.TriC6.Jval_ne_zero_low` / `Jval_ne_zero_of_cert` at `certMiddle` / `Jval_ne_zero_high`, and
the two closed endpoints `ρ = 5/4`, `ρ = 4/3` are the hypothesis `MiddleEndsJne`. -/
theorem range_data {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hub : 2 * n < 3 * m)
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne 𝕜) :
    ∃ c : Cert, certOK c = true ∧ MarksC c ∧ SlackOK c m n ∧
      ∀ f g : RatFunc 𝕜, RF.ordInf f = -(m : ℤ) → RF.ordInf g = -(n : ℤ) → Jval c f g ≠ 0 := by
  have hn : 1 ≤ n := by omega
  have hmnZ : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
  have hubZ : 2 * (n : ℤ) < 3 * (m : ℤ) := by exact_mod_cast hub
  obtain ⟨-, -, -, -, -, -, hlenL, -, -⟩ := certOK_spec hLok
  obtain ⟨-, -, -, -, -, -, hlenM, -, -⟩ := certOK_spec hMok
  obtain ⟨-, -, -, -, -, -, hlenH, -, -⟩ := certOK_spec hHok
  rcases lt_trichotomy (4 * n) (5 * m) with h1 | h1 | h1
  · -- `ρ ∈ (1, 5/4)`: `triple-low`
    have h1Z : 4 * (n : ℤ) < 5 * (m : ℤ) := by exact_mod_cast h1
    exact ⟨certLow, hLok, hLm,
      slack_of_slackOK certLow hlenL JSP773.TriC3.slackOK_low hm (by omega) (by omega),
      fun f g hf hg => JSP773.TriC6.Jval_ne_zero_low hm hn hmnZ h1Z hf hg⟩
  · -- the closed endpoint `ρ = 5/4`
    have h1Z : 4 * (n : ℤ) = 5 * (m : ℤ) := by exact_mod_cast h1
    exact ⟨certMiddle, hMok, hMm,
      slack_of_slackOK certMiddle hlenM JSP773.TriC3.slackOK_middle hm (by omega) (by omega),
      fun f g hf hg => hEnds f g m n hm hn (Or.inl h1Z) hf hg⟩
  · have h1Z : 5 * (m : ℤ) < 4 * (n : ℤ) := by exact_mod_cast h1
    rcases lt_trichotomy (3 * n) (4 * m) with h2 | h2 | h2
    · -- `ρ ∈ (5/4, 4/3)`: `triple-middle`, strictly interior
      have h2Z : 3 * (n : ℤ) < 4 * (m : ℤ) := by exact_mod_cast h2
      exact ⟨certMiddle, hMok, hMm,
        slack_of_slackOK certMiddle hlenM JSP773.TriC3.slackOK_middle hm (by omega) (by omega),
        fun f g hf hg => JSP773.TriC6.Jval_ne_zero_of_cert certMiddle
          JSP773.TriC3.certWF3_middle JSP773.TriC6.certDescOK_middle
          JSP773.TriC3.slackOK_middle JSP773.TriC3.norootOK_middle hm hn h1Z h2Z hf hg⟩
    · -- the closed endpoint `ρ = 4/3`
      have h2Z : 3 * (n : ℤ) = 4 * (m : ℤ) := by exact_mod_cast h2
      exact ⟨certMiddle, hMok, hMm,
        slack_of_slackOK certMiddle hlenM JSP773.TriC3.slackOK_middle hm (by omega) (by omega),
        fun f g hf hg => hEnds f g m n hm hn (Or.inr h2Z) hf hg⟩
    · -- `ρ ∈ (4/3, 3/2)`: `triple-high`
      have h2Z : 4 * (m : ℤ) < 3 * (n : ℤ) := by exact_mod_cast h2
      exact ⟨certHigh, hHok, hHm,
        slack_of_slackOK certHigh hlenH JSP773.TriC3.slackOK_high hm (by omega) (by omega),
        fun f g hf hg => JSP773.TriC6.Jval_ne_zero_high hm hn h2Z hubZ hf hg⟩

/-! ## The two targets, modulo the two in-flight layers -/

/-- **Appendix C, one pole**, modulo the `marks` replay and the two closed endpoints. -/
theorem onePole_empty_of
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne K) :
    IsEmpty (OnePoleData 3 3) := by
  refine ⟨fun D => ?_⟩
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree :=
    lt_of_le_of_ne D.deg_le fun h => D.not_equal_degree (by norm_num) le_rfl h
  have hn : 1 ≤ D.G.natDegree := by omega
  have hub : 2 * D.G.natDegree < 3 * D.F.natDegree := by
    have h := OnePoleData.strict_degree_bound_equal (k := 3) (by norm_num) D
    omega
  obtain ⟨c, hcOK, hmarks, hsl, hJ⟩ :=
    range_data hm hmn hub hLok hLm hMok hMm hHok hHm hEnds
  obtain ⟨δ, hδ⟩ := exists_lone_tri D
  have hfinf : RF.ordInf (triP D.F) = -(D.F.natDegree : ℤ) := ordInf_triP D.F
  have hginf : RF.ordInf (triP D.G) = -(D.G.natDegree : ℤ) := ordInf_triP D.G
  refine onePole_of_cert c hcOK hmarks hm hmn (triP_reg D.F) (triP_reg D.G) hfinf hginf hsl
    (δ := δ) ?_ (hJ _ _ hfinf hginf)
  intro τ hτ
  rw [isMarkC_triP_numPoly hm τ, isMarkC_triP_numPoly hn τ]
  exact hδ τ hτ

/-- **Appendix C, two poles**, modulo the `marks` replay and the two closed endpoints. -/
theorem twoPole_empty_of
    (hLok : certOK certLow = true) (hLm : MarksC certLow)
    (hMok : certOK certMiddle = true) (hMm : MarksC certMiddle)
    (hHok : certOK certHigh = true) (hHm : MarksC certHigh)
    (hEnds : MiddleEndsJne K) :
    IsEmpty (TwoPoleData 3 3) := by
  refine ⟨fun D => ?_⟩
  have hm : 1 ≤ D.m := D.m_pos
  have hmn : D.m < D.n :=
    lt_of_le_of_ne D.m_le fun h => D.not_equal_degree (by norm_num) le_rfl h
  have hn : 1 ≤ D.n := by omega
  have hub : 2 * D.n < 3 * D.m := by
    have h := TwoPoleData.strict_degree_bound (k := 3) (ℓ := 3) (by norm_num) le_rfl D
    omega
  obtain ⟨c, hcOK, hmarks, hsl, hJ⟩ :=
    range_data hm hmn hub hLok hLm hMok hMm hHok hHm hEnds
  have hfinf : RF.ordInf (triL D.m D.F) = -(D.m : ℤ) := ordInf_triL hm D.degF
  have hginf : RF.ordInf (triL D.n D.G) = -(D.n : ℤ) := ordInf_triL hn D.degG
  refine twoPole_of_cert c hcOK hmarks hm hmn (fun τ hτ => triL_reg hm D.F0 hτ)
    (fun τ hτ => triL_reg hn D.G0 hτ) hfinf hginf (ordAt_triL_zero hm D.F0)
    (ordAt_triL_zero hn D.G0) hsl ?_ (hJ _ _ hfinf hginf)
  intro τ hτ
  rw [isMarkC_triL hm D.F0 hτ, isMarkC_triL hn D.G0 hτ]
  exact D.matching τ hτ

end frozen

end JSP773.TriC7

end
