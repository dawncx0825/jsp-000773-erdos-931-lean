import JSP773.TriC2Val
import JSP773.TriC3Sound

/-!
# Appendix C (k = ℓ = 3): the exclusion theorem (the Theorem X analogue, plan_C §1.7, §2.3, T14)

`exclusion_onePole` and `exclusion_twoPole` are the Appendix C analogues of
`JSP773.EqB.exclusion_onePole` / `exclusion_twoPole`: from

* **(M)** regularity at every common marked point — the hypothesis `hmark`, which is what the
  certificate's `marks` check delivers (plan_C §1.4; `JSP773.TriC1.marks_sound` →
  `JSP773.TriC2.coeff_Pi` → the local expansion),
* **(L)** the pole bound at a lone unmatched point and **(R)** regularity elsewhere
  (`JSP773.TriC2.ordGE_Jval_lone`, `ordGE_Jval_regular`, proved),
* **(Z)** / the order at infinity (`ordGE_Jval_pole`, `infGE_Jval`, proved from the slack
  inequality `SlackOK`, which `slack_of_slackOK` below derives from `JSP773.TriC3.slackOK`),
* **`J ≠ 0`** — the hypothesis `hJne`, which is the leading-term computation of plan_C §1.6
  (task T12) together with `noroot` (task T13, proved in `JSP773.TriC3`),

the differential `J` would be a nonzero rational function that is regular everywhere except for a
pole of order `≤ w − 1` at one point and vanishes to order `> w − 1` at infinity — impossible
(`JSP773.RF.eq_zero_of_orders`, `eq_zero_of_orders_two`).

**What still has to be supplied** to reach `IsEmpty (OnePoleData 3 3)` / `IsEmpty (TwoPoleData 3 3)`:

1. `hmark`, i.e. plan_C tasks T7/T9 for the analytic side — `JSP773.TriC2Exp.coeff_Pi` is the
   formal half — plus **T15**, the `decide +kernel` replay of `blockOKT` for the three
   certificates, which feeds `JSP773.TriC1.marks_sound`;
2. `hJne`, i.e. the leading coefficient `λ μ⁻¹ (−2m)^w P(ρ)/w!` of plan_C §1.6 (T12) and
   `JSP773.TriC3.noroot_sound` (T13);
3. the coordinate translation `f = F + 2`, `g = G + 2` (plan_C §1.1), the choice of certificate by
   the range of `ρ = n/m` (plan_C §2.3), and the milestones `m < n`
   (`JSP773.OnePoleData.not_equal_degree` / `TwoPoleData.not_equal_degree`) and `2n < 3m`
   (`OnePoleData.strict_degree_bound_equal` / `TwoPoleData.strict_degree_bound`), which fix the
   slope range `ρ ∈ (1, 3/2)` the certificates cover.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC2

open Polynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

/-! ## Order-zero constants at infinity -/

private lemma ordInf_one' : RF.ordInf (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
  simp

/-- A coordinate with a pole at infinity is none of `0`, `1`, `−1`. -/
lemma coord_ne {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    f ≠ 0 ∧ f - 1 ≠ 0 ∧ f + 1 ≠ 0 ∧ (f ^ 2 - 1 : RatFunc 𝕜) ≠ 0 := by
  have hz : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
    unfold RF.ordInf RatFunc.intDegree
    simp [RatFunc.num_zero, RatFunc.denom_zero]
  have h0 : f ≠ 0 := by
    intro h
    rw [h, hz] at hf
    omega
  have h1 : f - 1 ≠ 0 := by
    intro h
    have hf1 : f = 1 := by linear_combination h
    rw [hf1, ordInf_one'] at hf
    omega
  have h2 : f + 1 ≠ 0 := by
    intro h
    have hf1 : f = -1 := by linear_combination h
    rw [hf1, RF.ordInf_neg, ordInf_one'] at hf
    omega
  refine ⟨h0, h1, h2, ?_⟩
  intro hc
  have hfac : (f - 1) * (f + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hfac with h | h
  · exact h1 h
  · exact h2 h

/-! ## The slack inequality from the certificate check (task T11, `JSP773.TriC3`) -/

private lemma mem_classesGo (c : Cert) : ∀ (js : List Jet) (rss : List (List Row)),
    js.length = rss.length → ∀ (k : ℕ) (r : Row), r ∈ rss.getD k [] →
      (TriC3.rowI c (js.getD k ⟨0, 0, []⟩).u r.a,
        TriC3.rowJ c (js.getD k ⟨0, 0, []⟩).v r.b) ∈ TriC3.classesGo c js rss
  | [], [], _, k, r, hr => by
      rw [List.getD_nil] at hr
      exact absurd hr (by simp)
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | jt :: js, rs :: rss, hlen, 0, r, hr => by
      rw [TriC3.classesGo, List.mem_append]
      refine Or.inl (List.mem_map.2 ⟨r, ?_, rfl⟩)
      simpa using hr
  | jt :: js, rs :: rss, hlen, k + 1, r, hr => by
      rw [TriC3.classesGo, List.mem_append]
      refine Or.inr ?_
      simp only [List.getD_cons_succ] at hr ⊢
      exact mem_classesGo c js rss (by simpa using hlen) k r hr

/-- **The slack inequality of plan_C §1.6 from the certificate check `slackOK`** (task T11,
proved in `JSP773.TriC3`): on the closed slope range every row satisfies `n − m ≤ m I + n J′`. -/
theorem slack_of_slackOK (c : Cert) (hlen : c.rows.length = c.jets.length)
    {ln ld hn hd : ℤ} (h : TriC3.slackOK c ln ld hn hd (-1) 1 = true) {m n : ℕ} (hm : 1 ≤ m)
    (hlo : ln * (m : ℤ) ≤ ld * (n : ℤ)) (hhi : hd * (n : ℤ) ≤ hn * (m : ℤ)) : SlackOK c m n := by
  intro k r hr
  have hmem : (TriC3.rowI c (c.jets.getD k ⟨0, 0, []⟩).u r.a,
      TriC3.rowJ c (c.jets.getD k ⟨0, 0, []⟩).v r.b) ∈ TriC3.rowClasses c := by
    rw [TriC3.rowClasses]
    exact mem_classesGo c c.jets c.rows hlen.symm k r hr
  have hmain := TriC3.slack_main h hmem (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ)) hlo hhi
  rw [TriC3.rowI, TriC3.rowJ] at hmain
  rw [Iv, Jv]
  exact hmain

/-! ## The exclusion theorems -/

/-- **Theorem X for Appendix C, one pole** (plan_C §1.7, first bullet).  Polynomial coordinates
`f`, `g` with poles of orders `m < n` at infinity, marked points matching away from one point `δ`:
with the certificate's marked-point regularity and `J ≠ 0`, there is no such configuration. -/
theorem exclusion_onePole (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hslack : SlackOK c m n) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkC f τ ↔ IsMarkC g τ))
    (hmark : ∀ τ : 𝕜, IsMarkC f τ → IsMarkC g τ → RF.OrdGE τ 0 (Jval c f g))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨hfne, hf1, hf2, hfw⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, hgw⟩ := coord_ne (by omega : 1 ≤ n) hginf
  have hwz : ((c.w - 1 : ℕ) : ℤ) = (c.w : ℤ) - 1 := by
    have h1 : 1 ≤ c.w := by omega
    push_cast [Nat.cast_sub h1]
    ring
  have hef : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ell f) := fun τ => (res_of τ hfne hf1 hf2).ordGE_neg_one
  have heg : ∀ τ : 𝕜, RF.OrdGE τ (-1) (ell g) := fun τ => (res_of τ hgne hg1 hg2).ordGE_neg_one
  -- away from `δ`: both marked (certificate) or neither (regularity)
  have hfin : ∀ τ : 𝕜, τ ≠ δ → RF.OrdGE τ 0 (Jval c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkC f τ
    · exact hmark τ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkC g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_Jval_regular c (hfreg τ) (hgreg τ)
        (ordGE_ell_of_not_mark (hfreg τ) hfne hf1 hf2 hmk)
        (ordGE_ell_of_not_mark (hgreg τ) hgne hg1 hg2 hmg)
  -- at `δ`: a pole of order at most `w - 1`
  have hδ : RF.OrdGE δ (-((c.w - 1 : ℕ) : ℤ)) (Jval c f g) := by
    have hbound : RF.OrdGE δ (1 - (c.w : ℤ)) (Jval c f g) := by
      by_cases hmk : IsMarkC f δ
      · exact ordGE_Jval_lone c hjets (hfreg δ) (hgreg δ) (hef δ) (heg δ)
          (Or.inl (ordGE_pre_of_mark c.s c.A hs hA (hfreg δ) hfne hfw hmk))
      · by_cases hmg : IsMarkC g δ
        · exact ordGE_Jval_lone c hjets (hfreg δ) (hgreg δ) (hef δ) (heg δ)
            (Or.inr (ordGE_pre_of_mark c.t0 c.B ht0 hB (hgreg δ) hgne hgw hmg))
        · exact (ordGE_Jval_regular c (hfreg δ) (hgreg δ)
            (ordGE_ell_of_not_mark (hfreg δ) hfne hf1 hf2 hmk)
            (ordGE_ell_of_not_mark (hgreg δ) hgne hg1 hg2 hmg)).mono (by omega)
    exact hbound.mono (by omega)
  -- at infinity: vanishing to order `> w - 1`
  have hinf : RF.InfGE (((c.w - 1 : ℕ) : ℤ) + 1) (Jval c f g) := by
    refine (infGE_Jval c hjets hm (by omega) hfinf hginf hslack).mono ?_
    omega
  exact hJne (RF.eq_zero_of_orders _ δ (c.w - 1) hfin hδ hinf)

/-- **Theorem X for Appendix C, two poles** (plan_C §1.7, second bullet).  Laurent coordinates with
poles of orders `m < n` at both `0` and `∞` and marked points matching on `𝕜 ∖ {0}`. -/
theorem exclusion_twoPole (c : Cert) (hc : certOK c = true) {f g : RatFunc 𝕜} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (hfreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ))
    (hf0 : RF.ordAt 0 f = -(m : ℤ)) (hg0 : RF.ordAt 0 g = -(n : ℤ))
    (hslack : SlackOK c m n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMarkC f τ ↔ IsMarkC g τ))
    (hmark : ∀ τ : 𝕜, τ ≠ 0 → IsMarkC f τ → IsMarkC g τ → RF.OrdGE τ 0 (Jval c f g))
    (hJne : Jval c f g ≠ 0) : False := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  obtain ⟨hfne, hf1, hf2, hfw⟩ := coord_ne hm hfinf
  obtain ⟨hgne, hg1, hg2, hgw⟩ := coord_ne (by omega : 1 ≤ n) hginf
  -- away from `0`: both marked or neither
  have hfin : ∀ τ : 𝕜, τ ≠ 0 → RF.OrdGE τ 0 (Jval c f g) := by
    intro τ hτ
    by_cases hmk : IsMarkC f τ
    · exact hmark τ hτ hmk ((hmatch τ hτ).1 hmk)
    · have hmg : ¬ IsMarkC g τ := fun h2 => hmk ((hmatch τ hτ).2 h2)
      exact ordGE_Jval_regular c (hfreg τ hτ) (hgreg τ hτ)
        (ordGE_ell_of_not_mark (hfreg τ hτ) hfne hf1 hf2 hmk)
        (ordGE_ell_of_not_mark (hgreg τ hτ) hgne hg1 hg2 hmg)
  -- at `0` and at `∞`
  have hzero : RF.OrdGE 0 (-((c.w : ℤ) - ((n : ℤ) - (m : ℤ)))) (Jval c f g) :=
    (ordGE_Jval_pole c hjets hm (by omega) hf0 hg0 hslack).mono (by omega)
  have hinf : RF.InfGE (((c.w : ℤ) - ((n : ℤ) - (m : ℤ))) + 1) (Jval c f g) := by
    refine (infGE_Jval c hjets hm (by omega) hfinf hginf hslack).mono ?_
    have : (m : ℤ) < (n : ℤ) := by exact_mod_cast hmn
    omega
  exact hJne (RF.eq_zero_of_orders_two _ ((c.w : ℤ) - ((n : ℤ) - (m : ℤ))) hfin hzero hinf)

end JSP773.TriC2
