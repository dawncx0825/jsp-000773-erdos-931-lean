import JSP773.EqBMark
import JSP773.EqBPole

/-!
# Theorem X: the unified exclusion theorem of Appendix B

**Leaves of this file** (a small tight group: the same argument twice, once for polynomial and once
for Laurent coordinates).

Plan: plan_B §1.6 ("定理 X"), §2.4 (`exclusion`), task **B7**.  Paper: B §2 last paragraph
(the case `w = 3`) and B §5.2 last paragraph (the general case).

Given a coefficient table of constant weight `w` whose local certificates hold at every ordered
pair of grid levels and every pair of local degrees, and whose slacks `I m + L n` are all positive
with a unique minimum, neither configuration exists.

**The argument** (identical in both cases; `e = w - 1`):
* every `τ` which is not the exceptional point is either a common mark — then
  `EqBMark.ordGE_Jv_mark` gives `ord_τ J ≥ 0` (here the matching hypothesis is used, and *only*
  here: a mark of `f` is a mark of `g`) — or a mark of neither, and then
  `EqBPole.ordGE_termV_regular` applies termwise;
* at the exceptional point: `ord ≥ -(w-1)` — in the one-pole case by
  `EqBPole.ordGE_termV_lone(')` if `δ` is an unmatched mark, by `ordGE_Jv_mark` if it happens to be
  a common mark, and by `ordGE_termV_regular` if it is no mark at all (all three cases must be
  handled: `δ` is only *allowed* to be unmatched); in the two-pole case by
  `EqBPole.ordAt_termV_pole`, since `ord_0 (term) = I m + L n - w ≥ 1 - w`;
* at infinity `ord_∞ (term) = I m + L n + w ≥ w + 1` (`EqBPole.ordInf_termV`), so
  `RF.InfGE (e+1) J`;
* hence `J = 0` by `RF.eq_zero_of_orders` (one pole) resp. `RF.eq_zero_of_orders_two` (two poles);
* but `EqBPole.ne_zero_of_unique_min_ordInf` makes `J ≠ 0`, because the unique least-slack term has
  strictly least order at infinity.  Contradiction.

**Hints.**
* Keep the two proofs textually parallel; the only real difference is the exceptional point and the
  global lemma.  Factor the shared parts (the `τ ≠ δ` case analysis, the `∞` bound, the
  nonvanishing) into private lemmas with hypotheses `ord_∞ f = -m`, `ord_∞ g = -n`, and a
  `∀ τ ≠ δ` matching assumption.
* `ord_∞ (polyF F) = -F.natDegree` is `RF.ordInf_ofPoly`; for the Laurent coordinate
  `ord_∞ (lauF F m) = -(F.natDegree - m) = -m` and `ord_0 (lauF F m) = -m` use
  `RF.ordInf_div_poly`, `RF.ordAt_div_poly`, `degF`, and `F.eval 0 ≠ 0`
  (`Polynomial.rootMultiplicity_eq_zero`).
* The marked points of a polynomial coordinate are finite in number, but the proof does not need
  that: `RF.eq_zero_of_orders` quantifies over all `τ`.
* Estimated 300 lines for the two together.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

/-! ### Private additions to the `RF` calculus

`JSP773.RF` keeps a few trivialities private; we re-derive the ones we need. -/

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
  rw [h, RF.ordAt_C τ one_ne_zero]

private lemma ordInf_C' (c : 𝕜) : RF.ordInf (RatFunc.C c : RatFunc 𝕜) = 0 := by
  have h : (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
  rw [h, RF.ordInf_ofPoly]
  simp

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)

/-- The order of a product of nonzero factors. -/
private lemma ordAt_prod' {ι : Type*} {τ : 𝕜} {s : Finset ι} {F : ι → RatFunc 𝕜}
    (h : ∀ i ∈ s, F i ≠ 0) : RF.ordAt τ (∏ i ∈ s, F i) = ∑ i ∈ s, RF.ordAt τ (F i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [ordAt_one' τ]
  | cons i s hi ih =>
    have hmem : ∀ j ∈ s, F j ≠ 0 := fun j hj => h j (Finset.mem_cons_of_mem hj)
    rw [Finset.prod_cons, Finset.sum_cons,
      RF.ordAt_mul τ (h i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr hmem), ih hmem]

/-- A coordinate with a pole is not a grid constant, so no factor of `P` degenerates. -/
private lemma sub_C_ne_zero_of_ordInf {k m : ℕ} {f : RatFunc 𝕜} (hm : 1 ≤ m)
    (hf : RF.ordInf f = -(m : ℤ)) : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0 := by
  intro i _ hc
  rw [sub_eq_zero] at hc
  rw [hc, ordInf_C'] at hf
  omega

/-- At a point where `f` is regular, `ord_τ P(f)` is `0` exactly off the marked points, and at
least `1` on them. -/
private lemma Pat_facts {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0) :
    (¬ IsMark k f τ → RF.ordAt τ (Pat k f) = 0) ∧ (IsMark k f τ → 1 ≤ RF.ordAt τ (Pat k f)) := by
  classical
  have hge : ∀ i ∈ Finset.range k, 0 ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := fun i hi =>
    (hf.sub (RF.OrdGE.C τ _)).resolve_left (hne i hi)
  have hsum : RF.ordAt τ (Pat k f)
      = ∑ i ∈ Finset.range k, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := ordAt_prod' hne
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne0
    exact hm ⟨i, Finset.mem_range.mp hi, by have := hge i hi; omega⟩
  · obtain ⟨i, hi, hposi⟩ := hm
    rw [hsum]
    have h1 : (1 : ℤ) ≤ RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) := by omega
    exact le_trans h1 (Finset.single_le_sum hge (Finset.mem_range.mpr hi))

/-! ### The shared local analysis away from the exceptional point -/

/-- At a point where both coordinates are regular and the marked-point condition is matched,
`J` is regular.  (Common mark: the local certificate; no mark: every term is regular.) -/
private lemma ordGE_Jv_matched {k w : ℕ} {ι : Type*} (hk : 2 ≤ k)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0)
    (hgne : ∀ i ∈ Finset.range k, g - RatFunc.C (gv 𝕜 k i) ≠ 0)
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hiff : IsMark k f τ ↔ IsMark k g τ) :
    RF.OrdGE τ 0 (Jv k s tm Cc f g) := by
  classical
  by_cases hmf : IsMark k f τ
  · obtain ⟨i, hi, hposi⟩ := hmf
    obtain ⟨j, hj, hposj⟩ := hiff.mp ⟨i, hi, hposi⟩
    obtain ⟨p, hp⟩ : ∃ p : ℕ, RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ) :=
      ⟨(RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j)) = (q : ℤ) :=
      ⟨(RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j))).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    exact ordGE_Jv_mark hk hi hj hp1 hq1 hp hq hwt (hcert i hi j hj p q hp1 hq1)
  · have hmg : ¬ IsMark k g τ := fun h => hmf (hiff.mpr h)
    have hPf : RF.ordAt τ (Pat k f) = 0 := (Pat_facts hf hfne).1 hmf
    have hPg : RF.ordAt τ (Pat k g) = 0 := (Pat_facts hg hgne).1 hmg
    have hPf0 : Pat k f ≠ 0 := Finset.prod_ne_zero_iff.mpr hfne
    have hPg0 : Pat k g ≠ 0 := Finset.prod_ne_zero_iff.mpr hgne
    simp only [Jv]
    refine RF.OrdGE.sum fun x _ => ?_
    simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
      (ordGE_termV_regular hf hg hPf hPg hPf0 hPg0 (tm x))

/-- At a point where both coordinates are regular, even an *unmatched* mark costs at most a pole
of order `w - 1`. -/
private lemma ordGE_Jv_away {k w : ℕ} {ι : Type*} (hk : 2 ≤ k) (hw : 1 ≤ w)
    {f g : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f) (hg : RF.OrdGE τ 0 g)
    (hfne : ∀ i ∈ Finset.range k, f - RatFunc.C (gv 𝕜 k i) ≠ 0)
    (hgne : ∀ i ∈ Finset.range k, g - RatFunc.C (gv 𝕜 k i) ≠ 0)
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q) :
    RF.OrdGE τ (1 - (w : ℤ)) (Jv k s tm Cc f g) := by
  classical
  have hPf0 : Pat k f ≠ 0 := Finset.prod_ne_zero_iff.mpr hfne
  have hPg0 : Pat k g ≠ 0 := Finset.prod_ne_zero_iff.mpr hgne
  by_cases hmf : IsMark k f τ
  · by_cases hmg : IsMark k g τ
    · exact (ordGE_Jv_matched hk hf hg hfne hgne hwt hcert (iff_of_true hmf hmg)).mono (by omega)
    · have hPf : 1 ≤ RF.ordAt τ (Pat k f) := (Pat_facts hf hfne).2 hmf
      have hPg : RF.ordAt τ (Pat k g) = 0 := (Pat_facts hg hgne).1 hmg
      simp only [Jv]
      refine RF.OrdGE.sum fun x hx => ?_
      simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
        (ordGE_termV_lone hw hf hg hPf hPg hPf0 hPg0 (hwt x hx))
  · by_cases hmg : IsMark k g τ
    · have hPf : RF.ordAt τ (Pat k f) = 0 := (Pat_facts hf hfne).1 hmf
      have hPg : 1 ≤ RF.ordAt τ (Pat k g) := (Pat_facts hg hgne).2 hmg
      simp only [Jv]
      refine RF.OrdGE.sum fun x hx => ?_
      simpa using (RF.OrdGE.C τ ((Cc x : ℚ) : 𝕜)).mul
        (ordGE_termV_lone' hw hf hg hPf hPg hPf0 hPg0 (hwt x hx))
    · exact (ordGE_Jv_matched hk hf hg hfne hgne hwt hcert (iff_of_false hmf hmg)).mono (by omega)

/-- At a common pole of the coordinates the slack bounds the pole order of `J` by `w - 1`. -/
private lemma ordGE_Jv_pole {k w m n : ℕ} {ι : Type*} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {f g : RatFunc 𝕜} {τ : 𝕜}
    (hf : RF.ordAt τ f = -(m : ℤ)) (hg : RF.ordAt τ g = -(n : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n) :
    RF.OrdGE τ (1 - (w : ℤ)) (Jv k s tm Cc f g) := by
  classical
  simp only [Jv]
  refine RF.OrdGE.sum fun x hx => ?_
  rcases eq_or_ne (Cc x) 0 with hc | hc
  · exact Or.inl (by simp [hc])
  · obtain ⟨hne, hord⟩ := ordAt_termV_pole hk hm hn hmn hf hg (tm x)
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    have h1 : 0 < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := hpos x hx hc
    have h2 : (tm x).wt = w := hwt x hx
    refine Or.inr ?_
    rw [RF.ordAt_mul τ (C_ne_zero' hcK) hne, RF.ordAt_C τ hcK, hord, h2]
    linarith

/-! ### The behaviour at infinity: the source of the contradiction -/

/-- At infinity every term vanishes to order `> w`, and the unique least-slack term makes `J`
nonzero. -/
private lemma Jv_inf {k w m n : ℕ} {ι : Type*} (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) {f g : RatFunc 𝕜}
    (hf : RF.ordInf f = -(m : ℤ)) (hg : RF.ordInf g = -(n : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 → (tm x₀).slack k m n < (tm x).slack k m n) :
    RF.InfGE (w : ℤ) (Jv k s tm Cc f g) ∧ Jv k s tm Cc f g ≠ 0 := by
  classical
  have hterm : ∀ x : ι, termV k f g (tm x) ≠ 0 ∧
      RF.ordInf (termV k f g (tm x))
        = (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) + ((tm x).wt : ℤ) :=
    fun x => ordInf_termV hk hm hn hmn hf hg (tm x)
  have hCord : ∀ x : ι, Cc x ≠ 0 →
      RF.ordInf (RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x))
        = (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) + ((tm x).wt : ℤ) := by
    intro x hc
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    rw [RF.ordInf_mul (C_ne_zero' hcK) (hterm x).1, ordInf_C', zero_add, (hterm x).2]
  have hne : ∀ x : ι, Cc x ≠ 0 → RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x) ≠ 0 := by
    intro x hc
    have hcK : ((Cc x : ℚ) : 𝕜) ≠ 0 := by exact_mod_cast hc
    exact mul_ne_zero (C_ne_zero' hcK) (hterm x).1
  constructor
  · simp only [Jv]
    refine RF.InfGE.sum fun x hx => ?_
    rcases eq_or_ne (Cc x) 0 with hc | hc
    · exact Or.inl (by simp [hc])
    · refine Or.inr ?_
      have h1 : 0 < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := hpos x hx hc
      simp only [hCord x hc, hwt x hx]
      linarith
  · simp only [Jv]
    refine (ne_zero_of_unique_min_ordInf
      (fun x => RatFunc.C ((Cc x : ℚ) : 𝕜) * termV k f g (tm x)) hx₀ (hne x₀ hc₀) ?_).1
    intro x hx hxne
    rcases eq_or_ne (Cc x) 0 with hc | hc
    · exact Or.inl (by simp [hc])
    · refine Or.inr ?_
      have h1 : (tm x₀).Iv k * (m : ℤ) + (tm x₀).Lv k * (n : ℤ)
          < (tm x).Iv k * (m : ℤ) + (tm x).Lv k * (n : ℤ) := huniq x hx hxne hc
      simp only [hCord x hc, hCord x₀ hc₀, hwt x hx, hwt x₀ hx₀]
      linarith

/-- **Theorem X, one pole.  Leaf (medium–hard — plan_B task B7).**  Polynomial coordinates of
degrees `m ≠ n`, at most one unmatched marked point. -/
theorem exclusion_onePole {k w : ℕ} {ι : Type*} (hk : 4 ≤ k) (hw : 1 ≤ w)
    {F G : 𝕜[X]} (hmF : 1 ≤ F.natDegree) (hmG : 1 ≤ G.natDegree)
    (hmn : F.natDegree ≠ G.natDegree) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMark k (polyF F) τ ↔ IsMark k (polyF G) τ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k F.natDegree G.natDegree)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 →
      (tm x₀).slack k F.natDegree G.natDegree < (tm x).slack k F.natDegree G.natDegree) :
    False := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hfinf : RF.ordInf (polyF F : RatFunc 𝕜) = -(F.natDegree : ℤ) := RF.ordInf_ofPoly F
  have hginf : RF.ordInf (polyF G : RatFunc 𝕜) = -(G.natDegree : ℤ) := RF.ordInf_ofPoly G
  have hfne := sub_C_ne_zero_of_ordInf (k := k) hmF hfinf
  have hgne := sub_C_ne_zero_of_ordInf (k := k) hmG hginf
  have hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 (polyF F : RatFunc 𝕜) := fun τ => RF.OrdGE.ofPoly τ F
  have hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 (polyF G : RatFunc 𝕜) := fun τ => RF.OrdGE.ofPoly τ G
  obtain ⟨hinf, hJne⟩ :=
    Jv_inf (k := k) (s := s) (tm := tm) (Cc := Cc) hk2 hmF hmG hmn hfinf hginf hwt hpos hx₀ hc₀
      huniq
  refine hJne (RF.eq_zero_of_orders _ δ (w - 1) ?_ ?_ ?_)
  · intro τ hτ
    exact ordGE_Jv_matched hk2 (hfreg τ) (hgreg τ) hfne hgne hwt hcert (hmatch τ hτ)
  · exact (ordGE_Jv_away hk2 hw (hfreg δ) (hgreg δ) hfne hgne hwt hcert).mono (by omega)
  · exact hinf.mono (by omega)

/-- **Theorem X, two poles.  Leaf (medium–hard — plan_B task B7).**  Laurent coordinates
`F/t^m`, `G/t^n` with poles of orders `m ≠ n` at both `0` and `∞`, and identical marked
preimages on `𝕜 ∖ {0}`. -/
theorem exclusion_twoPole {k w : ℕ} {ι : Type*} (hk : 4 ≤ k) (hw : 1 ≤ w)
    {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * n)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → (IsMark k (lauF F m) τ ↔ IsMark k (lauF G n) τ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : ∀ i < k, ∀ j < k, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q)
    (hpos : ∀ x ∈ s, Cc x ≠ 0 → 0 < (tm x).slack k m n)
    {x₀ : ι} (hx₀ : x₀ ∈ s) (hc₀ : Cc x₀ ≠ 0)
    (huniq : ∀ x ∈ s, x ≠ x₀ → Cc x ≠ 0 → (tm x₀).slack k m n < (tm x).slack k m n) :
    False := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  have hXm : ((X : 𝕜[X]) ^ m) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hXn : ((X : 𝕜[X]) ^ n) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  -- the order at infinity
  have hfinf : RF.ordInf (lauF F m : RatFunc 𝕜) = -(m : ℤ) := by
    have h : RF.ordInf (RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) : RatFunc 𝕜)
        = (((X : 𝕜[X]) ^ m).natDegree : ℤ) - (F.natDegree : ℤ) := RF.ordInf_div_poly hFne hXm
    rw [Polynomial.natDegree_X_pow, hdF] at h
    rw [show (lauF F m : RatFunc 𝕜) = RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) from rfl, h]
    push_cast
    ring
  have hginf : RF.ordInf (lauF G n : RatFunc 𝕜) = -(n : ℤ) := by
    have h : RF.ordInf (RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) : RatFunc 𝕜)
        = (((X : 𝕜[X]) ^ n).natDegree : ℤ) - (G.natDegree : ℤ) := RF.ordInf_div_poly hGne hXn
    rw [Polynomial.natDegree_X_pow, hdG] at h
    rw [show (lauF G n : RatFunc 𝕜) = RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) from rfl, h]
    push_cast
    ring
  -- the order at the finite pole `0`
  have hrmX : ∀ e : ℕ, ((X : 𝕜[X]) ^ e).rootMultiplicity 0 = e := by
    intro e
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (R := 𝕜) 0 e
  have hf0 : RF.ordAt (0 : 𝕜) (lauF F m : RatFunc 𝕜) = -(m : ℤ) := by
    have h : RF.ordAt (0 : 𝕜) (RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) : RatFunc 𝕜)
        = (F.rootMultiplicity 0 : ℤ) - (((X : 𝕜[X]) ^ m).rootMultiplicity 0 : ℤ) :=
      RF.ordAt_div_poly 0 hFne hXm
    rw [Polynomial.rootMultiplicity_eq_zero hF0, hrmX m] at h
    rw [show (lauF F m : RatFunc 𝕜) = RF.ofPoly F / RF.ofPoly ((X : 𝕜[X]) ^ m) from rfl, h]
    simp
  have hg0 : RF.ordAt (0 : 𝕜) (lauF G n : RatFunc 𝕜) = -(n : ℤ) := by
    have h : RF.ordAt (0 : 𝕜) (RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) : RatFunc 𝕜)
        = (G.rootMultiplicity 0 : ℤ) - (((X : 𝕜[X]) ^ n).rootMultiplicity 0 : ℤ) :=
      RF.ordAt_div_poly 0 hGne hXn
    rw [Polynomial.rootMultiplicity_eq_zero hG0, hrmX n] at h
    rw [show (lauF G n : RatFunc 𝕜) = RF.ofPoly G / RF.ofPoly ((X : 𝕜[X]) ^ n) from rfl, h]
    simp
  -- regularity away from `0`
  have hreg : ∀ (H : 𝕜[X]), H ≠ 0 → ∀ (e : ℕ), ∀ τ : 𝕜, τ ≠ 0 →
      RF.OrdGE τ 0 (lauF H e : RatFunc 𝕜) := by
    intro H hH e τ hτ
    refine Or.inr ?_
    have h : RF.ordAt τ (RF.ofPoly H / RF.ofPoly ((X : 𝕜[X]) ^ e) : RatFunc 𝕜)
        = (H.rootMultiplicity τ : ℤ) - (((X : 𝕜[X]) ^ e).rootMultiplicity τ : ℤ) :=
      RF.ordAt_div_poly τ hH (pow_ne_zero _ Polynomial.X_ne_zero)
    have h2 : ((X : 𝕜[X]) ^ e).rootMultiplicity τ = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero ?_
      simpa using pow_ne_zero e hτ
    rw [h2] at h
    rw [show (lauF H e : RatFunc 𝕜) = RF.ofPoly H / RF.ofPoly ((X : 𝕜[X]) ^ e) from rfl, h]
    simp
  have hfne := sub_C_ne_zero_of_ordInf (k := k) hm hfinf
  have hgne := sub_C_ne_zero_of_ordInf (k := k) hn hginf
  obtain ⟨hinf, hJne⟩ :=
    Jv_inf (k := k) (s := s) (tm := tm) (Cc := Cc) hk2 hm hn hmn hfinf hginf hwt hpos hx₀ hc₀ huniq
  refine hJne (RF.eq_zero_of_orders_two _ ((w : ℤ) - 1) ?_ ?_ ?_)
  · intro τ hτ
    exact ordGE_Jv_matched hk2 (hreg F hFne m τ hτ) (hreg G hGne n τ hτ) hfne hgne hwt hcert
      (hmatch τ hτ)
  · exact (ordGE_Jv_pole hk2 hm hn hmn hf0 hg0 hwt hpos).mono (by omega)
  · exact hinf.mono (by omega)

end JSP773.EqB
