import JSP773.TriD1
import JSP773.TriC2Val

/-!
# The order calculus of the general-format differential `ellG` (the order/exclusion half, step 1)

`JSP773/TriC2Jet.lean` proves the order bookkeeping of the two-level logarithmic differential
`JSP773.TriC2.ell f = 2f'/(f(f²−1))`: its residue at a finite point, its regularity off the marked
points, the simple pole it has everywhere else, and the exact decay `2m ± 1` at a pole of order `m`.
Those four facts are what `JSP773.TriC2.ordGE_Jval_regular`, `ordGE_Jval_lone`, `ordGE_Jval_pole`
and `infGE_Jval` rest on, and they are stated for the three-point grid `{1, 0, −1}` only.

This file is the same layer for the general `k`-point grid of `JSP773.TriD.ellG`, i.e. for
`ℓ_f = Σ_i R_i f'/(f − v_i)` read off a `JSP773.TriD.SideG`:

* `resG`, `ResG`, `resG_of` — **the residue at a finite point**: it is `Σ_i R_i ord_τ(f − v_i)`,
  which is `0` away from the grid and `R_i·p` at a marked point of level `i`.  For the Appendix C
  grid (`levs = [(1, 1, A), (0, −2, s), (−1, 1, A)]`) this is `JSP773.TriC2.res_of` verbatim.
* `ResG.ordGE_neg_one`, `ordGE_ellG_neg_one` — **the lone (unmatched) point**: `ℓ_f` has at worst a
  simple pole at every finite point.
* `ordGE_ellG_of_not_mark` — **regularity at an ordinary point**: off the grid the residue vanishes
  and `ℓ_f` is regular.  "Marked" is `IsMarkS S f τ`, i.e. `0 < ord_τ ∏_i (f − v_i)`; the bridge to
  `JSP773.TriC9.IsMarkG k 2 (k+1)`, which is what the five length pairs feed in, is
  `JSP773.TriE.isMarkS_gridSideOf` in `JSP773/TriE2.lean`.
* `ellG_ordGE_pole`, `ellG_infGE` — **the finite pole and infinity**: at a pole of order `m`,
  `ord_τ ℓ_f = A·m − 1` and `ord_∞ ℓ_f = A·m + 1`, `A = S.dA` being the vanishing order of the
  grid's moments.  The Appendix C case is `A = 2`, i.e. `2m ∓ 1`.

The only property of the grid used is the one `JSP773.TriD.sideOK` checks: the partial-fraction
collapse `ℓ_f = C·f'/∏_i(f − v_i)` of `JSP773.TriD.ellG_eq`, with `C = S.cLead ≠ 0` and exactly
`A + 1` levels.  Nothing in Appendix C's chain is edited, and `1 ≤ c.s` — which the general data
violates, `c.s` being `0` for even `k` — is never used: the positivity that replaces it is the
positivity of every *level* exponent, also from `sideOK`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriE

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriD

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## Private additions to the `RF` calculus -/

private lemma xs_ne_zero (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc 𝕜) = RatFunc.C τ := by linear_combination h
  have h2 := congrArg RF.ordInf h1
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    show (RatFunc.C τ : RatFunc 𝕜) = RF.ofPoly (Polynomial.C τ) from (RatFunc.algebraMap_C τ).symm,
    RF.ordInf_ofPoly, RF.ordInf_ofPoly, Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
  simp at h2

/-- An integer constant, as a constant rational function. -/
lemma intCast_C (z : ℤ) : ((z : ℤ) : RatFunc 𝕜) = RatFunc.C ((z : ℤ) : 𝕜) :=
  (map_intCast (RatFunc.C (K := 𝕜)) z).symm

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

private lemma ordAt_one' (τ : 𝕜) : RF.ordAt τ (1 : RatFunc 𝕜) = 0 := by
  rw [show (1 : RatFunc 𝕜) = RatFunc.C 1 from (map_one _).symm, RF.ordAt_C τ one_ne_zero]

private lemma ordAt_zero' (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  unfold RF.ordAt
  simp [RatFunc.num_zero, RatFunc.denom_zero]

private lemma ordInf_zero' : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
  unfold RF.ordInf RatFunc.intDegree
  simp [RatFunc.num_zero, RatFunc.denom_zero]

private lemma ordInf_intCast' (z : ℤ) : RF.ordInf ((z : ℤ) : RatFunc 𝕜) = 0 := by
  rw [show ((z : ℤ) : RatFunc 𝕜) = RF.ofPoly ((z : ℤ) : 𝕜[X]) from
      (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) z).symm, RF.ordInf_ofPoly,
    show ((z : ℤ) : 𝕜[X]) = Polynomial.C ((z : ℤ) : 𝕜) from (map_intCast _ z).symm,
    Polynomial.natDegree_C]
  simp

/-- Multiplying by a constant does not lower an order bound at a finite point. -/
lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

/-- Multiplying by a constant does not lower an order bound at infinity. -/
lemma infGE_C_mul {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.InfGE a x) :
    RF.InfGE a (RatFunc.C c * x) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
        (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
      simp
  simpa using h0.mul hx

/-- Iterating `∂` on a regular function keeps it regular. -/
lemma ordGE_iterDeriv {τ : 𝕜} {e : RatFunc 𝕜} (he : RF.OrdGE τ 0 e) (j : ℕ) :
    RF.OrdGE τ 0 (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv_regular

/-- Iterating `∂` lowers an order bound by at most one each time. -/
lemma ordGE_iterDeriv_drop {τ : 𝕜} {a : ℤ} {e : RatFunc 𝕜} (he : RF.OrdGE τ a e) (j : ℕ) :
    RF.OrdGE τ (a - j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.of_deriv.mono ?_
    push_cast
    ring_nf
    omega

/-- Iterating `∂` raises an order bound at infinity by at least one each time. -/
lemma infGE_iterDeriv {a : ℤ} {e : RatFunc 𝕜} (he : RF.InfGE a e) (j : ℕ) :
    RF.InfGE (a + j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.of_deriv.mono ?_
    push_cast
    ring_nf
    omega

/-! ## Small list facts -/

private lemma sum_map_const {α : Type*} (c : ℤ) : ∀ L : List α,
    (L.map (fun _ => c)).sum = (L.length : ℤ) * c
  | [] => by simp
  | _ :: L => by
    have ih := sum_map_const c L
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

private lemma sum_map_eq_zero {α : Type*} (f : α → ℤ) : ∀ (L : List α),
    (∀ x ∈ L, f x = 0) → (L.map f).sum = 0
  | [], _ => by simp
  | x :: L, h => by
    rw [List.map_cons, List.sum_cons, h x (by simp),
      sum_map_eq_zero f L (fun y hy => h y (by simp [hy])), add_zero]

private lemma sum_nonneg' : ∀ (L : List ℤ), (∀ x ∈ L, 0 ≤ x) → 0 ≤ L.sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons y L ih =>
    intro hnn
    rw [List.sum_cons]
    have hy : 0 ≤ y := hnn y (by simp)
    have := ih fun z hz => hnn z (by simp [hz])
    omega

private lemma mem_eq_zero_of_sum_le :
    ∀ (L : List ℤ), (∀ x ∈ L, 0 ≤ x) → L.sum ≤ 0 → ∀ x ∈ L, x = 0 := by
  intro L
  induction L with
  | nil => intro _ _ x hx; simp at hx
  | cons y L ih =>
    intro hnn hs x hx
    rw [List.sum_cons] at hs
    have hy : 0 ≤ y := hnn y (by simp)
    have hL : 0 ≤ L.sum := sum_nonneg' L fun z hz => hnn z (by simp [hz])
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · exact ih (fun z hz => hnn z (by simp [hz])) (by omega) x hx'

/-! ## The order of a coordinate shifted by a grid value -/

/-- A coordinate with a pole at infinity differs from every integer constant. -/
lemma sub_intCast_ne_zero_of_ordInf {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hf : RF.ordInf f = -(m : ℤ)) (v : ℤ) : f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 := by
  intro h
  have hfv : f = ((v : ℤ) : RatFunc 𝕜) := by linear_combination h
  rw [hfv, ordInf_intCast'] at hf
  have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  omega

/-- At a pole of order `m`, every shift `f − v` by an integer constant has the same order. -/
lemma ordAt_sub_intCast_pole {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ} (hm : 1 ≤ m) (hfne : f ≠ 0)
    (hf : RF.ordAt τ f = -(m : ℤ)) (v : ℤ) :
    f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 ∧ RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) = -(m : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rcases eq_or_ne ((v : ℤ) : RatFunc 𝕜) 0 with h0 | h0
  · rw [h0, sub_zero]
    exact ⟨hfne, hf⟩
  · have hc : ((v : ℤ) : 𝕜) ≠ 0 := by
      intro hc
      exact h0 (by rw [intCast_C, hc, map_zero])
    have hneg : (-((v : ℤ) : RatFunc 𝕜)) ≠ 0 := neg_ne_zero.2 h0
    have hord : RF.ordAt τ (-((v : ℤ) : RatFunc 𝕜)) = 0 := by
      rw [RF.ordAt_neg, intCast_C, RF.ordAt_C τ hc]
    have hkey := RF.ordAt_add_eq_of_lt τ hfne hneg (by rw [hf, hord]; omega)
    rw [show f + -((v : ℤ) : RatFunc 𝕜) = f - ((v : ℤ) : RatFunc 𝕜) from by ring] at hkey
    exact ⟨hkey.1, by rw [hkey.2, hf]⟩

/-- At a pole of order `m` at infinity, every shift `f − v` has the same order at infinity. -/
lemma ordInf_sub_intCast_pole {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hfne : f ≠ 0)
    (hf : RF.ordInf f = -(m : ℤ)) (v : ℤ) :
    f - ((v : ℤ) : RatFunc 𝕜) ≠ 0 ∧ RF.ordInf (f - ((v : ℤ) : RatFunc 𝕜)) = -(m : ℤ) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  rcases eq_or_ne ((v : ℤ) : RatFunc 𝕜) 0 with h0 | h0
  · rw [h0, sub_zero]
    exact ⟨hfne, hf⟩
  · have hneg : (-((v : ℤ) : RatFunc 𝕜)) ≠ 0 := neg_ne_zero.2 h0
    have hord : RF.ordInf (-((v : ℤ) : RatFunc 𝕜)) = 0 := by
      rw [RF.ordInf_neg, ordInf_intCast']
    have hkey := RF.ordInf_add_eq_of_lt hfne hneg (by rw [hf, hord]; omega)
    rw [show f + -((v : ℤ) : RatFunc 𝕜) = f - ((v : ℤ) : RatFunc 𝕜) from by ring] at hkey
    exact ⟨hkey.1, by rw [hkey.2, hf]⟩

/-! ## The order of the common denominator `∏_i (f − v_i)` -/

private lemma ordAt_prod_sub (f : RatFunc 𝕜) (τ : 𝕜) : ∀ (L : List (Int × Int)),
    (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod ≠ 0 ∧
        RF.ordAt τ ((L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod)
          = (L.map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact ⟨one_ne_zero, ordAt_one' τ⟩
  | l :: L, h => by
    obtain ⟨hp, hord⟩ := ordAt_prod_sub f τ L fun y hy => h y (by simp [hy])
    have hl := h l (by simp)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hl hp, by rw [RF.ordAt_mul τ hl hp, hord]⟩

/-- **The order of the common denominator** `∏_i (f − v_i)` is the sum of the orders. -/
lemma ordAt_denG {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    RF.ordAt τ (denG S f)
      = ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
  rw [denG]
  exact (ordAt_prod_sub f τ (levVR S) hne).2

lemma denG_ne_zero {S : SideG} {f : RatFunc 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) : denG S f ≠ 0 := by
  rw [denG]
  exact (ordAt_prod_sub f (0 : 𝕜) (levVR S) hne).1

/-! ## Marked points of a general side -/

/-- `τ` is a **marked point of the side `S`**: the common denominator `∏_i (f − v_i)` vanishes
there.  `JSP773.TriC2.IsMarkC` is `triSide` and `JSP773.TriC9.IsMarkG k 2 (k+1)` is `gridSideOf`
(`JSP773.TriE.isMarkS_triSide`, `isMarkS_gridSideOf`). -/
def IsMarkS (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) : Prop := 0 < RF.ordAt τ (denG S f)

/-! ## The residue of `ellG` at a finite point -/

/-- **The residue of the general `ℓ_f` at `τ`**: `Σ_i R_i · ord_τ(f − v_i)`.  Away from the grid
every summand vanishes; at a marked point of level `i` it is `R_i · ord_τ(f − v_i)`. -/
def resG (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) : ℤ :=
  ((levVR S).map (fun l => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum

/-- `ℓ_f` has residue `N` at `τ`: the principal part is `N/(t − τ)`. -/
def ResG (S : SideG) (f : RatFunc 𝕜) (τ : 𝕜) (N : ℤ) : Prop :=
  RF.OrdGE τ 0 (ellG S f - RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)

private lemma ordGE_ellTerm (τ : 𝕜) {f : RatFunc 𝕜} (R v : ℤ)
    (hne : f - ((v : ℤ) : RatFunc 𝕜) ≠ 0) :
    RF.OrdGE τ 0 (((R : ℤ) : RatFunc 𝕜) * RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C (((R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ)) : 𝕜)
        * (RatFunc.X - RatFunc.C τ)⁻¹) := by
  have hd : RF.deriv (f - ((v : ℤ) : RatFunc 𝕜)) = RF.deriv f := by
    rw [RF.deriv_sub, intCast_C, RF.deriv_C, sub_zero]
  have hlog : RF.OrdGE τ 0 (RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C ((RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ) : 𝕜)
        / (RatFunc.X - RatFunc.C τ)) := by
    have h := RF.OrdGE.logDeriv τ hne
    rwa [hd] at h
  have key : ((R : ℤ) : RatFunc 𝕜) * RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
      - RatFunc.C (((R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ)) : 𝕜)
        * (RatFunc.X - RatFunc.C τ)⁻¹
      = RatFunc.C (((R : ℤ) : 𝕜)) * (RF.deriv f / (f - ((v : ℤ) : RatFunc 𝕜))
          - RatFunc.C ((RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)) : ℤ) : 𝕜)
            / (RatFunc.X - RatFunc.C τ)) := by
    rw [← intCast_C R, ← intCast_C (R * RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜))),
      ← intCast_C (RF.ordAt τ (f - ((v : ℤ) : RatFunc 𝕜)))]
    push_cast
    ring
  rw [key]
  exact ordGE_C_mul _ hlog

/-- Splitting the principal part off a sum. -/
private lemma ordGE_sub_C_add {τ : 𝕜} {A B : RatFunc 𝕜} {a b : ℤ}
    (hA : RF.OrdGE τ 0 (A - RatFunc.C ((a : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹))
    (hB : RF.OrdGE τ 0 (B - RatFunc.C ((b : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)) :
    RF.OrdGE τ 0 (A + B - RatFunc.C (((a + b : ℤ)) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹) := by
  have key : A + B - RatFunc.C (((a + b : ℤ)) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹
      = (A - RatFunc.C ((a : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)
        + (B - RatFunc.C ((b : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹) := by
    rw [← intCast_C (a + b), ← intCast_C a, ← intCast_C b]
    push_cast
    ring
  rw [key]
  exact hA.add hB

private lemma resG_aux (τ : 𝕜) (f : RatFunc 𝕜) : ∀ (L : List (Int × Int)),
    (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      RF.OrdGE τ 0 ((L.map (fun l => ((l.2 : Int) : RatFunc 𝕜) * RF.deriv f
            / (f - ((l.1 : Int) : RatFunc 𝕜)))).sum
        - RatFunc.C ((((L.map
              (fun l => l.2 * RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum : ℤ)) : 𝕜)
          * (RatFunc.X - RatFunc.C τ)⁻¹)
  | [], _ => Or.inl (by simp)
  | l :: L, h => by
    have hIH := resG_aux τ f L fun y hy => h y (by simp [hy])
    have hhd := ordGE_ellTerm τ l.2 l.1 (h l (by simp))
    simp only [List.map_cons, List.sum_cons]
    exact ordGE_sub_C_add hhd hIH

/-- **The residue of `ellG` at any finite point**: the general-format `JSP773.TriC2.res_of`. -/
theorem resG_of (S : SideG) {f : RatFunc 𝕜} (τ : 𝕜)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) : ResG S f τ (resG S f τ) := by
  rw [ResG, ellG, resG]
  exact resG_aux τ f (levVR S) hne

/-- **The lone point**: wherever `ℓ_f` has a residue it has at worst a simple pole. -/
theorem ResG.ordGE_neg_one {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : ResG S f τ N) :
    RF.OrdGE τ (-1) (ellG S f) := by
  have hinv : RF.OrdGE τ (-1) ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹) :=
    Or.inr (by rw [RF.ordAt_inv, RF.ordAt_X_sub_C])
  have hstep := (h.mono (show (-1 : ℤ) ≤ 0 by norm_num)).add
    (ordGE_C_mul (((N : ℤ) : 𝕜)) hinv)
  simpa using hstep

/-- A point of residue `0` is a point where `ℓ_f` is regular. -/
theorem ResG.ordGE_zero {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (h : ResG S f τ 0) :
    RF.OrdGE τ 0 (ellG S f) := by
  rw [ResG] at h
  simpa using h

/-- **The lone (unmatched) point**, unconditionally in the marked-point structure: at every finite
point at which the coordinate differs from each grid value, `ℓ_f` has at worst a simple pole. -/
theorem ordGE_ellG_neg_one {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    RF.OrdGE τ (-1) (ellG S f) := (resG_of S τ hne).ordGE_neg_one

/-- **Regularity at an ordinary point**: where the coordinate is regular and `τ` is not a marked
point of the side, `ℓ_f` is regular.  The general-format `JSP773.TriC2.ordGE_ell_of_not_mark`. -/
theorem ordGE_ellG_of_not_mark {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (hf : RF.OrdGE τ 0 f)
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) (hnm : ¬ IsMarkS S f τ) :
    RF.OrdGE τ 0 (ellG S f) := by
  have hnn : ∀ x ∈ (levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))),
      0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact (hf.sub (ordGE_intCast τ l.1)).resolve_left (hne l hl)
  have hsum : ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)))).sum ≤ 0 := by
    rw [← ordAt_denG hne]
    rw [IsMarkS] at hnm
    omega
  have hz : ∀ l ∈ levVR S, RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = 0 := by
    intro l hl
    exact mem_eq_zero_of_sum_le _ hnn hsum _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hres : resG S f τ = 0 := by
    rw [resG]
    refine sum_map_eq_zero _ _ fun l hl => ?_
    rw [hz l hl, mul_zero]
  have := resG_of S τ hne
  rw [hres] at this
  exact this.ordGE_zero

/-! ## The finite pole and infinity -/

/-- **The finite pole**: at a pole of order `m` the general `ℓ_f` vanishes to order `A·m − 1`,
`A = S.dA`.  `JSP773.TriC2.ell_ordGE_pole` is `A = 2`. -/
theorem ellG_ordGE_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hf : RF.ordAt τ f = -(m : ℤ)) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) - 1) (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, hcL⟩ := sideOK_spec hS
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfne : f ≠ 0 := by
    intro h
    rw [h, ordAt_zero'] at hf
    omega
  have hlev : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0
      ∧ RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜)) = -(m : ℤ) :=
    fun l _ => ordAt_sub_intCast_pole hm hfne hf l.1
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl => (hlev l hl).1
  have hlen' : ((levVR S).length : ℤ) = (S.dA : ℤ) + 1 := by
    rw [levVR, List.length_map, hlen]
    push_cast
    ring
  have hden : RF.ordAt τ (denG S f) = -(((S.dA : ℤ) + 1) * (m : ℤ)) := by
    rw [ordAt_denG hne,
      show ((levVR S).map (fun l => RF.ordAt τ (f - ((l.1 : Int) : RatFunc 𝕜))))
          = ((levVR S).map (fun _ => -(m : ℤ))) from
        List.map_congr_left fun l hl => (hlev l hl).2,
      sum_map_const, hlen']
    ring
  have hdenne : denG S f ≠ 0 := denG_ne_zero hne
  have hcLk : ((S.cLead : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hcL
  have hcLr : ((S.cLead : ℤ) : RatFunc 𝕜) ≠ 0 := by
    rw [intCast_C]
    exact C_ne_zero' hcLk
  obtain ⟨hdfne, hdford⟩ := RF.ordAt_deriv τ hfne (by rw [hf]; omega)
  have hnumne : ((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f ≠ 0 := mul_ne_zero hcLr hdfne
  have hnumord : RF.ordAt τ (((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f) = -(m : ℤ) - 1 := by
    rw [RF.ordAt_mul τ hcLr hdfne, hdford, hf, intCast_C, RF.ordAt_C τ hcLk, zero_add]
  refine Or.inr ?_
  rw [ellG_eq hS hne, RF.ordAt_div τ hnumne hdenne, hnumord, hden]
  exact le_of_eq (by ring)

/-- **Infinity**: at a pole of order `m` at infinity the general `ℓ_f` vanishes to order `A·m + 1`.
`JSP773.TriC2.ell_infGE` is `A = 2`. -/
theorem ellG_infGE {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) + 1) (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, hcL⟩ := sideOK_spec hS
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hfne : f ≠ 0 := by
    intro h
    rw [h, ordInf_zero'] at hf
    omega
  have hlev : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0
      ∧ RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜)) = -(m : ℤ) :=
    fun l _ => ordInf_sub_intCast_pole hm hfne hf l.1
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l hl => (hlev l hl).1
  have hlen' : ((levVR S).length : ℤ) = (S.dA : ℤ) + 1 := by
    rw [levVR, List.length_map, hlen]
    push_cast
    ring
  have hprod : ∀ (L : List (Int × Int)), (∀ l ∈ L, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) →
      (L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod ≠ 0 ∧
        RF.ordInf ((L.map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod)
          = (L.map (fun l => RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜)))).sum := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      refine ⟨one_ne_zero, ?_⟩
      rw [show (1 : RatFunc 𝕜) = RF.ofPoly 1 from (map_one _).symm, RF.ordInf_ofPoly]
      simp
    | cons l L ih =>
      intro h
      obtain ⟨hp, hord⟩ := ih fun y hy => h y (by simp [hy])
      have hl := h l (by simp)
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact ⟨mul_ne_zero hl hp, by rw [RF.ordInf_mul hl hp, hord]⟩
  have hden : RF.ordInf (denG S f) = -(((S.dA : ℤ) + 1) * (m : ℤ)) := by
    rw [denG, (hprod (levVR S) hne).2,
      show ((levVR S).map (fun l => RF.ordInf (f - ((l.1 : Int) : RatFunc 𝕜))))
          = ((levVR S).map (fun _ => -(m : ℤ))) from
        List.map_congr_left fun l hl => (hlev l hl).2,
      sum_map_const, hlen']
    ring
  have hdenne : denG S f ≠ 0 := denG_ne_zero hne
  have hcLk : ((S.cLead : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 hcL
  have hcLr : ((S.cLead : ℤ) : RatFunc 𝕜) ≠ 0 := by
    rw [intCast_C]
    exact C_ne_zero' hcLk
  obtain ⟨hdfne, hdford⟩ := RF.ordInf_deriv hfne (by rw [hf]; omega)
  have hnumne : ((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f ≠ 0 := mul_ne_zero hcLr hdfne
  have hnumord : RF.ordInf (((S.cLead : ℤ) : RatFunc 𝕜) * RF.deriv f) = -(m : ℤ) + 1 := by
    rw [RF.ordInf_mul hcLr hdfne, hdford, hf, ordInf_intCast', zero_add]
  refine Or.inr ?_
  rw [ellG_eq hS hne, RF.ordInf_div hnumne hdenne, hnumord, hden]
  exact le_of_eq (by ring)

/-! ## The jets of the general differential -/

/-- Off the marked points the general jets are regular. -/
theorem jetG_regular {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} (h : RF.OrdGE τ 0 (ellG S f)) (i : ℕ) :
    RF.OrdGE τ 0 (jetG S f i) := by
  rw [jetG, mul_comm]
  exact ordGE_C_mul _ (ordGE_iterDeriv h (i - 1))

/-- At a lone unmatched point the general jet `F_i` has a pole of order at most `i`. -/
theorem jetG_ordGE {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {a : ℤ} (h : RF.OrdGE τ a (ellG S f))
    (i : ℕ) : RF.OrdGE τ (a - (i - 1 : ℕ)) (jetG S f i) := by
  rw [jetG, mul_comm]
  exact ordGE_C_mul _ (ordGE_iterDeriv_drop h (i - 1))

/-- At a finite pole of order `m` the general jet `F_i` vanishes to order `A·m − i`. -/
theorem jetG_ordGE_pole {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {τ : 𝕜} {m i : ℕ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hf : RF.ordAt τ f = -(m : ℤ)) :
    RF.OrdGE τ ((S.dA : ℤ) * (m : ℤ) - (i : ℤ)) (jetG S f i) := by
  refine (jetG_ordGE (ellG_ordGE_pole hS hm hf) i).mono ?_
  have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

/-- At a pole of order `m` at infinity the general jet `F_i` vanishes to order `A·m + i`. -/
theorem jetG_infGE {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m i : ℕ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE ((S.dA : ℤ) * (m : ℤ) + (i : ℤ)) (jetG S f i) := by
  have h := infGE_C_mul ((((i - 1).factorial : ℕ) : 𝕜))⁻¹
    (infGE_iterDeriv (ellG_infGE hS hm hf) (i - 1))
  rw [jetG, mul_comm (RF.deriv^[i - 1] (ellG S f))]
  refine h.mono ?_
  have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

#print axioms resG_of
#print axioms ordGE_ellG_neg_one
#print axioms ordGE_ellG_of_not_mark
#print axioms ellG_ordGE_pole
#print axioms ellG_infGE
#print axioms jetG_ordGE_pole
#print axioms jetG_infGE

end JSP773.TriE

end
