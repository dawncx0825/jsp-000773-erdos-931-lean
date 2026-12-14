import JSP773.TriD0
import JSP773.TriC9Ends

/-!
# The general-format differential `JvalG` and its leading coefficient at infinity

This is the soundness half of `JSP773/TriD0.lean`: the invariant logarithmic differential of a
general `k`-point grid, its jets, the differential `J` itself, and the leading coefficients at
infinity, all in the manuscript's §5 normalisation.

* `ellG S f = Σ_i R_i f'/(f − v_i)` — the general invariant logarithmic differential, built from the
  level list of a `JSP773.TriD.SideG`.  `ellG_eq` collapses it to `C·f'/∏_i(f − v_i)` using the
  single arithmetic fact `sideOK` checks about the grid, namely `Σ_i R_i ∏_{j≠i}(y − v_j) = C`.
* `ellG_leadInf`, `jetG_leadInf` — `ℓ = C·m·λ^{−A}·t^{−Am−1} + …` and
  `F_ν = jetCoG·λ^{−A}·t^{−Am−ν} + …`.  For the Appendix C grid `{1, 0, −1}` (`A = 2`, `C = 2`)
  these are `JSP773.TriC6.ell_leadInf` and `jet_leadInf` verbatim.
* `JvalG S T c f g` — the general differential: prefactor `∏_i (f − v_i)^{e_i}`, rows carrying
  `f^{str·a}`, jets `jetG`.

## The degeneration test (item 4 of the owed list)

`triSide s A = ⟨[(1, 1, A), (0, −2, s), (−1, 1, A)], 2, 2, s + 2A, 2⟩` is Appendix C's own side:

* `ellG_triSide` : `ellG (triSide s A) f = JSP773.TriC2.ell f`;
* `preG_triSide` : `preG (triSide s A) f = f^s (f²−1)^A`;
* `JvalG_triSide` : `JvalG (triSide c.s c.A) (triSide c.t0 c.B) c f g = JSP773.TriC2.Jval c f g`;
* `sideI_triSide` : `sideI (triSide c.s c.A) u a = JSP773.TriC3.rowI c u a`.

**The test passes with no rescaling of `f`.**  The grid values enter only as *data* (the `levs`
field), so Appendix C's coordinate `f = F + 2` (grid `{1, 0, −1}`, `C = 2`) and the manuscript's
`f = 2F + k + 1` (grid `JSP773.TriC9.gridV`, `C = (−2)^A A!`) are two instances of one layer; no
`f ↦ 2f` bridge is needed and none is used.  The substitution `a ↦ 2a` that `rowIG_three`
hints at **is** real, and it is carried explicitly and only by the declared field `SideG.str`
(`2` for `triSide`, `1` for `gridSide`), never silently: `sideI_triSide` and `sideI_gridSideF`
below are the two bridges, and they are different instances, not an instance relation.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriD

open Polynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriC6 JSP773.TriC9

/-! ## The side specification, unpacked -/

/-- What `sideOK` delivers. -/
theorem sideOK_spec {S : SideG} (h : sideOK S = true) :
    1 ≤ S.dA ∧ S.levs.length = S.dA + 1 ∧ 1 ≤ S.str ∧ (natSum (levExp S) : Int) = S.pre ∧
      (∀ e ∈ levExp S, 1 ≤ e) ∧ isConstU (pfNum S) S.cLead = true ∧ S.cLead ≠ 0 := by
  rw [sideOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, fun e he => by simpa using h5 e he, h6, h7⟩

/-! ## The partial fraction `Σ_i R_i/(y − v_i)` -/

section PF

variable {F : Type*} [Field F]

private lemma eval1_lin (v : Int) (y : F) : eval1 [-v, 1] y = y - ((v : Int) : F) := by
  simp only [eval1, Int.cast_neg, Int.cast_one]
  ring

/-- The denominator of `pfPair` is `∏_j (y − v_j)`. -/
theorem pfPair_den : ∀ (L : List (Int × Int)) (y : F),
    eval1 (pfPair L).2 y = (L.map (fun l => y - ((l.1 : Int) : F))).prod
  | [], y => by simp [pfPair, eval1]
  | (v, r) :: L, y => by
    simp only [pfPair, List.map_cons, List.prod_cons]
    rw [eval1_mulU, eval1_lin, pfPair_den L y]

/-- **The partial-fraction identity**, in the division-free form: the sum
`Σ_i R_i·d/(y − v_i)` times `∏_j (y − v_j)` is `(Σ_i R_i ∏_{j≠i}(y − v_j))·d`. -/
theorem pfPair_num : ∀ (L : List (Int × Int)) (y d : F),
    (∀ l ∈ L, y - ((l.1 : Int) : F) ≠ 0) →
      (L.map (fun l => ((l.2 : Int) : F) * d / (y - ((l.1 : Int) : F)))).sum
        * eval1 (pfPair L).2 y = eval1 (pfPair L).1 y * d
  | [], y, d, _ => by simp [pfPair, eval1]
  | (v, r) :: L, y, d, hne => by
    have hv : y - ((v : Int) : F) ≠ 0 := hne (v, r) (by simp)
    have hIH := pfPair_num L y d fun l hl => hne l (by simp [hl])
    have hcancel : ((r : Int) : F) * d / (y - ((v : Int) : F)) * (y - ((v : Int) : F))
        = ((r : Int) : F) * d := div_mul_cancel₀ _ hv
    simp only [pfPair, List.map_cons, List.sum_cons]
    rw [eval1_addU, eval1_scaleU, eval1_mulU, eval1_mulU, eval1_lin]
    linear_combination eval1 (pfPair L).2 y * hcancel + (y - ((v : Int) : F)) * hIH

end PF

/-! ## The general logarithmic differential -/

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- `∏_j (f − v_j)`, the common denominator of the general invariant differential. -/
def denG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((levVR S).map (fun l => f - ((l.1 : Int) : RatFunc 𝕜))).prod

/-- **The prefactor of the general differential**, `∏_i (f − v_i)^{e_i}`, of degree `S.pre`
(`verify_small.py`'s `xf`).  For `triSide` it is `f^s (f² − 1)^A`. -/
def preG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  (S.levs.map (fun l => (f - ((l.1 : Int) : RatFunc 𝕜)) ^ l.2.2)).prod

/-- **The general invariant logarithmic differential** `ℓ_f = Σ_i R_i f'/(f − v_i)`, the residue
list being the `levs` of the side.  `JSP773.TriC2.ell` is `triSide` (`ellG_triSide`). -/
def ellG (S : SideG) (f : RatFunc 𝕜) : RatFunc 𝕜 :=
  ((levVR S).map
    (fun l => ((l.2 : Int) : RatFunc 𝕜) * RF.deriv f / (f - ((l.1 : Int) : RatFunc 𝕜)))).sum

/-- The jet `F_ν = ∂^{ν−1}(ℓ_f)/(ν−1)!` of the general differential. -/
def jetG (S : SideG) (f : RatFunc 𝕜) (i : ℕ) : RatFunc 𝕜 :=
  RF.deriv^[i - 1] (ellG S f) * RatFunc.C ((((i - 1).factorial : ℕ) : 𝕜))⁻¹

/-- **`ellG` collapses to a single fraction**: `ℓ_f = C·f'/∏_j(f − v_j)`.  This is the only
property of the grid the analytic layer uses, and `sideOK` checks it by `decide`. -/
theorem ellG_eq {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜}
    (hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0) :
    ellG S f = ((S.cLead : Int) : RatFunc 𝕜) * RF.deriv f / denG S f := by
  obtain ⟨-, -, -, -, -, hconst, -⟩ := sideOK_spec hS
  have hden : denG S f ≠ 0 := by
    rw [denG]
    intro hc
    obtain ⟨l, hl, hl0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hc)
    exact hne l hl hl0
  have hnum : eval1 (pfPair (levVR S)).1 f = ((S.cLead : Int) : RatFunc 𝕜) := by
    rw [pfNum] at hconst
    cases hp : (pfPair (levVR S)).1 with
    | nil =>
      rw [hp] at hconst
      have h0 : S.cLead = 0 := by simpa [isConstU] using hconst
      rw [h0]
      simp [eval1]
    | cons x q =>
      rw [hp] at hconst
      simp only [isConstU, Bool.and_eq_true, beq_iff_eq] at hconst
      obtain ⟨hx, hq⟩ := hconst
      have hz : eval1 (R := RatFunc 𝕜) q f = 0 :=
        eval1_of_isZeroU (R := RatFunc 𝕜) (p := q) hq f
      rw [eval1, hx, hz]
      ring
  have hkey := pfPair_num (F := RatFunc 𝕜) (levVR S) f (RF.deriv f) hne
  rw [pfPair_den, hnum] at hkey
  rw [ellG, eq_div_iff hden, denG]
  exact hkey

/-! ## The leading coefficient of `ellG` and of its jets at infinity -/

/-- `f − v` has the same leading term at infinity as `f`, for an integer constant `v`. -/
lemma leadInf_sub_intCast {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) (v : Int) :
    LeadInf (m : ℤ) lam (f - ((v : Int) : RatFunc 𝕜)) := by
  have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hc : RF.InfGE (1 - (m : ℤ)) (-((v : Int) : RatFunc 𝕜)) := by
    rcases eq_or_ne ((v : Int) : RatFunc 𝕜) 0 with h0 | h0
    · exact Or.inl (by rw [h0]; ring)
    · refine Or.inr ?_
      rw [RF.ordInf_neg,
        show ((v : Int) : RatFunc 𝕜) = RF.ofPoly ((v : Int) : 𝕜[X]) from
          (map_intCast (algebraMap 𝕜[X] (RatFunc 𝕜)) v).symm,
        RF.ordInf_ofPoly,
        show ((v : Int) : 𝕜[X]) = Polynomial.C ((v : Int) : 𝕜) from (map_intCast _ v).symm,
        Polynomial.natDegree_C]
      simp only [Nat.cast_zero, neg_zero]
      omega
  have := hf.add_lower hc
  rwa [show f + -((v : Int) : RatFunc 𝕜) = f - ((v : Int) : RatFunc 𝕜) from by ring] at this

/-- The common denominator has a pole of order `(A+1)·m` with leading coefficient `λ^{A+1}`. -/
private lemma denG_leadInf {S : SideG} {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜} (hm : 1 ≤ m)
    (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (((levVR S).length : ℤ) * (m : ℤ)) (lam ^ (levVR S).length) (denG S f) := by
  rw [denG]
  induction (levVR S) with
  | nil => simpa using (leadInf_C (𝕜 := 𝕜) 1)
  | cons l L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have := (leadInf_sub_intCast hm hf l.1).mul ih
    rwa [show (m : ℤ) + ((L.length : ℤ) * (m : ℤ)) = (((L.length + 1 : ℕ)) : ℤ) * (m : ℤ) from by
      push_cast; ring,
      show lam * lam ^ L.length = lam ^ (L.length + 1) from by rw [pow_succ]; ring] at this

/-- **The leading coefficient of the general `ℓ_f` at infinity**:
`ℓ_f = C·m·λ^{−A}·t^{−Am−1} + …`.  `JSP773.TriC6.ell_leadInf` is `triSide` (`A = 2`, `C = 2`). -/
theorem ellG_leadInf {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m : ℕ} {lam : 𝕜}
    (hm : 1 ≤ m) (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) - 1) (((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹)
      (ellG S f) := by
  obtain ⟨hA1, hlen, -, -, -, -, -⟩ := sideOK_spec hS
  have hlen' : (levVR S).length = S.dA + 1 := by rw [levVR, List.length_map, hlen]
  have hne : ∀ l ∈ levVR S, f - ((l.1 : Int) : RatFunc 𝕜) ≠ 0 := fun l _ =>
    (leadInf_sub_intCast hm hf l.1).ne_zero hlam
  have hden := denG_leadInf (S := S) hm hf
  rw [hlen'] at hden
  have hdf : LeadInf ((m : ℤ) - 1) ((m : 𝕜) * lam) (RF.deriv f) := by
    have := hf.deriv
    rwa [show (((m : ℕ) : ℤ) : 𝕜) = (m : 𝕜) from by push_cast; ring] at this
  have hnum : LeadInf ((m : ℤ) - 1) (((S.cLead : Int) : 𝕜) * ((m : 𝕜) * lam))
      (((S.cLead : Int) : RatFunc 𝕜) * RF.deriv f) := by
    have := hdf.C_mul (((S.cLead : Int) : 𝕜))
    rwa [show (RatFunc.C (((S.cLead : Int) : 𝕜)) : RatFunc 𝕜) = ((S.cLead : Int) : RatFunc 𝕜) from
      map_intCast (RatFunc.C (K := 𝕜)) S.cLead] at this
  have hdiv := hnum.div hden (pow_ne_zero _ hlam)
  rw [ellG_eq hS hne]
  rwa [show ((m : ℤ) - 1) - (((S.dA + 1 : ℕ)) : ℤ) * (m : ℤ) = -((S.dA : ℤ) * (m : ℤ)) - 1 from by
      push_cast; ring,
    show ((S.cLead : Int) : 𝕜) * ((m : 𝕜) * lam) / lam ^ (S.dA + 1)
      = ((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹ from by
        rw [pow_succ]; field_simp] at hdiv

/-- The leading coefficient of the jet `F_ν` of the general differential, up to `λ^{−A}`:
`−(C/A)·(−A·M)_ν/(ν−1)!`.  `JSP773.TriC6.jetCo` is `A = C = 2`. -/
def jetCoG (cL AA M : 𝕜) (i : ℕ) : 𝕜 :=
  -(cL * AA⁻¹ * ffR (-(AA * M)) i) * (((i - 1).factorial : ℕ) : 𝕜)⁻¹

/-- **The leading coefficient of the general jet `F_ν` at infinity.**  `JSP773.TriC6.jet_leadInf`
is the Appendix C grid. -/
theorem jetG_leadInf {S : SideG} (hS : sideOK S = true) {f : RatFunc 𝕜} {m i : ℕ} {lam : 𝕜}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (hlam : lam ≠ 0) (hf : LeadInf (m : ℤ) lam f) :
    LeadInf (-((S.dA : ℤ) * (m : ℤ)) - (i : ℤ))
      (jetCoG (((S.cLead : Int) : 𝕜)) ((S.dA : 𝕜)) (m : 𝕜) i * (lam ^ S.dA)⁻¹) (jetG S f i) := by
  obtain ⟨hA1, -, -, -, -, -, -⟩ := sideOK_spec hS
  have hA0 : ((S.dA : 𝕜)) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hit := (ellG_leadInf hS hm hlam hf).iter_deriv j
  rw [show (((-((S.dA : ℤ) * (m : ℤ)) - 1 : ℤ)) : 𝕜) = -((S.dA : 𝕜) * (m : 𝕜)) - 1 from by
    push_cast; ring] at hit
  have hco := hit.C_mul (((j.factorial : ℕ) : 𝕜))⁻¹
  have hdeg : -((S.dA : ℤ) * (m : ℤ)) - ((j + 1 : ℕ) : ℤ)
      = (-((S.dA : ℤ) * (m : ℤ)) - 1) - (j : ℕ) := by push_cast; ring
  have hcoe : (((j.factorial : ℕ) : 𝕜))⁻¹
      * (((S.cLead : Int) : 𝕜) * (m : 𝕜) * (lam ^ S.dA)⁻¹
          * ffR (-((S.dA : 𝕜) * (m : 𝕜)) - 1) j)
      = jetCoG (((S.cLead : Int) : 𝕜)) ((S.dA : 𝕜)) (m : 𝕜) (j + 1) * (lam ^ S.dA)⁻¹ := by
    rw [jetCoG, Nat.add_sub_cancel, ffR_succ_left]
    field_simp
  rw [jetG, Nat.add_sub_cancel, mul_comm (RF.deriv^[j] (ellG S f)), hdeg, ← hcoe]
  exact hco

/-! ## The general differential `J` -/

/-- One monomial of a `B_k`, evaluated with the general jets. -/
def jetMonoG (S T : SideG) (f g : RatFunc 𝕜) (m : Mono) : RatFunc 𝕜 :=
  (((m.zp : ℤ) - m.zn : ℤ) : RatFunc 𝕜) * (m.c.map (jetG S f)).prod * (m.d.map (jetG T g)).prod

/-- `B_k(F, G)`, evaluated with the general jets. -/
def jetSumG (S T : SideG) (f g : RatFunc 𝕜) (j : Jet) : RatFunc 𝕜 :=
  (j.ms.map (jetMonoG S T f g)).sum

/-- `Σ_{(a,b) of this k} C_{abk} f^{str_f·a} g^{str_g·b}`. -/
def rowSumG (S T : SideG) (f g : RatFunc 𝕜) (rs : List Row) : RatFunc 𝕜 :=
  (rs.map fun r =>
    (((r.cp : ℤ) - r.cn : ℤ) : RatFunc 𝕜) * f ^ (S.str * r.a) * g ^ (T.str * r.b)).sum

/-- **The general-format differential `J`.**  `JSP773.TriC2.Jval` is the `triSide` instance
(`JvalG_triSide`). -/
def JvalG (S T : SideG) (c : Cert) (f g : RatFunc 𝕜) : RatFunc 𝕜 :=
  preG S f * preG T g *
    ∑ k ∈ Finset.range c.jets.length,
      rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)

/-! ## The two side instances and their bridges -/

/-- **Bridge.**  The general row class is `JSP773.TriC3.rowI` for the triples side. -/
theorem sideI_triSide (c : Cert) (u a : ℕ) : sideI (triSide c.s c.A) u a = rowI c u a := by
  rw [sideI, rowI, triSide]
  push_cast
  ring

/-- **Bridge.**  The general row class is `JSP773.TriC9.rowIG` for the manuscript's `f` side, as
soon as the declared prefactor degree is `preLev` — which is how `gridSideOf` is built. -/
theorem sideI_gridSideF {c : Cert} {k : ℕ} (hk : 1 ≤ k) (u a : ℕ) :
    sideI (gridSideF c k) u a = rowIG c k u a := by
  rw [sideI, rowIG, gridSideF, gridSideOf]
  have h1 : (((k - 1 : ℕ)) : Int) = (k : Int) - 1 := by omega
  simp only [h1]
  ring

/-- **Bridge.**  The general row class is `JSP773.TriC9.rowJG` for the manuscript's `g` side. -/
theorem sideI_gridSideG {c : Cert} {l : ℕ} (hl : 1 ≤ l) (v b : ℕ) :
    sideI (gridSideG c l) v b = rowJG c l v b := by
  rw [sideI, rowJG, gridSideG, gridSideOf]
  have h1 : (((l - 1 : ℕ)) : Int) = (l : Int) - 1 := by omega
  simp only [h1]
  ring

/-- `triSide` passes `sideOK` whenever both exponents are positive. -/
theorem sideOK_triSide {s A : ℕ} (hs : 1 ≤ s) (hA : 1 ≤ A) : sideOK (triSide s A) = true := by
  rw [sideOK, triSide]
  simp only [levExp, pfNum, levVR, pfPair, List.map_cons, List.map_nil]
  norm_num [natSum, addU, scaleU, mulU, isConstU, isZeroU, List.all_eq_true]
  omega

/-! ## The degeneration test (item 4) -/

/-- **Degeneration.**  The general invariant differential of Appendix C's own level list is
`JSP773.TriC2.ell`, with no rescaling of `f`. -/
theorem ellG_triSide (s A : ℕ) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    ellG (triSide s A) f = ell f := by
  rw [ellG, ell_eq_sum h0 h1 h2, triSide]
  simp only [levVR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  rw [show f - (-1 : RatFunc 𝕜) = f + 1 from by ring, show f - (0 : RatFunc 𝕜) = f from by ring]
  ring

/-- **Degeneration.**  The general prefactor of Appendix C's own level list is `f^s (f²−1)^A`. -/
theorem preG_triSide (s A : ℕ) (f : RatFunc 𝕜) :
    preG (triSide s A) f = f ^ s * (f ^ 2 - 1) ^ A := by
  rw [preG, triSide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  rw [show f - (-1 : RatFunc 𝕜) = f + 1 from by ring, show f - (0 : RatFunc 𝕜) = f from by ring,
    show (f ^ 2 - 1 : RatFunc 𝕜) = (f - 1) * (f + 1) from by ring, mul_pow]
  ring

/-- **Degeneration.**  The general jets of Appendix C's own level list are `JSP773.TriC2.jet`. -/
theorem jetG_triSide (s A : ℕ) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0)
    (i : ℕ) : jetG (triSide s A) f i = jet f i := by
  rw [jetG, jet, ellG_triSide s A h0 h1 h2]

/-- **Degeneration, the differential itself.**  `JvalG` at Appendix C's two sides is
`JSP773.TriC2.Jval`, the row stride `2` being carried by `SideG.str`. -/
theorem JvalG_triSide (c : Cert) {f g : RatFunc 𝕜} (hf0 : f ≠ 0) (hf1 : f - 1 ≠ 0)
    (hf2 : f + 1 ≠ 0) (hg0 : g ≠ 0) (hg1 : g - 1 ≠ 0) (hg2 : g + 1 ≠ 0) :
    JvalG (triSide c.s c.A) (triSide c.t0 c.B) c f g = Jval c f g := by
  have hjf : jetG (triSide c.s c.A) f = jet f :=
    funext (jetG_triSide c.s c.A hf0 hf1 hf2)
  have hjg : jetG (triSide c.t0 c.B) g = jet g :=
    funext (jetG_triSide c.t0 c.B hg0 hg1 hg2)
  have hmono : jetMonoG (triSide c.s c.A) (triSide c.t0 c.B) f g = jetMono f g := by
    funext m
    rw [jetMonoG, jetMono, hjf, hjg]
  have hjet : ∀ j : Jet, jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g j = jetSum f g j := by
    intro j
    rw [jetSumG, jetSum, hmono]
  have hrow : ∀ rs : List Row,
      rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g rs = rowSum f g rs := fun _ => rfl
  rw [JvalG, Jval, preG_triSide, preG_triSide]
  rw [show (∑ k ∈ Finset.range c.jets.length,
        rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.rows.getD k [])
          * jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.jets.getD k ⟨0, 0, []⟩))
      = ∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩) from
      Finset.sum_congr rfl fun k _ => by rw [hrow, hjet]]
  ring

/-! ### The degeneration test, unconditionally

`ellG_triSide` and `JvalG_triSide` above carry the nondegeneracy hypotheses of
`JSP773.TriC2.ell_eq_sum`.  They are not needed: if `f` is one of `0, 1, −1` then `f` is a constant,
`RF.deriv f = 0`, and both sides are `0`. -/

/-- **Degeneration, with no hypothesis on `f`.** -/
theorem ellG_triSide' (s A : ℕ) (f : RatFunc 𝕜) : ellG (triSide s A) f = ell f := by
  have key : RF.deriv f = 0 → ellG (triSide s A) f = ell f := by
    intro hd
    rw [ellG, ell, hd, triSide]
    simp [levVR]
  by_cases h0 : f = 0
  · exact key (by rw [h0]; exact RF.deriv_zero)
  by_cases h1 : f - 1 = 0
  · have hf1 : f = 1 := by linear_combination h1
    exact key (by rw [hf1]; exact RF.deriv_one)
  by_cases h2 : f + 1 = 0
  · have hf2 : f = -1 := by linear_combination h2
    exact key (by rw [hf2, RF.deriv_neg, RF.deriv_one]; ring)
  exact ellG_triSide s A h0 h1 h2

/-- **Degeneration of the jets, with no hypothesis on `f`.** -/
theorem jetG_triSide' (s A : ℕ) (f : RatFunc 𝕜) (i : ℕ) : jetG (triSide s A) f i = jet f i := by
  rw [jetG, jet, ellG_triSide']

/-- **Degeneration of the differential, with no hypothesis on `f` or `g`.**  `JvalG` at Appendix
C's two sides is `JSP773.TriC2.Jval`, the row stride `2` being carried by `SideG.str`. -/
theorem JvalG_triSide' (c : Cert) (f g : RatFunc 𝕜) :
    JvalG (triSide c.s c.A) (triSide c.t0 c.B) c f g = Jval c f g := by
  have hjf : jetG (triSide c.s c.A) f = jet f := funext (jetG_triSide' c.s c.A f)
  have hjg : jetG (triSide c.t0 c.B) g = jet g := funext (jetG_triSide' c.t0 c.B g)
  have hmono : jetMonoG (triSide c.s c.A) (triSide c.t0 c.B) f g = jetMono f g := by
    funext m
    rw [jetMonoG, jetMono, hjf, hjg]
  have hjet : ∀ j : Jet, jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g j = jetSum f g j := by
    intro j
    rw [jetSumG, jetSum, hmono]
  have hrow : ∀ rs : List Row,
      rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g rs = rowSum f g rs := fun _ => rfl
  rw [JvalG, Jval, preG_triSide, preG_triSide]
  rw [show (∑ k ∈ Finset.range c.jets.length,
        rowSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.rows.getD k [])
          * jetSumG (triSide c.s c.A) (triSide c.t0 c.B) f g (c.jets.getD k ⟨0, 0, []⟩))
      = ∑ k ∈ Finset.range c.jets.length,
        rowSum f g (c.rows.getD k []) * jetSum f g (c.jets.getD k ⟨0, 0, []⟩) from
      Finset.sum_congr rfl fun k _ => by rw [hrow, hjet]]
  ring

#print axioms ellG_eq
#print axioms ellG_leadInf
#print axioms jetG_leadInf
#print axioms ellG_triSide
#print axioms JvalG_triSide
#print axioms ellG_triSide'
#print axioms JvalG_triSide'
#print axioms sideI_gridSideF
#print axioms sideI_gridSideG

end JSP773.TriD

end
