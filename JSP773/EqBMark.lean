import JSP773.EqBTerm

/-!
# Appendix B §5.1: regularity at a common marked point

**Leaf of this file.** `ordGE_Jv_mark` : at a point `τ` where `f` takes the grid value `v_i` to
order `p ≥ 1` and `g` takes the grid value `v_j` to order `q ≥ 1`, the local certificate
`LocalCert k w s tm Cc v_i v_j p q` forces `J` to be regular at `τ`.

Plan: plan_B §1.6 (the intrinsic local lemma — "**内蕴的局部引理**"), listed as task **B5**
(the one piece of plan_B that is a *rewrite* of the paper, not a transcription).
Paper: B §5.1 (and B §2, paragraph 3, which is the special case `w = 3`, `e = 0`).

**The statement is route-neutral**: it mentions only `LocalCert` (a rational-arithmetic condition
on the coefficient table) and `RF.OrdGE`.  Either of the two routes below proves it.

*Intrinsic route (plan_B §1.6, recommended, ~450 lines).*  Put `x = f - v_i`, `y = g - v_j`,
`r = r_{v_i}`, `r' = r_{v_j}`, `θ = r V / (r' U)`, `T = p θ - q`, `D = (r/U)·d/dt`,
`S = p D(T) - T`.  Then
1. `ord_τ U = -1` and `(t - τ) U ≡ r p` modulo order `≥ 1`;
2. `ord_τ T ≥ 1`, `ord_τ S ≥ 2`;
3. the exact identity `J = (U/(rp))^w · Π'(x, y, T, S)`, where
   `Π' = ∑ C (rp)^{c+e} r'^{d+e} P(v_i + x)(v_i + x)^a P(v_j + y)(v_j + y)^b (q+T)^d (T+S)^e`;
4. `LocalCert` says every monomial of `Π'` of weight `< w` vanishes, and
   `ord_τ x = p`, `ord_τ y = q`, `ord_τ T ≥ 1`, `ord_τ S ≥ 2` give
   `ord_τ Π'(x,y,T,S) ≥ w`, hence `ord_τ J ≥ w · (-1) + w = 0`.
   Only three facts are used: the Euler property (`h` regular ⟹ `h'` regular, i.e.
   `RF.OrdGE.deriv_regular`), `V = (r'/(rp)) U (q + T)` (definition of `θ`), and the Wronskian
   identity `Z = U² (V/U)' = U³ (r'/r²) D(θ)` with `D(θ) = (T+S)/p²`.
   plan_B §1.6 reports a numerical verification of (3) on ten random local expansions.

*Paper route (B §5.1 verbatim, ~2–3× the work).*  Formal coordinates `F_ξ` solving
`u F_ξ'(u) = r P(F_ξ(u))`, the substitution `u = z^p`, `v = z^q B(z)`, and the weight `(1,1,3)`
transformation law.  Needs power series, a `p`-th root of a unit and compositional inverses.
plan_B §1.6 proves that the two certificates are equivalent (the substitution `x = u + O(u²)` is
unitriangular and preserves "all monomials of weight `≥ w`"), so `LocalCert` as stated here is also
what the paper's test verifies.

**Hints.**
* `p` and `q` are the *actual* orders of `f - v_i` and `g - v_j`; no bound on them is assumed, and
  `LocalCert` is vacuous as soon as `p + q ≥ w`, so there is nothing to do in that case.
* `f ≠ 0`, `g ≠ 0`, `Pat k f ≠ 0`, `Pat k g ≠ 0` and `ord_τ (Pat k f) = p` all follow from the
  hypotheses (the grid levels are pairwise distinct in characteristic zero, so exactly one factor
  of `Pat` vanishes at `τ`).
* The sum over `s` commutes with everything: prove the per-term identity (3) first and only then
  sum (`RF.OrdGE.sum`).
-/


noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### Private additions to the `RF` calculus

`JSP773.RF` keeps a few trivialities private; we re-derive the ones we need. -/

private lemma ordAt_zero' (τ : 𝕜) : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
  have h := RF.ordAt_inv τ (0 : RatFunc 𝕜)
  rw [inv_zero] at h
  omega

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [← RatFunc.algebraMap_C]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)

private lemma X_sub_C_ne_zero' (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h2 := RF.ordAt_X_sub_C (F := 𝕜) τ
  rw [h, ordAt_zero'] at h2
  exact absurd h2 (by norm_num)

/-- Dividing by something of order `0` does not change an `OrdGE` bound. -/
private lemma ordGE_div_of_ordAt_zero {τ : 𝕜} {a : ℤ} {x y : RatFunc 𝕜} (hx : RF.OrdGE τ a x)
    (hy : RF.ordAt τ y = 0) (hy0 : y ≠ 0) : RF.OrdGE τ a (x / y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [RF.ordAt_div τ hx0 hy0, hy, sub_zero]; exact hx.resolve_left hx0)

private lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

/-- A function congruent to a nonzero constant modulo order `1` is a local unit. -/
private lemma unit_of_congr {τ : 𝕜} {A : RatFunc 𝕜} {a : 𝕜} (ha : a ≠ 0)
    (hA : RF.OrdGE τ 1 (A - RatFunc.C a)) : A ≠ 0 ∧ RF.ordAt τ A = 0 := by
  have hCa : (RatFunc.C a : RatFunc 𝕜) ≠ 0 := C_ne_zero' ha
  have hCa0 : RF.ordAt τ (RatFunc.C a : RatFunc 𝕜) = 0 := RF.ordAt_C τ ha
  have hsum : (RatFunc.C a + (A - RatFunc.C a) : RatFunc 𝕜) = A := by ring
  rcases eq_or_ne (A - RatFunc.C a) 0 with h0 | hne
  · rw [h0, add_zero] at hsum
    exact ⟨hsum ▸ hCa, hsum ▸ hCa0⟩
  · have hlt : RF.ordAt τ (RatFunc.C a : RatFunc 𝕜) < RF.ordAt τ (A - RatFunc.C a) := by
      rw [hCa0]
      exact lt_of_lt_of_le (by norm_num) (hA.resolve_left hne)
    obtain ⟨h1, h2⟩ := RF.ordAt_add_eq_of_lt τ hCa hne hlt
    rw [hsum] at h1 h2
    exact ⟨h1, by rw [h2, hCa0]⟩

/-- A product of "constant plus small" factors is congruent to the product of the constants. -/
private lemma ordGE_prod_sub {α : Type*} {τ : 𝕜} {x : RatFunc 𝕜} (hx : RF.OrdGE τ 1 x)
    (c : α → 𝕜) (s : Finset α) :
    RF.OrdGE τ 1 ((∏ l ∈ s, (x + RatFunc.C (c l))) - RatFunc.C (∏ l ∈ s, c l)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Or.inl (by simp)
  | cons a s ha ih =>
    have hCprod : (RatFunc.C (∏ l ∈ Finset.cons a s ha, c l) : RatFunc 𝕜)
        = RatFunc.C (c a) * RatFunc.C (∏ l ∈ s, c l) := by
      rw [Finset.prod_cons, map_mul]
    have hreg : RF.OrdGE τ 0 (∏ l ∈ s, (x + RatFunc.C (c l))) := by
      have h := (ih.mono (by norm_num : (0:ℤ) ≤ 1)).add (RF.OrdGE.C τ (∏ l ∈ s, c l))
      simpa using h
    have key : (∏ l ∈ Finset.cons a s ha, (x + RatFunc.C (c l)))
          - RatFunc.C (∏ l ∈ Finset.cons a s ha, c l)
        = x * (∏ l ∈ s, (x + RatFunc.C (c l)))
          + RatFunc.C (c a) * ((∏ l ∈ s, (x + RatFunc.C (c l)))
              - RatFunc.C (∏ l ∈ s, c l)) := by
      rw [Finset.prod_cons, hCprod]; ring
    have hxP : RF.OrdGE τ 1 (x * (∏ l ∈ s, (x + RatFunc.C (c l)))) := by
      simpa using hx.mul hreg
    rw [key]
    exact hxP.add (ordGE_C_mul _ ih)

/-- The Euler property at order one: if `ord_τ T ≥ 1` then `(t - τ) T' - T` has order `≥ 2`.
This is the only instance of plan_B's property `(E)` that the proof needs. -/
private lemma euler_one {τ : 𝕜} {T : RatFunc 𝕜} (hT : RF.OrdGE τ 1 T) :
    RF.OrdGE τ 2 ((RatFunc.X - RatFunc.C τ) * RF.deriv T - T) := by
  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have huord : RF.ordAt τ (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := RF.ordAt_X_sub_C τ
  have hdu : RF.deriv (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := by
    rw [RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero]
  have hquot : RF.OrdGE τ 0 (T / (RatFunc.X - RatFunc.C τ)) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [RF.ordAt_div τ hT0 hu0, huord]
      have := hT.resolve_left hT0
      omega
  have hkey : (RatFunc.X - RatFunc.C τ) * RF.deriv T - T
      = (RatFunc.X - RatFunc.C τ) ^ 2 * RF.deriv (T / (RatFunc.X - RatFunc.C τ)) := by
    rw [RF.deriv_div' _ _ hu0, hdu]
    field_simp
  rw [hkey]
  have hu1 : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) := Or.inr (by rw [huord])
  simpa using (hu1.pow 2).mul (RF.OrdGE.deriv_regular hquot)

/-! ### The residue constant at a grid level -/

private lemma gv_sub_ne_zero {k l m : ℕ} (h : l ≠ m) : gv ℚ k l - gv ℚ k m ≠ 0 := by
  simp only [gv]
  intro hc
  have hlm : (l : ℚ) = (m : ℚ) := by linarith
  exact h (Nat.cast_injective hlm)

/-- `P'(v_i) = ∏_{l ≠ i} (v_i - v_l)`: differentiate the split product. -/
private lemma dgP_eval {k i : ℕ} (hi : i < k) :
    (derivative (gP ℚ k)).eval (gv ℚ k i)
      = ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) := by
  classical
  have hsplit : gP ℚ k = (X - C (gv ℚ k i)) * ∏ l ∈ (range k).erase i, (X - C (gv ℚ k l)) := by
    rw [gP]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp [Polynomial.eval_prod]

/-- `r_{v_i} · ∏_{l ≠ i} (v_i - v_l) = 1`: the residue constant is the inverse of `P'(v_i)`. -/
private lemma rres_mul_prod {k i : ℕ} (hi : i < k) :
    rres k (gv ℚ k i) * (∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l)) = 1 := by
  classical
  have hne : (∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => gv_sub_ne_zero (Finset.ne_of_mem_erase hl).symm
  rw [rres, dgP_eval hi]
  field_simp

/-! ### The ring hom carrying the rational certificate constants into `RatFunc 𝕜` -/

/-- The certificate constants, viewed in `RatFunc 𝕜`. -/
private def cst (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] : ℚ →+* RatFunc 𝕜 :=
  (RatFunc.C : 𝕜 →+* RatFunc 𝕜).comp (Rat.castHom 𝕜)

private lemma cst_apply (c : ℚ) : cst 𝕜 c = RatFunc.C ((c : ℚ) : 𝕜) := rfl

private lemma cst_ne_zero {c : ℚ} (hc : c ≠ 0) : cst 𝕜 c ≠ 0 := by
  rw [cst_apply]
  exact C_ne_zero' (by exact_mod_cast hc)

private lemma ordAt_cst (τ : 𝕜) {c : ℚ} (hc : c ≠ 0) : RF.ordAt τ (cst 𝕜 c) = 0 := by
  rw [cst_apply]
  exact RF.ordAt_C τ (by exact_mod_cast hc)

private lemma ordGE_cst_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : ℚ) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (cst 𝕜 c * x) := by
  rw [cst_apply]
  exact ordGE_C_mul _ hx

/-! ### Step 1: the local behaviour of `U` at a marked point -/

/-- At a marked point of `f` (grid level `v_i`, local order `p ≥ 1`), `U = f'/P(f)` is nonzero
and `(t - τ)·U ≡ r_{v_i}·p` modulo order `1`.  This is plan_B §1.6, claim 1. -/
private lemma mark_tU {k : ℕ} {f : RatFunc 𝕜} {τ : 𝕜} {i p : ℕ} (hi : i < k) (hp : 1 ≤ p)
    (hfm : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ)) :
    Uf k f ≠ 0 ∧
      RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * Uf k f
        - RatFunc.C (((rres k (gv ℚ k i) : ℚ) : 𝕜) * (p : 𝕜))) := by
  classical
  set x : RatFunc 𝕜 := f - RatFunc.C (gv 𝕜 k i) with hxdef
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, ordAt_zero'] at hfm
    omega
  have hx1 : RF.OrdGE τ 1 x := Or.inr (by rw [hfm]; exact_mod_cast hp)
  -- the complementary factors
  set Q : RatFunc 𝕜 := ∏ l ∈ (range k).erase i, (f - RatFunc.C (gv 𝕜 k l)) with hQdef
  have hPat : Pat k f = x * Q := by
    rw [Pat, hQdef, hxdef]
    exact (Finset.mul_prod_erase (range k) _ (mem_range.mpr hi)).symm
  have hfac : ∀ l : ℕ, f - RatFunc.C (gv 𝕜 k l) = x + RatFunc.C (gv 𝕜 k i - gv 𝕜 k l) := by
    intro l
    rw [hxdef, map_sub]
    ring
  set cq : ℚ := ∏ l ∈ (range k).erase i, (gv ℚ k i - gv ℚ k l) with hcqdef
  have hcq0 : cq ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl => gv_sub_ne_zero (Finset.ne_of_mem_erase hl).symm
  have hcqk : ((cq : ℚ) : 𝕜) = ∏ l ∈ (range k).erase i, (gv 𝕜 k i - gv 𝕜 k l) := by
    rw [hcqdef]
    push_cast
    exact Finset.prod_congr rfl fun l _ => by rw [gv_cast, gv_cast]
  have hQsub : RF.OrdGE τ 1 (Q - RatFunc.C ((cq : ℚ) : 𝕜)) := by
    rw [hQdef, hcqk, Finset.prod_congr rfl (fun l (_ : l ∈ (range k).erase i) => hfac l)]
    exact ordGE_prod_sub hx1 (fun l => gv 𝕜 k i - gv 𝕜 k l) _
  obtain ⟨hQ0, hQord⟩ := unit_of_congr (a := ((cq : ℚ) : 𝕜))
    (by exact_mod_cast hcq0) hQsub
  -- the derivative
  have hdf : RF.deriv f = RF.deriv x := by rw [hxdef, RF.deriv_sub, RF.deriv_C, sub_zero]
  obtain ⟨hdx0, _⟩ := RF.ordAt_deriv τ hx0 (by rw [hfm]; omega)
  have hUrw : Uf k f = (RF.deriv x / x) / Q := by
    rw [Uf, hPat, hdf]
    field_simp
  refine ⟨by rw [hUrw]; exact div_ne_zero (div_ne_zero hdx0 hx0) hQ0, ?_⟩
  -- the congruence
  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have hu1 : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (by rw [RF.ordAt_X_sub_C])
  have hlog := RF.OrdGE.logDeriv τ hx0
  rw [hfm] at hlog
  have hL : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x)
      - RatFunc.C ((p : 𝕜))) := by
    have h := hu1.mul hlog
    have heq : (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x
          - RatFunc.C (((p : ℤ) : 𝕜)) / (RatFunc.X - RatFunc.C τ))
        = (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C ((p : 𝕜)) := by
      push_cast
      field_simp
    rw [heq] at h
    simpa using h
  -- combine
  set ρ : 𝕜 := ((rres k (gv ℚ k i) : ℚ) : 𝕜) with hρdef
  have hρcq : ρ * ((cq : ℚ) : 𝕜) = 1 := by
    rw [hρdef, ← Rat.cast_mul, hcqdef]
    rw [rres_mul_prod hi]
    norm_num
  have hCid : (RatFunc.C (ρ * (p : 𝕜)) * RatFunc.C ((cq : ℚ) : 𝕜) : RatFunc 𝕜)
      = RatFunc.C ((p : 𝕜)) := by
    rw [← map_mul]
    congr 1
    calc ρ * (p : 𝕜) * ((cq : ℚ) : 𝕜) = (ρ * ((cq : ℚ) : 𝕜)) * (p : 𝕜) := by ring
      _ = (p : 𝕜) := by rw [hρcq]; ring
  have hnum : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x)
      - RatFunc.C (ρ * (p : 𝕜)) * Q) := by
    have hsplit : (RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C (ρ * (p : 𝕜)) * Q
        = ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C ((p : 𝕜)))
          + RatFunc.C (ρ * (p : 𝕜)) * (RatFunc.C ((cq : ℚ) : 𝕜) - Q) := by
      linear_combination -hCid
    rw [hsplit]
    exact hL.add (ordGE_C_mul _ (by simpa using hQsub.neg))
  have hfinal : (RatFunc.X - RatFunc.C τ) * Uf k f - RatFunc.C (ρ * (p : 𝕜))
      = ((RatFunc.X - RatFunc.C τ) * (RF.deriv x / x) - RatFunc.C (ρ * (p : 𝕜)) * Q) / Q := by
    rw [hUrw]
    field_simp
  rw [hfinal]
  exact ordGE_div_of_ordAt_zero hnum hQord hQ0

/-! ### Step 1b: the intrinsic quantities `T` and `S`

`θ = r V / (r' U)`, `T = p θ - q`, `D = (r/U) d/dt`, `S = p D(T) - T` (plan_B §1.6).  We expose
only the two *division-free* relations that the identity of Step 2 consumes, together with the
order estimates `ord_τ T ≥ 1`, `ord_τ S ≥ 2` (plan_B §1.6, claim 2). -/

private lemma mark_TS {τ : 𝕜} {U V : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hρ0 : ρ ≠ 0) (hρ'0 : ρ' ≠ 0) (hpp0 : pp ≠ 0) (hqq0 : qq ≠ 0)
    (hU0 : U ≠ 0) (_hV0 : V ≠ 0)
    (hA : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)))
    (hB : RF.OrdGE τ 1 ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))) :
    RF.ordAt τ U = -1 ∧
      ∃ T S : RatFunc 𝕜,
        RF.OrdGE τ 1 T ∧ RF.OrdGE τ 2 S ∧
        RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T) ∧
        RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S) := by
  have hu0 : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := X_sub_C_ne_zero' τ
  have huord : RF.ordAt τ (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) = 1 := RF.ordAt_X_sub_C τ
  have hCρ : (RatFunc.C ρ : RatFunc 𝕜) ≠ 0 := C_ne_zero' hρ0
  have hCρ' : (RatFunc.C ρ' : RatFunc 𝕜) ≠ 0 := C_ne_zero' hρ'0
  have hCpp : (RatFunc.C pp : RatFunc 𝕜) ≠ 0 := C_ne_zero' hpp0
  obtain ⟨hA0, hAord⟩ := unit_of_congr (mul_ne_zero hρ0 hpp0) hA
  obtain ⟨hB0, hBord⟩ := unit_of_congr (mul_ne_zero hρ'0 hqq0) hB
  have hUord : RF.ordAt τ U = -1 := by
    have h := RF.ordAt_mul τ hu0 hU0
    rw [huord, hAord] at h
    omega
  refine ⟨hUord, (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U),
    (RatFunc.C (pp * ρ) *
        RF.deriv ((RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U))
      - U * ((RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U))) / U,
    ?_, ?_, ?_, ?_⟩
  · -- `ord_τ T ≥ 1`
    have hrw : (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U)
        = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U))
          / (RatFunc.C ρ' * ((RatFunc.X - RatFunc.C τ) * U)) := by
      field_simp
      try ring
    have hnum : RF.OrdGE τ 1 (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
        - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)) := by
      have hc : (RatFunc.C (pp * ρ) * RatFunc.C (ρ' * qq) : RatFunc 𝕜)
          = RatFunc.C (qq * ρ') * RatFunc.C (ρ * pp) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring
      have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)
          = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) := by
        linear_combination hc
      rw [hsp]
      exact (ordGE_C_mul _ hB).sub (ordGE_C_mul _ hA)
    rw [hrw]
    refine ordGE_div_of_ordAt_zero hnum ?_ (mul_ne_zero hCρ' hA0)
    rw [RF.ordAt_mul τ hCρ' hA0, RF.ordAt_C τ hρ'0, hAord]
    norm_num
  · -- `ord_τ S ≥ 2`
    set T : RatFunc 𝕜 :=
      (RatFunc.C (pp * ρ) * V - RatFunc.C (qq * ρ') * U) / (RatFunc.C ρ' * U) with hTdef
    have hT1 : RF.OrdGE τ 1 T := by
      have hrw : T = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U))
          / (RatFunc.C ρ' * ((RatFunc.X - RatFunc.C τ) * U)) := by
        rw [hTdef]
        field_simp
        try ring
      have hc : (RatFunc.C (pp * ρ) * RatFunc.C (ρ' * qq) : RatFunc 𝕜)
          = RatFunc.C (qq * ρ') * RatFunc.C (ρ * pp) := by
        rw [← map_mul, ← map_mul]
        congr 1
        ring
      have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V)
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U)
          = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * V - RatFunc.C (ρ' * qq))
            - RatFunc.C (qq * ρ') * ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) := by
        linear_combination hc
      rw [hrw, hsp]
      refine ordGE_div_of_ordAt_zero ((ordGE_C_mul _ hB).sub (ordGE_C_mul _ hA)) ?_
        (mul_ne_zero hCρ' hA0)
      rw [RF.ordAt_mul τ hCρ' hA0, RF.ordAt_C τ hρ'0, hAord]
      norm_num
    have hrw : (RatFunc.C (pp * ρ) * RF.deriv T - U * T) / U
        = (RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T)
            - ((RatFunc.X - RatFunc.C τ) * U) * T) / ((RatFunc.X - RatFunc.C τ) * U) := by
      field_simp
      try ring
    have hsp : RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T)
          - ((RatFunc.X - RatFunc.C τ) * U) * T
        = RatFunc.C (pp * ρ) * ((RatFunc.X - RatFunc.C τ) * RF.deriv T - T)
          - ((RatFunc.X - RatFunc.C τ) * U - RatFunc.C (ρ * pp)) * T := by
      have hc : (RatFunc.C (pp * ρ) : RatFunc 𝕜) = RatFunc.C (ρ * pp) := by
        congr 1
        ring
      linear_combination T * hc
    rw [hrw, hsp]
    refine ordGE_div_of_ordAt_zero ?_ hAord hA0
    refine (ordGE_C_mul _ (euler_one hT1)).sub ?_
    simpa using hA.mul hT1
  · -- `(ρ p) V = ρ' U (q + T)`
    simp only [map_mul]
    field_simp
    ring
  · -- `(p ρ) T' = U (T + S)`
    simp only [map_mul]
    field_simp
    try ring

/-! ### Step 2: the exact intrinsic identity (plan_B §1.6, claim 3) -/

/-- The Wronskian in intrinsic coordinates: `(ρ p)² (U V' - U' V) = ρ' U³ (T + S)`.  This is the
algebraic form of "`Z` has weight `3` and its second-derivative terms cancel"; it is pure ring
arithmetic in `hV` and `hS`. -/
private lemma wronskian_eq {U V T S : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hV : RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T))
    (hS : RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S)) :
    (RatFunc.C ρ * RatFunc.C pp) ^ 2 * (U * RF.deriv V - RF.deriv U * V)
      = RatFunc.C ρ' * U ^ 3 * (T + S) := by
  have hL : RF.deriv (RatFunc.C ρ * RatFunc.C pp * V)
      = RatFunc.C ρ * RatFunc.C pp * RF.deriv V := by
    rw [← map_mul, RF.deriv_C_mul, map_mul]
  have hR : RF.deriv (RatFunc.C ρ' * U * (RatFunc.C qq + T))
      = RatFunc.C ρ' * (RF.deriv U * (RatFunc.C qq + T) + U * RF.deriv T) := by
    rw [mul_assoc, RF.deriv_C_mul, RF.deriv_mul, RF.deriv_add, RF.deriv_C, zero_add]
  have hdV : RatFunc.C ρ * RatFunc.C pp * RF.deriv V
      = RatFunc.C ρ' * (RF.deriv U * (RatFunc.C qq + T) + U * RF.deriv T) := by
    have h := congrArg RF.deriv hV
    rw [hL, hR] at h
    exact h
  linear_combination (-(RatFunc.C ρ * RatFunc.C pp * RF.deriv U)) * hV
    + (RatFunc.C ρ * RatFunc.C pp * U) * hdV + (RatFunc.C ρ' * U ^ 2) * hS

/-- **The per-term intrinsic identity** (plan_B §1.6, claim 3), for a single monomial of weight
`w = c + d + 3e`:
`P(f)P(g) f^a g^b U^c V^d Z^e · (ρ p)^w
   = (ρ p)^{c+e} ρ'^{d+e} · U^w · (P(f) f^a) · (P(g) g^b) · (q + T)^d (T + S)^e`.
It needs no nonvanishing hypothesis: `hV` and `hS` are enough. -/
private lemma term_identity {c d e a b w : ℕ} (hw : c + d + 3 * e = w)
    {U V Pf Pg F G T S : RatFunc 𝕜} {ρ ρ' pp qq : 𝕜}
    (hV : RatFunc.C ρ * RatFunc.C pp * V = RatFunc.C ρ' * U * (RatFunc.C qq + T))
    (hS : RatFunc.C pp * RatFunc.C ρ * RF.deriv T = U * (T + S)) :
    (Pf * Pg * F ^ a * G ^ b * U ^ c * V ^ d * (U * RF.deriv V - RF.deriv U * V) ^ e)
        * (RatFunc.C ρ * RatFunc.C pp) ^ w
      = (RatFunc.C ρ * RatFunc.C pp) ^ (c + e) * RatFunc.C ρ' ^ (d + e) * U ^ w
          * (Pf * F ^ a) * (Pg * G ^ b) * (RatFunc.C qq + T) ^ d * (T + S) ^ e := by
  subst hw
  have hZ := wronskian_eq hV hS
  have h1 : (RatFunc.C ρ * RatFunc.C pp) ^ d * V ^ d
      = RatFunc.C ρ' ^ d * U ^ d * (RatFunc.C qq + T) ^ d := by
    have h := congrArg (fun z : RatFunc 𝕜 => z ^ d) hV
    simpa [mul_pow] using h
  have h2 : (((RatFunc.C ρ * RatFunc.C pp) ^ 2) ^ e) * (U * RF.deriv V - RF.deriv U * V) ^ e
      = RatFunc.C ρ' ^ e * (U ^ 3) ^ e * (T + S) ^ e := by
    have h := congrArg (fun z : RatFunc 𝕜 => z ^ e) hZ
    simpa [mul_pow] using h
  linear_combination
    (Pf * Pg * F ^ a * G ^ b * U ^ c * (RatFunc.C ρ * RatFunc.C pp) ^ (c + e)
      * ((((RatFunc.C ρ * RatFunc.C pp) ^ 2) ^ e)
        * (U * RF.deriv V - RF.deriv U * V) ^ e)) * h1
    + (Pf * Pg * F ^ a * G ^ b * U ^ c * (RatFunc.C ρ * RatFunc.C pp) ^ (c + e)
      * (RatFunc.C ρ' ^ d * U ^ d * (RatFunc.C qq + T) ^ d)) * h2

/-! ### Step 3: the coefficient expansions -/

private lemma eval₂_prod {R : Type*} [CommRing R] (φ : ℚ →+* R) (z : R) (t : Finset ℕ)
    (G : ℕ → ℚ[X]) :
    Polynomial.eval₂ φ z (∏ l ∈ t, G l) = ∏ l ∈ t, Polynomial.eval₂ φ z (G l) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.prod_cons, Finset.prod_cons, Polynomial.eval₂_mul, ih]

/-- `P(f) f^a` expanded in powers of `x = f - ξ`: the coefficients are `phi k ξ a ·`. -/
private lemma pat_pow_expand {k : ℕ} (ξ : ℚ) (a : ℕ) (f : RatFunc 𝕜) {N : ℕ} (hN : k + a < N) :
    Pat k f * f ^ a = ∑ n ∈ range N, cst 𝕜 (phi k ξ a n) * (f - cst 𝕜 ξ) ^ n := by
  classical
  set Ψ : ℚ[X] := ((gP ℚ k).comp (X + C ξ)) * (X + C ξ) ^ a with hΨ
  have hzf : (f - cst 𝕜 ξ) + cst 𝕜 ξ = f := by ring
  have hgPdeg : (gP ℚ k).natDegree = k := by
    rw [gP, Polynomial.natDegree_prod _ _ (fun l _ => Polynomial.X_sub_C_ne_zero (gv ℚ k l))]
    simp
  have hdeg : Ψ.natDegree < N := by
    refine lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le ?_) hN
    have h1 : ((gP ℚ k).comp (X + C ξ)).natDegree = k := by
      rw [Polynomial.natDegree_comp, hgPdeg, Polynomial.natDegree_X_add_C, mul_one]
    have h2 : ((X + C ξ : ℚ[X]) ^ a).natDegree = a := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    rw [h1, h2]
  have h2 := Polynomial.eval₂_eq_sum_range' (cst 𝕜) hdeg (f - cst 𝕜 ξ)
  have h1 : Polynomial.eval₂ (cst 𝕜) (f - cst 𝕜 ξ) Ψ = Pat k f * f ^ a := by
    rw [hΨ, Polynomial.eval₂_mul, Polynomial.eval₂_comp]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hzf]
    congr 1
    rw [gP, eval₂_prod, Pat]
    exact Finset.prod_congr rfl fun l _ => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, cst_apply, gv_cast]
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun n _ => by rw [hΨ]; rfl

/-- `(q + T)^d (T + S)^e` expanded in `T, S`: the coefficients are `binTS d e q · ·`. -/
private lemma binTS_expand (d e : ℕ) (qq : ℚ) (T S : RatFunc 𝕜) {M : ℕ} (hM : d + e < M) :
    (cst 𝕜 qq + T) ^ d * (T + S) ^ e
      = ∑ l ∈ range M, ∑ h ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h) := by
  classical
  rw [Finset.sum_comm]
  have inner : ∀ h ∈ range M,
      (∑ l ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h))
        = if h ≤ e then
            (∑ t ∈ range (d + 1),
              cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                * (T ^ (t + (e - h)) * S ^ h))
          else 0 := by
    intro h _
    by_cases hhe : h ≤ e
    · rw [if_pos hhe]
      have hb : ∀ l : ℕ, cst 𝕜 (binTS d e qq l h)
          = ∑ t ∈ range (d + 1),
              (if t + (e - h) = l then
                 cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ)) else 0) := by
        intro l
        rw [binTS, if_pos hhe, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hc : t + (e - h) = l
        · simp [hc]
        · simp [hc]
      calc (∑ l ∈ range M, cst 𝕜 (binTS d e qq l h) * (T ^ l * S ^ h))
          = ∑ l ∈ range M, ∑ t ∈ range (d + 1),
              (if t + (e - h) = l then
                cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                  * (T ^ l * S ^ h) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hb l, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by
              by_cases hc : t + (e - h) = l
              · simp [hc]
              · simp [hc]
        _ = ∑ t ∈ range (d + 1), ∑ l ∈ range M,
              (if t + (e - h) = l then
                cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                  * (T ^ l * S ^ h) else 0) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.sum_ite_eq (range M) (t + (e - h))
              (fun l => cst 𝕜 ((d.choose t : ℚ) * qq ^ (d - t) * ((e.choose h : ℕ) : ℚ))
                * (T ^ l * S ^ h)),
              if_pos (mem_range.mpr (by have := mem_range.mp ht; omega))]
    · rw [if_neg hhe]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [binTS, if_neg hhe, map_zero, zero_mul]
  rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
  have hfil : (range M).filter (fun h => h ≤ e) = range (e + 1) := by
    ext h
    simp only [mem_filter, mem_range]
    omega
  rw [hfil, add_comm (cst 𝕜 qq) T, add_pow T (cst 𝕜 qq) d, add_comm T S, add_pow S T e,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [map_mul, map_pow, map_natCast, pow_add]
  ring

/-- `[x^0] P(ξ + x)(ξ + x)^a = P(ξ) ξ^a = 0` at a grid level. -/
private lemma phi_zero {k i : ℕ} (hi : i < k) (a : ℕ) : phi k (gv ℚ k i) a 0 = 0 := by
  classical
  have hP : (gP ℚ k).eval (gv ℚ k i) = 0 := by
    rw [gP, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (mem_range.mpr hi) ?_
    simp
  rw [phi, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_comp, zero_add, hP, zero_mul]

/-- Distributing a constant over a product of four truncated expansions. -/
private lemma mul_sum4 {A : Type*} [CommRing A] (c : A) (N M : ℕ) (a b : ℕ → A)
    (cc : ℕ → ℕ → A) :
    c * ((∑ n ∈ range N, a n) * ((∑ m ∈ range N, b m)
        * (∑ l ∈ range M, ∑ h ∈ range M, cc l h)))
      = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M,
          c * (a n * (b m * cc l h)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- Moving the sum over the coefficient table inside the four monomial sums. -/
private lemma sum_swap4 {A : Type*} [AddCommMonoid A] {ι : Type*} (s : Finset ι) (N M : ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → A) :
    (∑ σ ∈ s, ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M, F σ n m l h)
      = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M, ∑ σ ∈ s, F σ n m l h := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

/-! ### Step 4: assembly -/

/-- **Leaf (hard — plan_B task B5).** B §5.1: the local certificate at a pair of marked levels
implies that `J` has no pole at a common marked point. -/
theorem ordGE_Jv_mark {k w : ℕ} {ι : Type*} (hk : 2 ≤ k) {f g : RatFunc 𝕜} {τ : 𝕜} {i j p q : ℕ}
    (hi : i < k) (hj : j < k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hfm : RF.ordAt τ (f - RatFunc.C (gv 𝕜 k i)) = (p : ℤ))
    (hgm : RF.ordAt τ (g - RatFunc.C (gv 𝕜 k j)) = (q : ℤ))
    {s : Finset ι} {tm : ι → Term} {Cc : ι → ℚ}
    (hwt : ∀ x ∈ s, (tm x).wt = w)
    (hcert : LocalCert k w s tm Cc (gv ℚ k i) (gv ℚ k j) p q) :
    RF.OrdGE τ 0 (Jv k s tm Cc f g) := by
  classical
  -- the rational residue constants are nonzero
  have hrq : rres k (gv ℚ k i) ≠ 0 := left_ne_zero_of_mul_eq_one (rres_mul_prod hi)
  have hrq' : rres k (gv ℚ k j) ≠ 0 := left_ne_zero_of_mul_eq_one (rres_mul_prod hj)
  -- name the four scalars
  obtain ⟨ρ, hρ⟩ : ∃ r : 𝕜, r = ((rres k (gv ℚ k i) : ℚ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'⟩ : ∃ r : 𝕜, r = ((rres k (gv ℚ k j) : ℚ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ r : 𝕜, r = ((p : ℕ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ r : 𝕜, r = ((q : ℕ) : 𝕜) := ⟨_, rfl⟩
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact_mod_cast hrq
  have hρ'0 : ρ' ≠ 0 := by rw [hρ']; exact_mod_cast hrq'
  have hpp0 : pp ≠ 0 := by rw [hpp]; exact Nat.cast_ne_zero.mpr (by omega)
  have hqq0 : qq ≠ 0 := by rw [hqq]; exact Nat.cast_ne_zero.mpr (by omega)
  have hcst1 : cst 𝕜 (rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) = RatFunc.C ρ * RatFunc.C pp := by
    rw [hρ, hpp, map_mul, cst_apply, cst_apply, Rat.cast_natCast]
  have hcst2 : cst 𝕜 (rres k (gv ℚ k j)) = RatFunc.C ρ' := by rw [hρ', cst_apply]
  have hcstq : cst 𝕜 ((q : ℕ) : ℚ) = RatFunc.C qq := by rw [hqq, cst_apply, Rat.cast_natCast]
  -- the local behaviour of `U` and `V`, and the intrinsic quantities `T`, `S`
  obtain ⟨hU0, hAcong⟩ := mark_tU hi hp hfm
  obtain ⟨hV0, hBcong⟩ := mark_tU hj hq hgm
  rw [← hρ, ← hpp] at hAcong
  rw [← hρ', ← hqq] at hBcong
  obtain ⟨hUord, T, S, hT1, hS2, hVid, hSid⟩ :=
    mark_TS hρ0 hρ'0 hpp0 hqq0 hU0 hV0 hAcong hBcong
  -- the two local coordinates
  have hx : RF.OrdGE τ (p : ℤ) (f - cst 𝕜 (gv ℚ k i)) := by
    rw [cst_apply, gv_cast]
    exact Or.inr (le_of_eq hfm.symm)
  have hy : RF.OrdGE τ (q : ℤ) (g - cst 𝕜 (gv ℚ k j)) := by
    rw [cst_apply, gv_cast]
    exact Or.inr (le_of_eq hgm.symm)
  -- uniform truncation bounds
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = k + (s.sup fun σ => max (tm σ).a (tm σ).b) + 1 := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (s.sup fun σ => (tm σ).d + (tm σ).e) + 1 := ⟨_, rfl⟩
  have hNa : ∀ σ ∈ s, k + (tm σ).a < N := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => max (tm σ).a (tm σ).b) hσ
    have h2 : (tm σ).a ≤ max (tm σ).a (tm σ).b := le_max_left _ _
    omega
  have hNb : ∀ σ ∈ s, k + (tm σ).b < N := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => max (tm σ).a (tm σ).b) hσ
    have h2 : (tm σ).b ≤ max (tm σ).a (tm σ).b := le_max_right _ _
    omega
  have hMd : ∀ σ ∈ s, (tm σ).d + (tm σ).e < M := by
    intro σ hσ
    have h1 := Finset.le_sup (f := fun σ => (tm σ).d + (tm σ).e) hσ
    omega
  -- Step 2 summed: `J · (ρ p)^w = U^w · Π'`
  have key : ∀ σ ∈ s,
      cst 𝕜 (Cc σ) * termV k f g (tm σ) * (RatFunc.C ρ * RatFunc.C pp) ^ w
        = Uf k f ^ w * (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e)))) := by
    intro σ hσ
    have hwσ : (tm σ).c + (tm σ).d + 3 * (tm σ).e = w := hwt σ hσ
    have hid := term_identity (a := (tm σ).a) (b := (tm σ).b) (Pf := Pat k f) (Pg := Pat k g)
      (F := f) (G := g) hwσ hVid hSid
    have hcc : cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) ^ ((tm σ).c + (tm σ).e)
          * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
        = cst 𝕜 (Cc σ) * ((RatFunc.C ρ * RatFunc.C pp) ^ ((tm σ).c + (tm σ).e)
            * RatFunc.C ρ' ^ ((tm σ).d + (tm σ).e)) := by
      rw [map_mul, map_mul, map_pow, map_pow, hcst1, hcst2]
    rw [hcc, hcstq]
    simp only [termV, Zf]
    linear_combination (cst 𝕜 (Cc σ)) * hid
  have hJ : Jv k s tm Cc f g * (RatFunc.C ρ * RatFunc.C pp) ^ w
      = Uf k f ^ w * ∑ σ ∈ s, (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e)))) := by
    rw [show Jv k s tm Cc f g = ∑ σ ∈ s, cst 𝕜 (Cc σ) * termV k f g (tm σ) from rfl,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl key
  -- Step 3+4: the certificate kills every monomial of weight `< w`
  have hord : RF.OrdGE τ (w : ℤ) (∑ σ ∈ s, (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ))
                ^ ((tm σ).c + (tm σ).e) * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e))))) := by
    have hexp : ∀ σ ∈ s,
        (cst 𝕜 (Cc σ * ((rres k (gv ℚ k i) * ((p : ℕ) : ℚ)) ^ ((tm σ).c + (tm σ).e)
              * rres k (gv ℚ k j) ^ ((tm σ).d + (tm σ).e)))
            * ((Pat k f * f ^ (tm σ).a) * ((Pat k g * g ^ (tm σ).b)
                * ((cst 𝕜 ((q : ℕ) : ℚ) + T) ^ (tm σ).d * (T + S) ^ (tm σ).e))))
          = ∑ n ∈ range N, ∑ m ∈ range N, ∑ l ∈ range M, ∑ h ∈ range M,
              cst 𝕜 (Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h)
                * ((f - cst 𝕜 (gv ℚ k i)) ^ n * (g - cst 𝕜 (gv ℚ k j)) ^ m * (T ^ l * S ^ h)) := by
      intro σ hσ
      rw [pat_pow_expand (gv ℚ k i) (tm σ).a f (hNa σ hσ),
        pat_pow_expand (gv ℚ k j) (tm σ).b g (hNb σ hσ),
        binTS_expand (tm σ).d (tm σ).e ((q : ℕ) : ℚ) T S (hMd σ hσ), mul_sum4]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ => ?_
      simp only [certTerm, map_mul, map_pow]
      ring
    rw [Finset.sum_congr rfl hexp, sum_swap4]
    refine RF.OrdGE.sum fun n _ => RF.OrdGE.sum fun m _ => RF.OrdGE.sum fun l _ =>
      RF.OrdGE.sum fun h _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    by_cases hn0 : n = 0
    · have hz : (∑ σ ∈ s, Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h) = 0 :=
        Finset.sum_eq_zero fun σ _ => by simp [certTerm, hn0, phi_zero hi]
      rw [hz, map_zero, zero_mul]
      exact Or.inl rfl
    by_cases hm0 : m = 0
    · have hz : (∑ σ ∈ s, Cc σ * certTerm k (gv ℚ k i) (gv ℚ k j) p q (tm σ) n m l h) = 0 :=
        Finset.sum_eq_zero fun σ _ => by simp [certTerm, hm0, phi_zero hj]
      rw [hz, map_zero, zero_mul]
      exact Or.inl rfl
    by_cases hlt : p * n + q * m + l + 2 * h < w
    · rw [hcert n m l h (by omega) (by omega) hlt, map_zero, zero_mul]
      exact Or.inl rfl
    · push_neg at hlt
      refine (ordGE_cst_mul _
        (((hx.pow n).mul (hy.pow m)).mul ((hT1.pow l).mul (hS2.pow h)))).mono ?_
      have hcast : (w : ℤ) ≤ (p : ℤ) * (n : ℤ) + (q : ℤ) * (m : ℤ) + (l : ℤ) + 2 * (h : ℤ) := by
        exact_mod_cast hlt
      linarith [hcast, mul_comm (n : ℤ) (p : ℤ), mul_comm (m : ℤ) (q : ℤ)]
  -- conclude
  have hUw : RF.OrdGE τ (-(w : ℤ)) (Uf k f ^ w) := by
    have h := (show RF.OrdGE τ (-1) (Uf k f) from Or.inr (le_of_eq hUord.symm)).pow w
    simpa using h
  have h0 : RF.OrdGE τ 0 (Jv k s tm Cc f g * (RatFunc.C ρ * RatFunc.C pp) ^ w) := by
    rw [hJ]
    simpa using hUw.mul hord
  have hKne : ((RatFunc.C ρ * RatFunc.C pp : RatFunc 𝕜)) ^ w ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (C_ne_zero' hρ0) (C_ne_zero' hpp0))
  have hKord : RF.ordAt τ ((RatFunc.C ρ * RatFunc.C pp : RatFunc 𝕜) ^ w) = 0 := by
    rw [RF.ordAt_pow, RF.ordAt_mul τ (C_ne_zero' hρ0) (C_ne_zero' hpp0),
      RF.ordAt_C τ hρ0, RF.ordAt_C τ hpp0]
    ring
  have hfin := ordGE_div_of_ordAt_zero h0 hKord hKne
  rwa [mul_div_assoc, div_self hKne, mul_one] at hfin

end JSP773.EqB
