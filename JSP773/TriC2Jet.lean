import JSP773.EqBRatFunc

/-!
# Appendix C (k = ℓ = 3): the jets of the logarithmic differential (plan_C §1.2, §1.4, §1.6)

Tasks **T1–T5** of plan_C §4.1, on top of the finished order calculus `JSP773.RF`
(`EqBRatFunc.lean`), which already provides T1 (`RF.deriv`), T2 (`RF.OrdGE`) and the order part of
T3 (`RF.ordInf`, `RF.InfGE`).  What is added here is the Appendix C objects themselves:

* `ell f = 2 f' / (f (f² − 1))`, the derivative of `log(1 − f^{-2})` (plan_C §1.2); no logarithm is
  needed, and `ell_eq_sum` gives the partial-fraction form `f'/(f−1) + f'/(f+1) − 2f'/f` used for
  the residue.
* `jet f i = ∂^{i−1}(ell f) / (i−1)!`, the jet `F_i` of plan_C §1.2.
* `Res f τ N` — "`ℓ_f` has residue `N` at `τ`", i.e. `ℓ_f − N/(t − τ)` is regular there.
  `res_of` computes `N = ord_τ(f−1) + ord_τ(f+1) − 2 ord_τ(f)` (plan_C §1.4), which is `r·p` at a
  marked point (`r = 1` outer, `r = −2` centre), and `0` at every other point, pole or not.
* `jet_at_mark` — **the local normal form** `x^i F_i ≡ N·(−1)^{i−1} (mod ord ≥ i)`, `x = t − τ`.
  This is the "two-sided" form of plan_C §1.4: no coordinate change, the error term stays.
* `jet_regular`, `jet_ordGE` — regularity off the marked points and the pole bound `ord ≥ −i`
  at a lone unmatched point (plan_C §1.5).
* `ell_infGE`, `jet_infGE` — the decay `ord_∞ ℓ_f = 2m+1`, `ord_∞ F_i ≥ 2m+i` at a pole of order
  `m` at infinity (plan_C §1.6); the *leading coefficient* is task T12 and is not treated here.
* `ell_ordGE_pole`, `jet_ordGE_pole` — the same count at a finite pole: `ord_τ F_i ≥ 2m − i`,
  the Laurent-case bound of plan_C §1.6, last bullet.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC2

open Polynomial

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

private lemma C_ne_zero' {c : 𝕜} (hc : c ≠ 0) : (RatFunc.C c : RatFunc 𝕜) ≠ 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from (RatFunc.algebraMap_C c).symm]
  exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.2 hc)

/-- Multiplying by a constant does not lower an order bound at a finite point. -/
private lemma ordGE_C_mul {τ : 𝕜} {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.OrdGE τ a x) :
    RF.OrdGE τ a (RatFunc.C c * x) := by
  simpa using (RF.OrdGE.C τ c).mul hx

/-- Multiplying by a constant does not lower an order bound at infinity. -/
private lemma infGE_C_mul {a : ℤ} {x : RatFunc 𝕜} (c : 𝕜) (hx : RF.InfGE a x) :
    RF.InfGE a (RatFunc.C c * x) := by
  have h0 : RF.InfGE 0 (RatFunc.C c : RatFunc 𝕜) := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (by simp)
    · refine Or.inr ?_
      rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
        (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
      simp
  simpa using h0.mul hx

private lemma C_two' : (2 : RatFunc 𝕜) = RatFunc.C 2 := by
  rw [show ((2 : 𝕜)) = ((2 : ℕ) : 𝕜) from by norm_num, map_natCast]
  norm_num

private lemma ordInf_C' (c : 𝕜) : RF.ordInf (RatFunc.C c : RatFunc 𝕜) = 0 := by
  rw [show (RatFunc.C c : RatFunc 𝕜) = RF.ofPoly (Polynomial.C c) from
    (RatFunc.algebraMap_C c).symm, RF.ordInf_ofPoly, Polynomial.natDegree_C]
  simp

private lemma ordGE_two {τ : 𝕜} : RF.OrdGE τ 0 (2 : RatFunc 𝕜) := by
  rw [C_two']; exact RF.OrdGE.C τ 2

/-- `ord_τ (t − τ)^i = i`. -/
private lemma ordGE_xpow (τ : 𝕜) (i : ℕ) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i : RatFunc 𝕜) := by
  have h : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (le_of_eq (RF.ordAt_X_sub_C τ).symm)
  simpa using h.pow i

/-- Iterating `∂` on a regular function keeps it regular. -/
private lemma ordGE_iter_deriv {τ : 𝕜} {e : RatFunc 𝕜} (he : RF.OrdGE τ 0 e) (j : ℕ) :
    RF.OrdGE τ 0 (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv_regular

/-- Iterating `∂` lowers an order bound by at most one each time. -/
private lemma ordGE_iter_deriv_drop {τ : 𝕜} {a : ℤ} {e : RatFunc 𝕜} (he : RF.OrdGE τ a e) (j : ℕ) :
    RF.OrdGE τ (a - j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.of_deriv
    refine this.mono ?_
    push_cast
    ring_nf
    omega

/-- Iterating `∂` raises an order bound at infinity by at least one each time. -/
private lemma infGE_iter_deriv {a : ℤ} {e : RatFunc 𝕜} (he : RF.InfGE a e) (j : ℕ) :
    RF.InfGE (a + j) (RF.deriv^[j] e) := by
  induction j with
  | zero => simpa using he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := ih.of_deriv
    refine this.mono ?_
    push_cast
    ring_nf
    omega

private lemma deriv_iter_add (a b : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (a + b) = RF.deriv^[j] a + RF.deriv^[j] b := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, RF.deriv_add]

private lemma deriv_iter_C_mul (c : 𝕜) (a : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (RatFunc.C c * a) = RatFunc.C c * RF.deriv^[j] a := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, RF.deriv_C_mul]

/-- The `j`-th derivative of `1/(t − τ)`. -/
private lemma deriv_iter_xinv (τ : 𝕜) (j : ℕ) :
    RF.deriv^[j] ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹)
      = RatFunc.C (((-1) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ (-(j : ℤ) - 1) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RF.deriv_C_mul, RF.deriv_zpow _ hx,
      RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero, mul_one]
    have hcast : ((-(k : ℤ) - 1 : ℤ) : RatFunc 𝕜)
        = RatFunc.C (((-(k : ℤ) - 1 : ℤ) : 𝕜)) := by
      rw [← map_intCast (RatFunc.C (K := 𝕜))]
    rw [hcast, show (-(k : ℤ) - 1 - 1 : ℤ) = (-((k : ℕ) + 1 : ℤ) - 1 : ℤ) from by push_cast; ring]
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast [Nat.factorial_succ]
    ring

/-! ## The logarithmic differential and its jets -/

/-- `ℓ_f = 2 f' / (f (f² − 1))`, the derivative of `log(1 − f^{-2})` (plan_C §1.2). -/
def ell (f : RatFunc 𝕜) : RatFunc 𝕜 := 2 * RF.deriv f / (f * (f ^ 2 - 1))

/-- The jet `F_i = ∂^{i−1}(ℓ_f)/(i−1)!` (plan_C §1.2).  Only `i ≥ 1` is ever used. -/
def jet (f : RatFunc 𝕜) (i : ℕ) : RatFunc 𝕜 :=
  RF.deriv^[i - 1] (ell f) * RatFunc.C ((((i - 1).factorial : ℕ) : 𝕜))⁻¹

/-- The partial-fraction form `ℓ_f = f'/(f−1) + f'/(f+1) − 2 f'/f`. -/
lemma ell_eq_sum {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    ell f = RF.deriv f / (f - 1) + RF.deriv f / (f + 1) - 2 * (RF.deriv f / f) := by
  have hw : f ^ 2 - 1 = (f - 1) * (f + 1) := by ring
  rw [ell, hw]
  field_simp
  ring

/-- `ℓ_f` has residue `N` at `τ`: the principal part is `N/(t − τ)`. -/
def Res (f : RatFunc 𝕜) (τ : 𝕜) (N : ℤ) : Prop :=
  RF.OrdGE τ 0 (ell f - RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.X - RatFunc.C τ)⁻¹)

/-- **The residue of `ℓ_f` at any finite point** (plan_C §1.4): it is
`ord(f−1) + ord(f+1) − 2 ord(f)`, hence `0` away from the marked points (poles included) and
`r·p` at a marked point. -/
theorem res_of (τ : 𝕜) {f : RatFunc 𝕜} (h0 : f ≠ 0) (h1 : f - 1 ≠ 0) (h2 : f + 1 ≠ 0) :
    Res f τ (RF.ordAt τ (f - 1) + RF.ordAt τ (f + 1) - 2 * RF.ordAt τ f) := by
  have e1 := RF.OrdGE.logDeriv τ h1
  have e2 := RF.OrdGE.logDeriv τ h2
  have e0 := RF.OrdGE.logDeriv τ h0
  have hd1 : RF.deriv (f - 1) = RF.deriv f := by rw [RF.deriv_sub, RF.deriv_one, sub_zero]
  have hd2 : RF.deriv (f + 1) = RF.deriv f := by rw [RF.deriv_add, RF.deriv_one, add_zero]
  rw [hd1] at e1
  rw [hd2] at e2
  set a := RF.ordAt τ (f - 1)
  set b := RF.ordAt τ (f + 1)
  set c := RF.ordAt τ f
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  have hC : RatFunc.C (((a + b - 2 * c : ℤ)) : 𝕜)
      = RatFunc.C ((a : ℤ) : 𝕜) + RatFunc.C ((b : ℤ) : 𝕜) - 2 * RatFunc.C ((c : ℤ) : 𝕜) := by
    rw [map_intCast (RatFunc.C (K := 𝕜)) (a + b - 2 * c), map_intCast (RatFunc.C (K := 𝕜)) a,
      map_intCast (RatFunc.C (K := 𝕜)) b, map_intCast (RatFunc.C (K := 𝕜)) c]
    push_cast
    ring
  have key : ell f - (RatFunc.C ((a : ℤ) : 𝕜) + RatFunc.C ((b : ℤ) : 𝕜)
        - 2 * RatFunc.C ((c : ℤ) : 𝕜)) * (RatFunc.X - RatFunc.C τ)⁻¹
      = (RF.deriv f / (f - 1) - RatFunc.C ((a : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))
        + (RF.deriv f / (f + 1) - RatFunc.C ((b : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))
        - 2 * (RF.deriv f / f - RatFunc.C ((c : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ)) := by
    rw [ell_eq_sum h0 h1 h2]
    field_simp
    ring
  rw [Res, hC, key]
  have h2' : RF.OrdGE τ 0
      (2 * (RF.deriv f / f - RatFunc.C ((c : ℤ) : 𝕜) / (RatFunc.X - RatFunc.C τ))) := by
    simpa using ordGE_two.mul e0
  exact (e1.add e2).sub h2'

/-- `ℓ_f` has at worst a simple pole wherever it has a residue. -/
theorem Res.ordGE_neg_one {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : Res f τ N) :
    RF.OrdGE τ (-1) (ell f) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero τ
  have hinv : RF.OrdGE τ (-1) ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹) :=
    Or.inr (by rw [RF.ordAt_inv, RF.ordAt_X_sub_C])
  have hstep := (h.mono (show (-1 : ℤ) ≤ 0 by norm_num)).add
    (ordGE_C_mul (((N : ℤ) : 𝕜)) hinv)
  simpa using hstep

/-- A point with residue `0` is a point where `ℓ_f` is regular. -/
theorem Res.ordGE_zero {f : RatFunc 𝕜} {τ : 𝕜} (h : Res f τ 0) : RF.OrdGE τ 0 (ell f) := by
  rw [Res] at h
  simpa using h

/-! ## The local normal form at a marked point (plan_C §1.4) -/

/-- **`x^i F_i ≡ N (−1)^{i−1}` modulo order `i`**, `x = t − τ`, at a point of residue `N`.
This is the two-sided local form of plan_C §1.4: with `N = r p` it says
`x^i F_i = r(p(−1)^{i−1} + S_i)` with `ord_τ S_i ≥ i`, without any change of coordinate. -/
theorem jet_at_mark {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : Res f τ N) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i * jet f i
      - RatFunc.C (((N * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x : RatFunc 𝕜 := RatFunc.X - RatFunc.C τ with hxdef
  have hx : x ≠ 0 := xs_ne_zero τ
  set e : RatFunc 𝕜 := ell f - RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ with hedef
  have he : RF.OrdGE τ 0 e := h
  have hsplit : ell f = RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ + e := by rw [hedef]; ring
  have hfac : ((j.factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  -- the jet splits into the principal part and a regular part
  have hjet : (x : RatFunc 𝕜) ^ (j + 1) * jet f (j + 1)
      = RatFunc.C (((N * (-1) ^ j : ℤ) : 𝕜))
        + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by
    rw [jet, Nat.add_sub_cancel, hsplit, deriv_iter_add, deriv_iter_C_mul, deriv_iter_xinv]
    have hzp : (x : RatFunc 𝕜) ^ (j + 1) * (x ^ (-(j : ℤ) - 1)) = 1 := by
      rw [← zpow_natCast x (j + 1), ← zpow_add₀ hx]
      norm_num
    have hcc : RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * RatFunc.C ((j.factorial : 𝕜))⁻¹ = RatFunc.C (((-1 : ℤ) ^ j : ℤ) : 𝕜) := by
      rw [← map_mul]
      congr 1
      push_cast
      field_simp
    calc (x : RatFunc 𝕜) ^ (j + 1)
            * ((RatFunc.C ((N : ℤ) : 𝕜) * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * x ^ (-(j : ℤ) - 1)) + RF.deriv^[j] e) * RatFunc.C ((j.factorial : 𝕜))⁻¹)
        = RatFunc.C ((N : ℤ) : 𝕜)
            * (RatFunc.C (((-1 : ℤ) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
              * RatFunc.C ((j.factorial : 𝕜))⁻¹)
            * ((x : RatFunc 𝕜) ^ (j + 1) * x ^ (-(j : ℤ) - 1))
          + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by ring
      _ = _ := by
          rw [hzp, hcc, mul_one, ← map_mul]
          congr 2
          push_cast
          ring
  rw [hjet, Nat.add_sub_cancel]
  have hreg : RF.OrdGE τ ((j : ℤ) + 1)
      ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹) := by
    have h1 : RF.OrdGE τ ((j : ℤ) + 1) ((x : RatFunc 𝕜) ^ (j + 1) * RF.deriv^[j] e) := by
      have := (ordGE_xpow τ (j + 1)).mul (ordGE_iter_deriv he j)
      simpa using this
    rw [mul_comm]
    exact (ordGE_C_mul _ h1).mono (le_refl _)
  have : ((j : ℕ) + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
  simpa using hreg

/-! ## Regularity and pole bounds (plan_C §1.5, §1.6) -/

/-- Off the marked points the jets are regular. -/
theorem jet_regular {f : RatFunc 𝕜} {τ : 𝕜} (h : RF.OrdGE τ 0 (ell f)) (i : ℕ) :
    RF.OrdGE τ 0 (jet f i) := by
  rw [jet]
  rw [mul_comm]
  exact ordGE_C_mul _ (ordGE_iter_deriv h (i - 1))

/-- At a lone unmatched point the jet `F_i` has a pole of order at most `i` (plan_C §1.5). -/
theorem jet_ordGE {f : RatFunc 𝕜} {τ : 𝕜} {a : ℤ} (h : RF.OrdGE τ a (ell f)) (i : ℕ) :
    RF.OrdGE τ (a - (i - 1 : ℕ)) (jet f i) := by
  rw [jet, mul_comm]
  exact ordGE_C_mul _ (ordGE_iter_deriv_drop h (i - 1))

/-! ## At a pole of order `m` (plan_C §1.6) -/

/-- At a finite pole of order `m`, `ℓ_f` vanishes to order `2m − 1`. -/
theorem ell_ordGE_pole {f : RatFunc 𝕜} {τ : 𝕜} {m : ℕ} (hm : 1 ≤ m)
    (hf : RF.ordAt τ f = -(m : ℤ)) : RF.OrdGE τ (2 * (m : ℤ) - 1) (ell f) := by
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hf
    have : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  have hsq : RF.ordAt τ (f ^ 2) = -(2 * (m : ℤ)) := by
    rw [RF.ordAt_pow, hf]; push_cast; ring
  have hone : RF.ordAt τ (-1 : RatFunc 𝕜) = 0 := by
    rw [RF.ordAt_neg]
    have h : (1 : RatFunc 𝕜) = RatFunc.C 1 := (map_one _).symm
    rw [h, RF.ordAt_C τ one_ne_zero]
  have hsqne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have honene : (-1 : RatFunc 𝕜) ≠ 0 := by norm_num
  have hs1 : f ^ 2 + (-1 : RatFunc 𝕜) ≠ 0 ∧ RF.ordAt τ (f ^ 2 + (-1)) = RF.ordAt τ (f ^ 2) :=
    RF.ordAt_add_eq_of_lt τ hsqne honene (by rw [hsq, hone]; omega)
  have hw : f ^ 2 - 1 = f ^ 2 + (-1 : RatFunc 𝕜) := by ring
  have hwne : f ^ 2 - 1 ≠ 0 := by rw [hw]; exact hs1.1
  have hword : RF.ordAt τ (f ^ 2 - 1) = -(2 * (m : ℤ)) := by rw [hw, hs1.2, hsq]
  have hdf := RF.ordAt_deriv τ hfne (by rw [hf]; omega)
  have hden : f * (f ^ 2 - 1) ≠ 0 := mul_ne_zero hfne hwne
  have hdenord : RF.ordAt τ (f * (f ^ 2 - 1)) = -(3 * (m : ℤ)) := by
    rw [RF.ordAt_mul τ hfne hwne, hf, hword]; ring
  have hnum : (2 : RatFunc 𝕜) * RF.deriv f ≠ 0 := by
    refine mul_ne_zero ?_ hdf.1
    norm_num
  have hnumord : RF.ordAt τ (2 * RF.deriv f) = -(m : ℤ) - 1 := by
    rw [C_two', RF.ordAt_mul τ (C_ne_zero' (by norm_num)) hdf.1, RF.ordAt_C τ (by norm_num),
      zero_add, hdf.2, hf]
  refine Or.inr ?_
  rw [ell, RF.ordAt_div τ hnum hden, hnumord, hdenord]
  omega

/-- At a finite pole of order `m` the jet `F_i` vanishes to order `2m − i` (plan_C §1.6,
the Laurent bound at the other pole). -/
theorem jet_ordGE_pole {f : RatFunc 𝕜} {τ : 𝕜} {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hf : RF.ordAt τ f = -(m : ℤ)) : RF.OrdGE τ (2 * (m : ℤ) - i) (jet f i) := by
  have := jet_ordGE (ell_ordGE_pole hm hf) i
  refine this.mono ?_
  have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    have : 1 ≤ i := hi
    push_cast [Nat.cast_sub this]
    ring
  omega

/-- At a pole of order `m` at infinity, `ℓ_f` vanishes to order `2m + 1`. -/
theorem ell_infGE {f : RatFunc 𝕜} {m : ℕ} (hm : 1 ≤ m) (hf : RF.ordInf f = -(m : ℤ)) :
    RF.InfGE (2 * (m : ℤ) + 1) (ell f) := by
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hf
    have : RF.ordInf (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordInf RatFunc.intDegree
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  have hsq : RF.ordInf (f ^ 2) = -(2 * (m : ℤ)) := by
    rw [RF.ordInf_pow, hf]; push_cast; ring
  have hone : RF.ordInf (-1 : RatFunc 𝕜) = 0 := by
    rw [RF.ordInf_neg]
    have h : (1 : RatFunc 𝕜) = RF.ofPoly 1 := (map_one _).symm
    rw [h, RF.ordInf_ofPoly]
    simp
  have hsqne : f ^ 2 ≠ 0 := pow_ne_zero 2 hfne
  have honene : (-1 : RatFunc 𝕜) ≠ 0 := by norm_num
  have hs1 : f ^ 2 + (-1 : RatFunc 𝕜) ≠ 0 ∧ RF.ordInf (f ^ 2 + (-1)) = RF.ordInf (f ^ 2) :=
    RF.ordInf_add_eq_of_lt hsqne honene (by rw [hsq, hone]; omega)
  have hw : f ^ 2 - 1 = f ^ 2 + (-1 : RatFunc 𝕜) := by ring
  have hwne : f ^ 2 - 1 ≠ 0 := by rw [hw]; exact hs1.1
  have hword : RF.ordInf (f ^ 2 - 1) = -(2 * (m : ℤ)) := by rw [hw, hs1.2, hsq]
  have hdf := RF.ordInf_deriv hfne (by rw [hf]; omega)
  have hden : f * (f ^ 2 - 1) ≠ 0 := mul_ne_zero hfne hwne
  have hdenord : RF.ordInf (f * (f ^ 2 - 1)) = -(3 * (m : ℤ)) := by
    rw [RF.ordInf_mul hfne hwne, hf, hword]; ring
  have hnum : (2 : RatFunc 𝕜) * RF.deriv f ≠ 0 := by
    refine mul_ne_zero ?_ hdf.1
    norm_num
  have hnumord : RF.ordInf (2 * RF.deriv f) = -(m : ℤ) + 1 := by
    rw [C_two', RF.ordInf_mul (C_ne_zero' (by norm_num)) hdf.1, ordInf_C', zero_add, hdf.2, hf]
  refine Or.inr ?_
  rw [ell, RF.ordInf_div hnum hden, hnumord, hdenord]
  omega

/-- At a pole of order `m` at infinity the jet `F_i` vanishes to order `2m + i` (plan_C §1.6). -/
theorem jet_infGE {f : RatFunc 𝕜} {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hf : RF.ordInf f = -(m : ℤ)) : RF.InfGE (2 * (m : ℤ) + i) (jet f i) := by
  have h := infGE_C_mul ((((i - 1).factorial : ℕ) : 𝕜))⁻¹
    (infGE_iter_deriv (ell_infGE hm hf) (i - 1))
  rw [jet, mul_comm (RF.deriv^[i - 1] (ell f))]
  refine h.mono ?_
  have : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub hi]
    ring
  omega

end JSP773.TriC2
