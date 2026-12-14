import JSP773.TriH4

/-!
# The general §5 format: (M) at a common marked point (the `hmark` half, step 5)

The general-format counterpart of `JSP773/TriC5Exp.lean`'s three steps and of
`JSP773.TriC7.ordGE_Jval_common_mark`:

1. `mark_jpolG` — `R_f^u R_g^v · aeval (jpol p q B_k) = x^w · B_k(F, G)`, because every factor
   `p ε_i + S_i` evaluates to `R_f⁻¹ x^i F_i` and `Σ D₁ + Σ D₂ = w`.
2. `aeval_wpolG_mark` — `u_f · aeval (wpolG …) = preG S f · f^{str·a}`, the signed binomial
   expansion `(ϖ + v)^{str·a}` of the general row factor.
3. `JvalG_mark_expand` — the two assembled over the rows and the jet list.

`ordGE_JvalG_common_mark` is the packaged conclusion: *at a point where both coordinates are
regular and both are marked, `J` is regular*, given the certificate's `marksOKG` replay.  It is
exactly the `hmark` hypothesis of `JSP773.TriE.exclusion_onePoleG` / `exclusion_twoPoleG`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC1 JSP773.TriC2 JSP773.TriC3 JSP773.TriD JSP773.TriE

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ## Private additions to the `RF` calculus (copies: the originals are `private`) -/

private lemma xs_ne_zero' (τ : 𝕜) : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc 𝕜) = RatFunc.C τ := by linear_combination h
  have h2 := congrArg RF.ordInf h1
  rw [show (RatFunc.X : RatFunc 𝕜) = RF.ofPoly Polynomial.X from (RatFunc.algebraMap_X).symm,
    show (RatFunc.C τ : RatFunc 𝕜) = RF.ofPoly (Polynomial.C τ) from (RatFunc.algebraMap_C τ).symm,
    RF.ordInf_ofPoly, RF.ordInf_ofPoly, Polynomial.natDegree_X, Polynomial.natDegree_C] at h2
  simp at h2

private lemma ordGE_xpow' (τ : 𝕜) (i : ℕ) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i : RatFunc 𝕜) := by
  have h : RF.OrdGE τ 1 (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) :=
    Or.inr (le_of_eq (RF.ordAt_X_sub_C τ).symm)
  simpa using h.pow i

private lemma deriv_iter_add' (a b : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (a + b) = RF.deriv^[j] a + RF.deriv^[j] b := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, RF.deriv_add]

private lemma deriv_iter_C_mul' (c : 𝕜) (a : RatFunc 𝕜) (j : ℕ) :
    RF.deriv^[j] (RatFunc.C c * a) = RatFunc.C c * RF.deriv^[j] a := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, RF.deriv_C_mul]

private lemma deriv_iter_xinv' (τ : 𝕜) (j : ℕ) :
    RF.deriv^[j] ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜)⁻¹)
      = RatFunc.C (((-1) ^ j * (j.factorial : ℤ) : ℤ) : 𝕜)
        * (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ (-(j : ℤ) - 1) := by
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := xs_ne_zero' τ
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply]
    norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, RF.deriv_C_mul, RF.deriv_zpow _ hx,
      RF.deriv_sub, RF.deriv_X, RF.deriv_C, sub_zero, mul_one]
    have hcast : ((-(k : ℤ) - 1 : ℤ) : RatFunc 𝕜) = RatFunc.C (((-(k : ℤ) - 1 : ℤ) : 𝕜)) := by
      rw [← map_intCast (RatFunc.C (K := 𝕜))]
    rw [hcast, show (-(k : ℤ) - 1 - 1 : ℤ) = (-((k : ℕ) + 1 : ℤ) - 1 : ℤ) from by push_cast; ring]
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast [Nat.factorial_succ]
    ring

/-! ## The local normal form of the general jets at a marked point -/

/-- **`x^i F_i ≡ N (−1)^{i−1}` modulo order `i`** for the general jets, at a point where `ℓ_f` has
residue `N`.  The general-format `JSP773.TriC2.jet_at_mark`: no change of coordinate, the error
term stays (the two-sided form). -/
theorem jetG_at_mark {S : SideG} {f : RatFunc 𝕜} {τ : 𝕜} {N : ℤ} (h : ResG S f τ N) {i : ℕ}
    (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i
      - RatFunc.C (((N * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  set x : RatFunc 𝕜 := RatFunc.X - RatFunc.C τ with hxdef
  have hx : x ≠ 0 := xs_ne_zero' τ
  set e : RatFunc 𝕜 := ellG S f - RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ with hedef
  have he : RF.OrdGE τ 0 e := h
  have hsplit : ellG S f = RatFunc.C ((N : ℤ) : 𝕜) * x⁻¹ + e := by rw [hedef]; ring
  have hfac : ((j.factorial : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hjet : (x : RatFunc 𝕜) ^ (j + 1) * jetG S f (j + 1)
      = RatFunc.C (((N * (-1) ^ j : ℤ) : 𝕜))
        + x ^ (j + 1) * RF.deriv^[j] e * RatFunc.C ((j.factorial : 𝕜))⁻¹ := by
    rw [jetG, Nat.add_sub_cancel, hsplit, deriv_iter_add', deriv_iter_C_mul', deriv_iter_xinv']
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
      have := (ordGE_xpow' τ (j + 1)).mul (ordGE_iterDeriv he j)
      simpa using this
    rw [mul_comm]
    exact (ordGE_C_mul _ h1).mono (le_refl _)
  simpa using hreg

/-! ## The values of the formal variables -/

/-- **The values of the formal variables at a common marked point** of the general format: the two
prefactor halves `ϖ_f = f − v_f`, `ϖ_g = g − v_g`, and the error terms
`S_i = R_f⁻¹ x^i F_i − p(−1)^{i−1}`.  `JSP773.TriC2.markVal` is the two-level analogue, with
`R_f⁻¹` replaced by `JSP773.TriC2.markRInv`. -/
def markValG (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    Var → RatFunc 𝕜
  | Var.wf => f - ((lf.1 : Int) : RatFunc 𝕜)
  | Var.wg => g - ((lg.1 : Int) : RatFunc 𝕜)
  | Var.S i => RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
      * ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i)
      - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
  | Var.T i => RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
      * ((RatFunc.X - RatFunc.C τ) ^ i * jetG T g i)
      - RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))

/-- **The hypothesis `hS` of `ordGE_JvalG_mark`**: at a marked point of residue `R_f·p` the error
term vanishes to order `i`. -/
lemma markValG_S_ordGE (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hR : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hres : ResG S f τ (lf.2.1 * (p : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markValG S T lf lg f g τ p q (Var.S i)) := by
  have hc : RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
        * RatFunc.C (((lf.2.1 * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  have hval : markValG S T lf lg f g τ p q (Var.S i)
      = RatFunc.C ((((lf.2.1 : Int) : 𝕜))⁻¹)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jetG S f i
          - RatFunc.C (((lf.2.1 * (p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markValG, mul_sub, hc]
  rw [hval]
  exact ordGE_C_mul _ (jetG_at_mark hres hi)

/-- **The hypothesis `hT`**, on the `g` side. -/
lemma markValG_T_ordGE (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hR : ((lg.2.1 : Int) : 𝕜) ≠ 0) (hres : ResG T g τ (lg.2.1 * (q : ℤ))) {i : ℕ} (hi : 1 ≤ i) :
    RF.OrdGE τ (i : ℤ) (markValG S T lf lg f g τ p q (Var.T i)) := by
  have hc : RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
        * RatFunc.C (((lg.2.1 * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))
      = RatFunc.C ((((q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp
  have hval : markValG S T lf lg f g τ p q (Var.T i)
      = RatFunc.C ((((lg.2.1 : Int) : 𝕜))⁻¹)
        * ((RatFunc.X - RatFunc.C τ) ^ i * jetG T g i
          - RatFunc.C (((lg.2.1 * (q : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) := by
    rw [markValG, mul_sub, hc]
  rw [hval]
  exact ordGE_C_mul _ (jetG_at_mark hres hi)

/-! ## Generic list and algebra helpers (copies: the originals are `private`) -/

private lemma aeval_listSum' (val : Var → RatFunc 𝕜) :
    ∀ L : List Pol, MvPolynomial.aeval val L.sum
      = (L.map (fun P => MvPolynomial.aeval val P)).sum
  | [] => by simp
  | P :: L => by
    rw [List.sum_cons, map_add, aeval_listSum' val L, List.map_cons, List.sum_cons]

private lemma listSum_mul_congr' {α : Type*} {a b : RatFunc 𝕜} (φ ψ : α → RatFunc 𝕜) :
    ∀ (l : List α), (∀ x ∈ l, a * φ x = b * ψ x) →
      a * (l.map φ).sum = b * (l.map ψ).sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, mul_add,
      h x (by simp), listSum_mul_congr' φ ψ l fun y hy => h y (by simp [hy])]

private lemma cancel_two' (LF LG CF CG z xc xd Pc Pd : RatFunc 𝕜)
    (hF : LF * CF = 1) (hG : LG * CG = 1) :
    LF * LG * (z * (CF * xc * Pc) * (CG * xd * Pd)) = xc * xd * (z * Pc * Pd) := by
  linear_combination (LG * CG * (z * xc * xd * Pc * Pd)) * hF + (z * xc * xd * Pc * Pd) * hG

private lemma mul_rearrange' (uF uG WF WG z XF XG : RatFunc 𝕜)
    (hF : uF * WF = XF) (hG : uG * WG = XG) :
    uF * uG * (z * WF * WG) = XF * XG * z := by
  linear_combination (uG * WG * z) * hF + XF * z * hG

private lemma mul_rearrange3' (A B L aR aJ PR XJ : RatFunc 𝕜)
    (h1 : A * B * aR = PR) (h2 : L * aJ = XJ) :
    A * B * (L * (aR * aJ)) = XJ * PR := by
  linear_combination (L * aJ) * h1 + PR * h2

private lemma eps_eq' {i : ℕ} (hi : 1 ≤ i) : eps i = (-1 : ℤ) ^ (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.even_or_odd j with hj | hj
  · have h2 : (j + 1) % 2 = 1 := by have := Nat.even_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_neg (by simp [h2])]
  · have h2 : (j + 1) % 2 = 0 := by have := Nat.odd_iff.1 hj; omega
    rw [eps, hj.neg_one_pow, if_pos (by simp [h2])]

private lemma aeval_prodL_mark' (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) (F : ℕ → RatFunc 𝕜)
    (ρ : 𝕜) (τ : 𝕜) (p : ℕ)
    (hval : ∀ i, 1 ≤ i → val (ctor i)
      = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i)
        - RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜))) :
    ∀ (l : List ℕ), (∀ i ∈ l, 1 ≤ i) →
      MvPolynomial.aeval val (prodL ctor (p : ℤ) l)
        = RatFunc.C ρ ^ l.length * (RatFunc.X - RatFunc.C τ) ^ l.sum * (l.map F).prod
  | [], _ => by
    rw [prodL, List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, map_one]
    ring
  | i :: l, hl => by
    have hi : 1 ≤ i := hl i (by simp)
    have ih := aeval_prodL_mark' val ctor F ρ τ p hval l fun j hj => hl j (by simp [hj])
    have hcast : (algebraMap ℤ (RatFunc 𝕜)) ((p : ℤ) * eps i)
        = RatFunc.C ((((p : ℤ) * (-1) ^ (i - 1) : ℤ) : 𝕜)) := by
      rw [eps_eq' hi, eq_intCast, ← map_intCast (RatFunc.C (K := 𝕜))]
    have hfac : MvPolynomial.aeval val (facL ctor (p : ℤ) i)
        = RatFunc.C ρ * ((RatFunc.X - RatFunc.C τ) ^ i * F i) := by
      rw [facL, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hcast, hval i hi]
      ring
    rw [prodL, map_mul, hfac, ih, List.length_cons, List.sum_cons, List.map_cons, List.prod_cons,
      pow_succ, pow_add]
    ring

/-- `R^u · (R⁻¹)^u = 1`. -/
private lemma mark_lev_invG {R : ℤ} (hR : ((R : ℤ) : 𝕜) ≠ 0) (u : ℕ) :
    (((R ^ u : ℤ) : ℤ) : RatFunc 𝕜) * RatFunc.C ((((R : ℤ) : 𝕜))⁻¹) ^ u = 1 := by
  rw [← map_intCast (RatFunc.C (K := 𝕜)), ← map_pow, ← map_mul]
  refine Eq.trans (congrArg RatFunc.C ?_) (map_one _)
  push_cast
  rw [← mul_pow, mul_inv_cancel₀ hR, one_pow]

/-! ## Step 1: the jet factor -/

/-- **Step 1**, for one `B_k`: the residue powers `R_f^u R_g^v` turn the formal expansion of `B_k`
in the error terms into `x^w · B_k(F, G)`. -/
lemma mark_jpolG (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (f g : RatFunc 𝕜) (τ : 𝕜)
    (p q : ℕ) (hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0)
    {j : Jet} (hj : jetOK c j = true) :
    ((lf.2.1 ^ j.u * lg.2.1 ^ j.v : ℤ) : RatFunc 𝕜)
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (jpol p q j)
      = (RatFunc.X - RatFunc.C τ) ^ c.w * jetSumG S T f g j := by
  rw [jpol, aeval_listSum', List.map_map, jetSumG]
  refine listSum_mul_congr' _ _ j.ms fun m hm => ?_
  obtain ⟨hcu, hdv, hw, hc1, hd1⟩ := monoOK_spec' (monoOK_of_mem' hj hm)
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast,
    aeval_prodL_mark' (markValG S T lf lg f g τ p q) Var.S (jetG S f)
      ((((lf.2.1 : Int) : 𝕜))⁻¹) τ p (fun i _ => rfl) m.c (fun i hi => (hc1 i hi).1),
    aeval_prodL_mark' (markValG S T lf lg f g τ p q) Var.T (jetG T g)
      ((((lg.2.1 : Int) : 𝕜))⁻¹) τ q (fun i _ => rfl) m.d (fun i hi => (hd1 i hi).1),
    jetMonoG, hcu, hdv, ← hw, pow_add, Int.cast_mul]
  exact cancel_two' _ _ _ _ _ _ _ _ _ (mark_lev_invG hRf j.u) (mark_lev_invG hRg j.v)

/-! ## Step 2: the function factor -/

/-- **Step 2**: the general function-factor polynomial evaluates to `ϖ^e · h^{str·a}` — the signed
binomial expansion `(ϖ + v)^{str·a}`. -/
lemma aeval_wpolG_mark (lev : Int × Int × ℕ) (str bnd a : ℕ) (v : Var)
    (val : Var → RatFunc 𝕜) (h : RatFunc 𝕜) (hv : val v = h - ((lev.1 : Int) : RatFunc 𝕜))
    (hb : lev.2.2 + str * a ≤ bnd) :
    MvPolynomial.aeval val (wpolG lev str bnd a v)
      = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2 * h ^ (str * a) := by
  have hsum : MvPolynomial.aeval val (wpolG lev str bnd a v)
      = ∑ Z ∈ Finset.range (bnd + 1),
          ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    rw [wpolG, map_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X, eq_intCast]
  have hstep1 : ∑ Z ∈ Finset.range (bnd + 1),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
      = ∑ Z ∈ Finset.range (lev.2.2 + (str * a + 1)),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z := by
    have hsub : Finset.range (lev.2.2 + (str * a + 1)) ⊆ Finset.range (bnd + 1) :=
      Finset.range_subset.2 fun x hx => Finset.mem_range.2 (by omega)
    refine (Finset.sum_subset hsub ?_).symm
    intro Z hZ hZ'
    have h1 : Z < bnd + 1 := Finset.mem_range.1 hZ
    have h2 : ¬ (Z < lev.2.2 + (str * a + 1)) := fun hc => hZ' (Finset.mem_range.2 hc)
    rw [facIG_eq_zero_of_gt (lev := lev) (str := str) (a := a) (bnd := lev.2.2 + str * a)
      (le_refl _) (by omega)]
    simp
  have hstep2 : ∑ Z ∈ Finset.range (lev.2.2 + (str * a + 1)),
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z
      = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2 * h ^ (str * a) := by
    rw [Finset.sum_range_add]
    have hz1 : ∑ Z ∈ Finset.range lev.2.2,
        ((facIG lev str Z a : ℤ) : RatFunc 𝕜) * val v ^ Z = 0 := by
      refine Finset.sum_eq_zero fun Z hZ => ?_
      rw [Finset.mem_range] at hZ
      rw [facIG, if_pos hZ]
      simp
    rw [hz1, zero_add]
    have hterm : ∀ i ∈ Finset.range (str * a + 1),
        ((facIG lev str (lev.2.2 + i) a : ℤ) : RatFunc 𝕜) * val v ^ (lev.2.2 + i)
          = (h - ((lev.1 : Int) : RatFunc 𝕜)) ^ lev.2.2
            * ((h - ((lev.1 : Int) : RatFunc 𝕜)) ^ i
              * ((lev.1 : Int) : RatFunc 𝕜) ^ (str * a - i)
              * ((Nat.choose (str * a) i : ℕ) : RatFunc 𝕜)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [facIG, if_neg (by omega), Nat.add_sub_cancel_left, binom_eq_choose, hv, pow_add]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [show h = (h - ((lev.1 : Int) : RatFunc 𝕜)) + ((lev.1 : Int) : RatFunc 𝕜) from by ring,
      add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, hstep1, hstep2]

/-! ## Step 3: the assembly -/

/-- **Step 3**, the rows of one `k` with their function factors expanded. -/
lemma mark_rpolG (c : Cert) (S T : SideG) {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs)
    (hlg : lg ∈ T.levs) (bnd k : ℕ) (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ)
    (hb : ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd) :
    preRest S lf f * preRest T lg g
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (rpolG c S T lf lg bnd k)
      = preG S f * preG T g * rowSumG S T f g (c.rows.getD k []) := by
  rw [rpolG, aeval_listSum', List.map_map, rowSumG]
  refine listSum_mul_congr' _ _ (c.rows.getD k []) fun r hr => ?_
  have hA : preRest S lf f
      * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (wpolG lf S.str bnd r.a Var.wf)
      = preG S f * f ^ (S.str * r.a) := by
    rw [aeval_wpolG_mark lf S.str bnd r.a Var.wf (markValG S T lf lg f g τ p q) f rfl (hb r hr).1,
      preG_split hlf]
    ring
  have hB : preRest T lg g
      * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (wpolG lg T.str bnd r.b Var.wg)
      = preG T g * g ^ (T.str * r.b) := by
    rw [aeval_wpolG_mark lg T.str bnd r.b Var.wg (markValG S T lf lg f g τ p q) g rfl (hb r hr).2,
      preG_split hlg]
    ring
  simp only [Function.comp_apply]
  rw [map_mul, map_mul, MvPolynomial.aeval_C, eq_intCast, mul_rearrange' _ _ _ _ _ _ _ hA hB]
  ring

/-- **The local expansion identity at a common marked point** of the general format: the hypothesis
`hexp` of `ordGE_JvalG_mark`. -/
theorem JvalG_mark_expand (c : Cert) (S T : SideG) {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs)
    (hlg : lg ∈ T.levs) (bnd : ℕ) (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    (hRf : ((lf.2.1 : Int) : 𝕜) ≠ 0) (hRg : ((lg.2.1 : Int) : 𝕜) ≠ 0)
    (f g : RatFunc 𝕜) (τ : 𝕜) (p q : ℕ) :
    (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = preRest S lf f * preRest T lg g
        * MvPolynomial.aeval (markValG S T lf lg f g τ p q) (PiG c S T lf lg bnd p q) := by
  have hL : (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = ∑ k ∈ Finset.range c.jets.length,
        ((RatFunc.X - RatFunc.C τ) ^ c.w * (preG S f * preG T g))
          * (rowSumG S T f g (c.rows.getD k []) * jetSumG S T f g (c.jets.getD k ⟨0, 0, []⟩)) := by
    rw [JvalG, ← mul_assoc, Finset.mul_sum]
  rw [hL, PiG, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : jetOK c (c.jets.getD k ⟨0, 0, []⟩) = true := jetOK_getD' hjets k
  refine Eq.symm ?_
  rw [map_mul (MvPolynomial.aeval (markValG S T lf lg f g τ p q)),
    map_mul (MvPolynomial.aeval (markValG S T lf lg f g τ p q)), MvPolynomial.aeval_C,
    eq_intCast, mul_rearrange3' _ _ _ _ _ _ _
      (mark_rpolG c S T hlf hlg bnd k f g τ p q (hb k))
      (mark_jpolG c S T lf lg f g τ p q hRf hRg hjk)]
  ring

/-! ## The bound check, unpacked -/

theorem bndOK_spec {c : Cert} {S T : SideG} {bnd : ℕ} (h : bndOK c S T bnd = true)
    {lf lg : Int × Int × ℕ} (hlf : lf ∈ S.levs) (hlg : lg ∈ T.levs) (k : ℕ) :
    ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd := by
  rw [bndOK] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro r hr
  rcases getD_mem_or_eq c.rows k ([] : List Row) with hm | hm
  · exact ⟨by simpa using h.1 lf hlf _ hm r hr, by simpa using h.2 lg hlg _ hm r hr⟩
  · rw [hm] at hr
    exact absurd hr (by simp)

/-! ## (M) at a common marked point -/

/-- **(M) at a common marked point of the general format, with the caller side discharged.**
This is exactly the `hmark` hypothesis of `JSP773.TriE.exclusion_onePoleG` and
`exclusion_twoPoleG`: *at a point where both coordinates are regular and both are marked, the
general-format differential `J` is regular*.  The general-format
`JSP773.TriC7.ordGE_Jval_common_mark`. -/
theorem ordGE_JvalG_common_mark (c : Cert) (S T : SideG)
    (hG : certWFG c = true) (hWX : certWFX c = true)
    (hS : sideOK S = true) (hT : sideOK T = true)
    (hSM : sideMarkOK S = true) (hTM : sideMarkOK T = true)
    (bnd : ℕ) (hbnd : bndOK c S T bnd = true)
    (Ltab : List (List Ent)) (hL : Ltab = expandAll true c.shF c.shG (capMax c) c.jets)
    (hblk : marksOKG c S T Ltab = true)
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
      marksG_sound c S T Ltab hG hWX hS hT hL hblk hlf hlg Xf Yg p q D₁ D₂ hp hq hlt)

#print axioms jetG_at_mark
#print axioms JvalG_mark_expand
#print axioms ordGE_JvalG_common_mark

end JSP773.TriH

end

#check JSP773.TriH.ordGE_JvalG_common_mark
#print axioms JSP773.TriH.ordGE_JvalG_common_mark
