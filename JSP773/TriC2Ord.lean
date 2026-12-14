import JSP773.TriC2Val
import JSP773.TriC2Exp

/-!
# Appendix C (k = ℓ = 3): from vanishing low-weight coefficients to an order bound (task T9)

The last step of plan_C §1.4 reads: *every term of the expansion has order at least
`pX + qY + ΣD₁ + ΣD₂`, and the certificate kills the terms of weight `< w`, so
`ord_τ (x^w J) ≥ w`.*

`ordGE_aeval` is exactly that statement, for an arbitrary polynomial `P : Pol` evaluated at values
with the expected orders:

* `ϖ_f` vanishes to order `p` (the local multiplicity of `f`), `ϖ_g` to order `q`;
* the error term `S_i` of `x^i F_i = r(p(−1)^{i−1} + S_i)` vanishes to order `i`
  (`JSP773.TriC2.jet_at_mark`);
* every monomial of `P` is a `key` whose labels lie in `[1, N)` — that is what the `Avoids`
  hypotheses say, and `JSP773.TriC2.eq_key` turns it into the reconstruction;
* the coefficient of every `key` of weight `< w` vanishes — for `P = Pi c centF centG p q` this is
  `JSP773.TriC2.coeff_Pi` combined with `JSP773.TriC1.marks_sound`.

Together with `coeff_Pi` this leaves exactly one thing to prove for the marked-point regularity
(M): the algebraic identity `x^w · J = unit · MvPolynomial.aeval val (Pi c centF centG p q)` at a common marked
point, i.e. plan_C §1.4 steps 1–3 read in `RatFunc`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC2

open Polynomial MvPolynomial JSP773.TriC0

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private lemma sum_map_cast : ∀ l : List ℕ, (l.map (fun (i : ℕ) => (i : ℤ))).sum = (l.sum : ℤ)
  | [] => by simp
  | i :: l => by
    have ih := sum_map_cast l
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

/-- A label occurring in `labsOf` has a nonzero exponent. -/
lemma ne_zero_of_mem_labsOf {ctor : ℕ → Var} {mm : Var →₀ ℕ} {N i : ℕ}
    (hi : i ∈ labsOf ctor mm N) : mm (ctor i) ≠ 0 := by
  rw [labsOf, List.mem_flatMap] at hi
  obtain ⟨j, -, hji⟩ := hi
  rw [List.mem_replicate] at hji
  obtain ⟨hne, rfl⟩ := hji
  exact hne

/-- Evaluating a product of variables. -/
lemma aeval_prod_X (val : Var → RatFunc 𝕜) (ctor : ℕ → Var) : ∀ D : List ℕ,
    MvPolynomial.aeval val ((D.map fun i => (X (ctor i) : Pol)).prod) = (D.map fun i => val (ctor i)).prod
  | [] => by simp
  | i :: D => by
    rw [List.map_cons, List.prod_cons, map_mul, MvPolynomial.aeval_X,
      aeval_prod_X val ctor D, List.map_cons, List.prod_cons]

/-- **The order bound of plan_C §1.4, step 5.**  If every variable vanishes to its weight and
every coefficient of weight `< w` vanishes, the evaluated polynomial vanishes to order `w`. -/
theorem ordGE_aeval (P : Pol) (val : Var → RatFunc 𝕜) (τ : 𝕜) (p q w N : ℕ)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hS0 : Avoids (Var.S 0) P) (hT0 : Avoids (Var.T 0) P)
    (hSN : ∀ i, N ≤ i → Avoids (Var.S i) P) (hTN : ∀ i, N ≤ i → Avoids (Var.T i) P)
    (hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < w → P.coeff (key Xf Yg D₁ D₂) = 0) :
    RF.OrdGE τ (w : ℤ) (MvPolynomial.aeval val P) := by
  have hP : MvPolynomial.aeval val P = ∑ mm ∈ P.support, MvPolynomial.aeval val (monomial mm (P.coeff mm)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hP]
  refine RF.OrdGE.sum fun mm hmm => ?_
  have hne : P.coeff mm ≠ 0 := by
    rw [MvPolynomial.mem_support_iff] at hmm
    exact hmm
  -- the exponent vector is a `key` with labels in `[1, N)`
  have hSz : ∀ i, N ≤ i → mm (Var.S i) = 0 := by
    intro i hi
    by_contra hc
    exact hne (hSN i hi mm hc)
  have hTz : ∀ i, N ≤ i → mm (Var.T i) = 0 := by
    intro i hi
    by_contra hc
    exact hne (hTN i hi mm hc)
  set D₁ := labsOf Var.S mm N with hD₁
  set D₂ := labsOf Var.T mm N with hD₂
  have hkey : mm = key (mm Var.wf) (mm Var.wg) D₁ D₂ := eq_key mm N hSz hTz
  have hlab₁ : ∀ i ∈ D₁, 1 ≤ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hS0 mm (ne_zero_of_mem_labsOf hi)) hne
    · exact h
  have hlab₂ : ∀ i ∈ D₂, 1 ≤ i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (hT0 mm (ne_zero_of_mem_labsOf hi)) hne
    · exact h
  -- the monomial is a product of powers; bound each factor
  have hval : MvPolynomial.aeval val (monomial mm (P.coeff mm))
      = ((P.coeff mm : ℤ) : RatFunc 𝕜) * val Var.wf ^ (mm Var.wf) * val Var.wg ^ (mm Var.wg)
        * (D₁.map fun i => val (Var.S i)).prod * (D₂.map fun i => val (Var.T i)).prod := by
    conv_lhs => rw [hkey]
    rw [monomial_key, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      aeval_prod_X, aeval_prod_X, MvPolynomial.aeval_C, eq_intCast]
    rw [← hkey]
  rw [hval]
  have h1 : RF.OrdGE τ ((D₁.map (fun (i : ℕ) => (i : ℤ))).sum)
      ((D₁.map fun i => val (Var.S i)).prod) :=
    ordGE_listProd' _ _ D₁ fun i hi => hS i (hlab₁ i hi)
  have h2 : RF.OrdGE τ ((D₂.map (fun (i : ℕ) => (i : ℤ))).sum)
      ((D₂.map fun i => val (Var.T i)).prod) :=
    ordGE_listProd' _ _ D₂ fun i hi => hT i (hlab₂ i hi)
  rw [sum_map_cast] at h1 h2
  have hbig := ((((ordGE_intCast τ (P.coeff mm)).mul (hwf.pow (mm Var.wf))).mul
    (hwg.pow (mm Var.wg))).mul h1).mul h2
  refine hbig.mono ?_
  have hge : ¬ (p * (mm Var.wf) + q * (mm Var.wg) + D₁.sum + D₂.sum < w) := by
    intro hlt
    exact hne (by rw [hkey]; exact hcoef _ _ _ _ hlt)
  have hge' : (w : ℤ) ≤ (p : ℤ) * ((mm Var.wf : ℕ) : ℤ) + (q : ℤ) * ((mm Var.wg : ℕ) : ℤ)
      + ((D₁.sum : ℕ) : ℤ) + ((D₂.sum : ℕ) : ℤ) := by
    have hnat : w ≤ p * (mm Var.wf) + q * (mm Var.wg) + D₁.sum + D₂.sum := Nat.le_of_not_lt hge
    exact_mod_cast hnat
  push_cast at hge' ⊢
  linarith

/-! ## The marked-point regularity, modulo the local expansion -/

private lemma avoids_prodL_mem {v : Var} {ctor : ℕ → Var} {a : ℤ} : ∀ (l : List ℕ),
    (∀ i ∈ l, ctor i ≠ v) → Avoids v (prodL ctor a l)
  | [], _ => avoids_one v
  | i :: l, h => by
    rw [prodL, facL]
    exact avoids_mul (avoids_add (avoids_C v _) (avoids_X (h i (by simp))))
      (avoids_prodL_mem l fun j hj => h j (by simp [hj]))

private lemma avoids_jpol_S {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.S i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, hc1, -⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' hi' hc
    have hii : i' = i := injective_S hc
    subst hii
    obtain ⟨h1, h2⟩ := hc1 i' hi'
    omega
  · intro i' _ hc
    exact absurd hc (by simp)

private lemma avoids_jpol_T {c : Cert} {i : ℕ} (hi : i = 0 ∨ c.o < i) {j : Jet}
    (hj : jetOK c j = true) (p q : ℕ) : Avoids (Var.T i) (jpol p q j) := by
  refine avoids_listSum fun P hP => ?_
  rw [List.mem_map] at hP
  obtain ⟨mm, hmm, rfl⟩ := hP
  obtain ⟨-, -, -, -, hd1⟩ := monoOK_spec (monoOK_of_mem hj hmm)
  refine avoids_mul (avoids_mul (avoids_C _ _) (avoids_prodL_mem mm.c ?_))
    (avoids_prodL_mem mm.d ?_)
  · intro i' _ hc
    exact absurd hc (by simp)
  · intro i' hi' hc
    have hii : i' = i := injective_T hc
    subst hii
    obtain ⟨h1, h2⟩ := hd1 i' hi'
    omega

/-- The formal expansion uses only the error terms `S_i`, `T_i` with `1 ≤ i ≤ o`. -/
lemma avoids_Pi_S (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ}
    (hi : i = 0 ∨ c.o < i) (centF centG : Bool) (p q : ℕ) :
    Avoids (Var.S i) (Pi c centF centG p q) := by
  rw [Pi]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpol ⟨by simp, by simp⟩ c centF centG k
  · exact avoids_jpol_S hi (jetOK_getD hjets k) p q

lemma avoids_Pi_T (c : Cert) (hjets : ∀ j ∈ c.jets, jetOK c j = true) {i : ℕ}
    (hi : i = 0 ∨ c.o < i) (centF centG : Bool) (p q : ℕ) :
    Avoids (Var.T i) (Pi c centF centG p q) := by
  rw [Pi]
  refine avoids_sum fun k _ => avoids_mul (avoids_C _ _) (avoids_mul ?_ ?_)
  · exact avoids_rpol ⟨by simp, by simp⟩ c centF centG k
  · exact avoids_jpol_T hi (jetOK_getD hjets k) p q

/-- The row factor vanishes at level `0`: `X = A + i ≥ 1` at an outer level and `X = s + 2a ≥ 1`
at the centre level, so the certificate never has to check `X = 0` (plan_C §1.4 step 2). -/
lemma facI_zero {center : Bool} {sBase aBase a : ℕ} (hs : 1 ≤ sBase) (hA : 1 ≤ aBase) :
    facI center sBase aBase 0 a = 0 := by
  rw [facI]
  split
  · rw [if_neg (show ¬((sBase + 2 * a == 0) = true) by simp; omega)]
  · rw [if_pos (show 0 < aBase by omega)]

/-- At level `X = 0` the certificate quantity vanishes for free. -/
lemma specCoef_eq_zero_of_Xzero (c : Cert) (hs : 1 ≤ c.s) (hA : 1 ≤ c.A) (centF centG : Bool)
    (Yg p q : ℕ) (D₁ D₂ : List ℕ) : specCoef c centF centG 0 Yg p q D₁ D₂ = 0 := by
  have hrow : ∀ k, rowAgg c centF centG 0 Yg k = 0 := by
    intro k
    rw [rowAgg_eq]
    have hz : ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
        * facI centF c.s c.A 0 r.a * facI centG c.t0 c.B Yg r.b).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      rw [facI_zero hs hA]
      ring
    rw [hz]
    ring
  rw [specCoef, foldl_add_sum, zero_add]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [hrow k]
  ring

/-- At level `Y = 0` the certificate quantity vanishes for free. -/
lemma specCoef_eq_zero_of_Yzero (c : Cert) (ht : 1 ≤ c.t0) (hB : 1 ≤ c.B) (centF centG : Bool)
    (Xf p q : ℕ) (D₁ D₂ : List ℕ) : specCoef c centF centG Xf 0 p q D₁ D₂ = 0 := by
  have hrow : ∀ k, rowAgg c centF centG Xf 0 k = 0 := by
    intro k
    rw [rowAgg_eq]
    have hz : ((c.rows.getD k []).map fun r => ((r.cp : ℤ) - r.cn)
        * facI centF c.s c.A Xf r.a * facI centG c.t0 c.B 0 r.b).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨r, -, rfl⟩ := hx
      rw [facI_zero ht hB]
      ring
    rw [hz]
    ring
  rw [specCoef, foldl_add_sum, zero_add]
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [hrow k]
  ring

/-- **(M), modulo the local expansion identity.**  `hexp` is plan_C §1.4 steps 1–3 read in
`RatFunc` — the one remaining leaf of task T7 — and `hmarks` is what
`JSP773.TriC1.marks_sound` delivers once the certificate replay (task T15) is in place.  The
levels `X, Y = 0` are discharged here, so `hmarks` is only needed where `blocksOf` provides it
(`1 ≤ X`, `1 ≤ Y`). -/
theorem ordGE_Jval_mark (c : Cert) (hc : certOK c = true) (centF centG : Bool)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ} (val : Var → RatFunc 𝕜) (uf ug : RatFunc 𝕜)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hufne : uf ≠ 0) (hugne : ug ≠ 0)
    (huf : RF.ordAt τ uf = 0) (hug : RF.ordAt τ ug = 0)
    (hexp : (RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g
      = uf * ug * MvPolynomial.aeval val (Pi c centF centG p q))
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ), 1 ≤ Xf → 1 ≤ Yg →
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoef c centF centG Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (Jval c f g) := by
  obtain ⟨hs, ht0, hA, hB, ho, hw3, hlen, hjets, hrows⟩ := certOK_spec hc
  have hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w →
      (Pi c centF centG p q).coeff (key Xf Yg D₁ D₂) = 0 := by
    intro Xf Yg D₁ D₂ hlt
    refine Eq.trans (coeff_Pi c hjets hrows centF centG p q Xf Yg D₁ D₂) ?_
    rcases Nat.eq_zero_or_pos Xf with rfl | hX
    · exact specCoef_eq_zero_of_Xzero c hs hA centF centG Yg p q D₁ D₂
    rcases Nat.eq_zero_or_pos Yg with rfl | hY
    · exact specCoef_eq_zero_of_Yzero c ht0 hB centF centG Xf p q D₁ D₂
    exact hmarks Xf Yg D₁ D₂ hX hY hlt
  have hord := ordGE_aeval (Pi c centF centG p q) val τ p q c.w (c.o + 1) hwf hwg hS hT
    (avoids_Pi_S c hjets (Or.inl rfl) centF centG p q)
    (avoids_Pi_T c hjets (Or.inl rfl) centF centG p q)
    (fun i hi => avoids_Pi_S c hjets (Or.inr (by omega)) centF centG p q)
    (fun i hi => avoids_Pi_T c hjets (Or.inr (by omega)) centF centG p q) hcoef
  -- transfer the bound along the expansion identity
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
    intro h
    have h1 := RF.ordAt_X_sub_C (F := 𝕜) τ
    rw [h] at h1
    have h0 : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  rcases eq_or_ne (Jval c f g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hxw : ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ c.w) ≠ 0 := pow_ne_zero _ hx
  have hA0 : MvPolynomial.aeval val (Pi c centF centG p q) ≠ 0 := by
    intro hcz
    rw [hcz, mul_zero] at hexp
    exact h0 ((mul_eq_zero.1 hexp).resolve_left hxw)
  have hlhs : RF.ordAt τ ((RatFunc.X - RatFunc.C τ) ^ c.w * Jval c f g)
      = (c.w : ℤ) + RF.ordAt τ (Jval c f g) := by
    rw [RF.ordAt_mul τ hxw h0, RF.ordAt_pow, RF.ordAt_X_sub_C, mul_one]
  have hrhs : (c.w : ℤ) ≤ RF.ordAt τ (uf * ug * MvPolynomial.aeval val (Pi c centF centG p q)) := by
    rw [RF.ordAt_mul τ (mul_ne_zero hufne hugne) hA0, RF.ordAt_mul τ hufne hugne, huf, hug]
    simpa using hord.resolve_left hA0
  rw [hexp] at hlhs
  omega

end JSP773.TriC2
