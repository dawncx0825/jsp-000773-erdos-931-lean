import JSP773.TriH2
import JSP773.TriH1
import JSP773.TriC2Ord
import JSP773.TriD1

/-!
# The general §5 format: (M) modulo the local expansion identity (the `hmark` half, step 3)

`ordGE_JvalG_mark` is the general-format `JSP773.TriC2.ordGE_Jval_mark`: the order filtration
`JSP773.TriC2.ordGE_aeval` applied to `JSP773.TriH.PiG`.  Its hypothesis `hexp` is the local
expansion identity, supplied in `JSP773/TriH4.lean`, and `hmarks` is what
`JSP773.TriH.marksG_sound` delivers.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriH

open MvPolynomial JSP773.TriC0 JSP773.TriC2 JSP773.TriC3 JSP773.TriD

/-! ## (M) for the general format, modulo the local expansion identity -/

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **(M) for the general format, modulo the local expansion identity.**  The general-format
`JSP773.TriC2.ordGE_Jval_mark`: `hexp` is the expansion identity (supplied in `JSP773/TriH3.lean`)
and `hmarks` is what `marksG_sound` delivers once the certificate replay is in place. -/
theorem ordGE_JvalG_mark (c : Cert) (S T : SideG) (lf lg : Int × Int × ℕ) (bnd : ℕ)
    (hjets : ∀ j ∈ c.jets, jetOK c j = true)
    (hb : ∀ k, ∀ r ∈ c.rows.getD k [], lf.2.2 + S.str * r.a ≤ bnd ∧ lg.2.2 + T.str * r.b ≤ bnd)
    {f g : RatFunc 𝕜} {τ : 𝕜} {p q : ℕ} (val : Var → RatFunc 𝕜) (uf ug : RatFunc 𝕜)
    (hwf : RF.OrdGE τ (p : ℤ) (val Var.wf)) (hwg : RF.OrdGE τ (q : ℤ) (val Var.wg))
    (hS : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.S i)))
    (hT : ∀ (i : ℕ), 1 ≤ i → RF.OrdGE τ (i : ℤ) (val (Var.T i)))
    (hufne : uf ≠ 0) (hugne : ug ≠ 0)
    (huf : RF.ordAt τ uf = 0) (hug : RF.ordAt τ ug = 0)
    (hexp : (RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g
      = uf * ug * MvPolynomial.aeval val (PiG c S T lf lg bnd p q))
    (hmarks : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w → specCoefG c S T lf lg Xf Yg p q D₁ D₂ = 0) :
    RF.OrdGE τ 0 (JvalG S T c f g) := by
  have hcoef : ∀ (Xf Yg : ℕ) (D₁ D₂ : List ℕ),
      p * Xf + q * Yg + D₁.sum + D₂.sum < c.w →
      (PiG c S T lf lg bnd p q).coeff (key Xf Yg D₁ D₂) = 0 := fun Xf Yg D₁ D₂ hlt =>
    Eq.trans (coeff_PiG c S T lf lg bnd hjets hb p q Xf Yg D₁ D₂) (hmarks Xf Yg D₁ D₂ hlt)
  have hord := ordGE_aeval (PiG c S T lf lg bnd p q) val τ p q c.w (c.o + 1) hwf hwg hS hT
    (avoids_PiG_S c S T lf lg bnd hjets (Or.inl rfl) p q)
    (avoids_PiG_T c S T lf lg bnd hjets (Or.inl rfl) p q)
    (fun i hi => avoids_PiG_S c S T lf lg bnd hjets (Or.inr (by omega)) p q)
    (fun i hi => avoids_PiG_T c S T lf lg bnd hjets (Or.inr (by omega)) p q) hcoef
  have hx : (RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ≠ 0 := by
    intro h
    have h1 := RF.ordAt_X_sub_C (F := 𝕜) τ
    rw [h] at h1
    have h0 : RF.ordAt τ (0 : RatFunc 𝕜) = 0 := by
      unfold RF.ordAt
      simp [RatFunc.num_zero, RatFunc.denom_zero]
    omega
  rcases eq_or_ne (JvalG S T c f g) 0 with h0 | h0
  · exact Or.inl h0
  refine Or.inr ?_
  have hxw : ((RatFunc.X - RatFunc.C τ : RatFunc 𝕜) ^ c.w) ≠ 0 := pow_ne_zero _ hx
  have hA0 : MvPolynomial.aeval val (PiG c S T lf lg bnd p q) ≠ 0 := by
    intro hcz
    rw [hcz, mul_zero] at hexp
    exact h0 ((mul_eq_zero.1 hexp).resolve_left hxw)
  have hlhs : RF.ordAt τ ((RatFunc.X - RatFunc.C τ) ^ c.w * JvalG S T c f g)
      = (c.w : ℤ) + RF.ordAt τ (JvalG S T c f g) := by
    rw [RF.ordAt_mul τ hxw h0, RF.ordAt_pow, RF.ordAt_X_sub_C, mul_one]
  have hrhs : (c.w : ℤ)
      ≤ RF.ordAt τ (uf * ug * MvPolynomial.aeval val (PiG c S T lf lg bnd p q)) := by
    rw [RF.ordAt_mul τ (mul_ne_zero hufne hugne) hA0, RF.ordAt_mul τ hufne hugne, huf, hug]
    simpa using hord.resolve_left hA0
  rw [hexp] at hlhs
  omega

#print axioms ordGE_JvalG_mark

end JSP773.TriH

end
