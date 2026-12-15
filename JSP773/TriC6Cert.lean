import JSP773.TriC6Lead
import JSP773.TriC2
import JSP773.TriC3
import JSP773.TriC3Low
import JSP773.Cert.TriC6DescHigh
import JSP773.Cert.TriC6DescLow
import JSP773.Cert.TriC6DescMiddle

/-!
# Appendix C (k = ℓ = 3): `J ≠ 0` on the three certificates (task T12 + T13)

`JSP773.TriC6.Jval_ne_zero_of_cert` instantiated at the kernel-replayed certificates.  The three
`decide +kernel` inputs per range are

* `certWF3` and `slackOK`, `norootOK` — `JSP773.Cert.TriC3{High,Low}` (already there);
* `certDescOK` — `JSP773.Cert.TriC6Desc{High,Low,Middle}` (the falling-factorial check of
  plan_C §1.6, second bullet; replay times on this machine: high 42 s, low 6 min 30 s,
  middle 1 min 3 s).

`triple-middle` has no `slackOK`/`norootOK` replay yet (plan_C: `(ln, ld, hn, hd) = (5, 4, 4, 3)`),
so only its falling-factorial check is recorded here; `Jval_ne_zero_of_cert` is ready for it.
Note also that the *closed endpoints* `ρ = 5/4` and `ρ = 4/3` are outside the reach of
`Jval_ne_zero_of_cert`, which needs a strictly interior slope — see the `JSP773.TriC6Lead`
module docstring.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.TriC6

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC2

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **`triple-high`** (plan_C §1.6 + §3.5): at every slope strictly inside `(4/3, 3/2)`, the
differential `J` of the `triple-high` certificate is nonzero. -/
theorem Jval_ne_zero_high {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : 4 * (m : ℤ) < 3 * (n : ℤ)) (hhi : 2 * (n : ℤ) < 3 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certHigh f g ≠ 0 :=
  Jval_ne_zero_of_cert certHigh certWF3_high certDescOK_high slackOK_high norootOK_high
    hm hn hlo hhi hfinf hginf

/-- **`triple-low`** (plan_C §1.6 + §3.5): at every slope strictly inside `(1, 5/4)`. -/
theorem Jval_ne_zero_low {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlo : (m : ℤ) < (n : ℤ)) (hhi : 4 * (n : ℤ) < 5 * (m : ℤ)) {f g : RatFunc 𝕜}
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) :
    Jval certLow f g ≠ 0 :=
  Jval_ne_zero_of_cert certLow certWF3_low certDescOK_low slackOK_low norootOK_low
    hm hn (by linarith) hhi hfinf hginf

/-- The falling-factorial check of `triple-middle`, ready for the `slackOK`/`norootOK` replay. -/
theorem certDescOK_middle' : certDescOK certMiddle = true := certDescOK_middle

/-! ## The `hJne` slot of `JSP773.TriC2.exclusion_onePole`

`exclusion_high` is a type check, not new mathematics: it shows that the results above fill the
`hJne` slot of `JSP773.TriC2.exclusion_onePole` with exactly the hypotheses that theorem already
has in scope, plus the range inequalities that choose the certificate.  Its remaining hypotheses
are the ones that are *not* this task's: `hcertOK` (the `certOK` replay, T15), `hmark` (T7/T9 +
T15) and the configuration data. -/

/-- The one-pole exclusion for `triple-high`, with `hJne` supplied. -/
theorem exclusion_high [IsAlgClosed 𝕜] (hcertOK : certOK certHigh = true) {f g : RatFunc 𝕜}
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hlo : 4 * (m : ℤ) < 3 * (n : ℤ))
    (hhi : 2 * (n : ℤ) < 3 * (m : ℤ))
    (hfreg : ∀ τ : 𝕜, RF.OrdGE τ 0 f) (hgreg : ∀ τ : 𝕜, RF.OrdGE τ 0 g)
    (hfinf : RF.ordInf f = -(m : ℤ)) (hginf : RF.ordInf g = -(n : ℤ)) {δ : 𝕜}
    (hmatch : ∀ τ : 𝕜, τ ≠ δ → (IsMarkC f τ ↔ IsMarkC g τ))
    (hmark : ∀ τ : 𝕜, IsMarkC f τ → IsMarkC g τ → RF.OrdGE τ 0 (Jval certHigh f g)) : False := by
  obtain ⟨-, -, -, -, -, -, hlen, -⟩ := certWF3_spec certWF3_high
  exact exclusion_onePole certHigh hcertOK hm hmn hfreg hgreg hfinf hginf
    (slackOK_of_rowsOK (rowsOK_of_slackOK hlen slackOK_high hm hlo hhi)) hmatch hmark
    (Jval_ne_zero_high hm (by omega) hlo hhi hfinf hginf)

#print axioms exclusion_high
#print axioms Jval_ne_zero_high
#print axioms Jval_ne_zero_low
#print axioms certDescOK_middle'

end JSP773.TriC6

end
