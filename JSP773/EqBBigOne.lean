import JSP773.EqBCols
import JSP773.EqBArith
import JSP773.EqBBridge
import JSP773.DBridge

/-!
# Appendix B §§1–4: the one-pole case for `k ≥ 7`

**Assembly.**  `onePole_ge7` : for `k ≥ 7` there is no `OnePoleData k k`.

This is the "fast path" of plan_B §2.5: the one-pole half of B §§2–4 is an instance of the cloud's
`DSec1.no_relation_peilin` (Appendix D §1, which has no `k > ℓ` hypothesis), so the only new work
is the combinatorics of `EqBCols` plus this thin bridge.

Dictionary (plan_B §2.5, verified against `DCoef.entryG`, `DPeilin.rowsOK`, `DCoef.slackT`):
`K = L = k - 1`, `w = 3`, `x = y = 1`, `A = B = k`, and for `i = j = 0`, `(e, d) = (1, 1)`,
`hh = 0` the row `∑ c · entryG W X Z Y 3 0 0 (consK 3 0 1 1)` is exactly the column equation
`∑ c_{rab} C_{rab}(t, s) = 0`; `slackT (k-1) (k-1) m n 3 1 1 = m((r-1)A - 1 - a) + n((2-r)A - 1 - b)`
is `s · d_{rab}` for `m = s q`, `n = s p`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

attribute [local instance] Classical.decEq

/-- **Appendix B, one pole, `k ≥ 7`.** -/
theorem onePole_ge7 {k : ℕ} (hk : 7 ≤ k) : IsEmpty (OnePoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hA1 : k - 1 + 1 = k := by omega
  obtain ⟨hmF, hdeg⟩ := onePole_degrees (by omega) D
  have hmG : 1 ≤ D.G.natDegree := by omega
  have hub : (k - 1) * D.G.natDegree < k * D.F.natDegree :=
    OnePoleData.strict_degree_bound_equal (by omega) D
  obtain ⟨s, q, p, h, hs, hq1, hmq, hnp, hpq, hh, hcop, hqh⟩ :=
    exists_reduction hk1 hmF hdeg hub
  obtain ⟨R⟩ := colRel_exists hk hh hpq hqh hcop
  obtain ⟨tstar, hlone0⟩ := exists_lone D
  have hf : 1 ≤ (cenP K k D.F).natDegree := by rw [natDegree_cenP hmF]; exact hmF
  have hg : 1 ≤ (cenP K k D.G).natDegree := by rw [natDegree_cenP hmG]; exact hmG
  have hdf : (cenP K k D.F).natDegree = s * q := by rw [natDegree_cenP hmF]; exact hmq
  have hdg : (cenP K k D.G).natDegree = s * p := by rw [natDegree_cenP hmG]; exact hnp
  -- the slack of a column, in Peilin's normalisation
  have hsl : ∀ x : Col,
      DSec1.slackT (k - 1) (k - 1) (cenP K k D.F).natDegree (cenP K k D.G).natDegree 3 1 1 x
        = (s : ℤ) * dslack k q p x := by
    intro x; rw [hdf, hdg]; exact slackT_eq_smul_dslack hk1 x
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  refine DSec1.no_relation_peilin (𝕜 := K) hf hg (Cols := R.Cols)
    (c := fun x => ((R.c x : ℚ) : K)) (K := k - 1) (L := k - 1) (u := R.u) (v := R.v) (w := 3)
    (x := 1) (y := 1) (A := k) (B := k) le_rfl le_rfl (by omega) (by omega) (tstar := tstar)
    ?_ R.hr R.ha R.hb R.hparX R.hparY ?_ ?_ (p₀ := R.x₀) R.hx₀ ?_ ?_
  · -- the unmatched mark
    rw [hA1, marksP_cenP hk1 hmF, marksP_cenP hk1 hmG]
    exact hlone0
  · -- the rows at representative levels
    intro i j hij t ht hrt sl hsl' hrs
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    refine Or.inl fun e d he hd hew hdw _ hh' hhh => ?_
    have he1 : e = 1 := by omega
    have hd1 : d = 1 := by omega
    have hh0 : hh' = 0 := by omega
    subst he1; subst hd1; subst hh0
    simpa using colRel_cast_vanish (𝕜 := K) hk1 (i := t) (j := sl) (by omega) (by omega)
      (R.hvanish t (by omega) sl (by omega))
  · -- positive slacks
    intro x hx hc
    rw [hsl x]
    exact mul_pos hs0 (R.hpos x hx (by simpa using hc))
  · -- the least-slack coefficient is nonzero
    simpa using R.hc₀
  · -- the least slack is unique
    intro x hx hne hc
    rw [hsl x, hsl R.x₀]
    exact Int.mul_lt_mul_of_pos_left (R.huniq x hx hne (by simpa using hc)) hs0

end JSP773.EqB
