import JSP773.EqBAM2Ext
import JSP773.EqBAM2CoreCx

/-!
# Appendix A milestone M2: the two-pole strict degree bound

`(ℓ-1)·n < k·m` for `3 ≤ ℓ ≤ k`, two poles.  This is Appendix A of
`Erdos-931-strict-degree-bound.md` in the two-pole case (`|I| = 2`), where the theorem
`(ℓ-1)N + 2 - |I| < kM` with total degrees `M = 2m`, `N = 2n` reads `(ℓ-1)·2n < k·2m`, i.e. the
statement below — no conversion correction is needed, the `+2 - |I|` cancels exactly (plan_A §0.1).

The argument is assembled from:

* `JSP773/EqBAM2Core.lean` + `EqBAM2CoreCx/Mark/Val.lean` — the shared core: the combinatorial
  `Sys`/`Tr` packaging of plan_A §8.2, Appendix A §2 in full for `ℓ < k` (`Sys.false_of_lt`), the
  extremal identity `Ψ_ℓ = C c · Φ_k · Δ_G` **without** an `(X - t₀)` factor (`tgrid_identity`; the
  two-pole matching is exact), the local value `H(τ) = c'·Δ_F(τ)/τ^m` (`hval_eq_rv`), and
  `kappa_pos`;
* `JSP773/EqBATrace.lean` — the Laurent traces `S₁` (slope `0`) and `S₂` (leading coefficient
  `2m³c'²`);
* `JSP773/EqBAM2Ext.lean` — building the `Sys` and the `Tr` from the data, including the step that
  makes the leading coefficient of `S₂` a *rational* number (the second difference of `S₂` on three
  grid points), which is what `kappa_pos` consumes;
* `JSP773/EqBAM2Eq.lean` (+ `EqBAM2Uni.lean`) — Appendix A §3/§4 for the equal-length branch
  `ℓ = k` with the strictness coming from `κ > 0`.

Realness (`D.realF`, `D.realG`) is used in exactly one place, here: the constant `c` of the
extremal identity is real, hence `κ₀ = 2m³c² > 0` (plan_A §8.3(i)).  Everything else is over a
generic algebraically closed field of characteristic zero.
-/

noncomputable section

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

attribute [local instance] Classical.decEq

/-- **Milestone M2** (Appendix A, two poles): `(ℓ-1) n < k m` on the per-pole orders. -/
theorem twoPole_strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m := by
  by_contra hcon
  push_neg at hcon
  have hn : 1 ≤ D.n := le_trans D.m_pos D.m_le
  refine EqBA2.twoPole_false_generic hℓ hk D.m_pos hn D.degF D.degG D.F0 D.G0 D.matching hcon
    (fun c κ hc0 hrel hκ => ?_)
  -- the constant of the extremal identity is real, so `κ₀ = 2m³c² > 0`
  have hG1 : EqBA2.IsRealVal (D.G.eval 0) := EqBA2.IsRealPoly.eval_zero D.realG
  have hF1 : EqBA2.IsRealVal (D.F.eval 0) := EqBA2.IsRealPoly.eval_zero D.realF
  have hden : D.F.eval 0 ^ k * (-(D.n : K) * D.G.eval 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ D.F0)
      (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : D.n ≠ 0))) D.G0)
  have hceq : c = D.G.eval 0 ^ ℓ / (D.F.eval 0 ^ k * (-(D.n : K) * D.G.eval 0)) := by
    rw [eq_div_iff hden]
    exact hrel
  have hcreal : EqBA2.IsRealVal c := by
    rw [hceq]
    exact (hG1.pow ℓ).div
      ((hF1.pow k).mul (((EqBA2.isRealVal_natCast D.n).neg).mul hG1))
  exact EqBA2.kappa_pos D.m_pos hc0 hcreal hκ

end JSP773.EqB
