import JSP773.OnePoleStrict
import JSP773.EqBAM1Core
import JSP773.EqBAM1Tri
import JSP773.EqBAM1Tab
import JSP773.EqBAM1Uni

/-!
# Appendix A milestone M1: the one-pole strict degree bound for equal lengths

`(k-1) deg G < k deg F` for `k = ℓ ≥ 3`, one pole.  This is Appendix A §§3–5 of
`Erdos-931-strict-degree-bound.md` (the `ℓ ≤ k` theorem, specialised to `ℓ = k`, in the version of
A §5 that allows one unmatched point — which is what `OnePoleData.matching` provides).

The cloud already proves the `ℓ < k` case (`JSP773.Strict.strict_bound` and
`JSP773.OnePoleData.strict_degree_bound`).  Its proof body is agnostic about `ℓ ≤ k` versus
`ℓ < k`; only its last line, `exact final_arith hℓ hkl hf hE.deg_eq.symm.symm hltN`, uses
`ℓ < k`, through `pow_ineq`'s `d = k - ℓ ≥ 1` — at `ℓ = k` the Jensen count of A §2 degenerates to
`m < n`, which the extremal relation `(k-1)n = km` does not contradict.  Appendix A §§3–4 replace
that step by a weighted count; the three branches live in

* `JSP773/EqBAM1Core.lean` — the extremal configuration, re-derived for `ℓ = k` (A §§1, 5);
* `JSP773/EqBAM1Wt.lean` — the summation of A §4's inequalities (1) and (2);
* `JSP773/EqBAM1Tri.lean` — `k = 3` (A §3);
* `JSP773/EqBAM1Tab.lean` + `JSP773/Cert/EqBAM1Data.lean` — `4 ≤ k ≤ 12` (A §4's table);
* `JSP773/EqBAM1Uni.lean` — `k ≥ 13` (A §4's uniform weights).

Appendix A's "linear exception" (`k = ℓ`, `m = n = 1`) does not arise here: the conclusion
`(k-1)·1 < k·1` is true anyway, and `Extremal.deg_eq` would read `k - 1 = k`.
-/

noncomputable section

namespace JSP773.EqBA1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Appendix A §§3–5 for equal lengths**, over a generic algebraically closed field of
characteristic zero: if the marked sets of `f` and `g` for the grid `{0, …, k-1}` differ by at
most one point and `k ≥ 3`, then `(k-1) deg g < k deg f`. -/
theorem strict_bound_equal {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k : ℕ}
    (hk : 3 ≤ k)
    (hsym : ((Strict.marks f k \ Strict.marks g k) ∪ (Strict.marks g k \ Strict.marks f k)).card ≤ 1) :
    (k - 1) * g.natDegree < k * f.natDegree := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨C⟩ := cfg_of hf hg hk hsym hcon
  rcases eq_or_lt_of_le hk with h3 | h4
  · subst h3
    exact Cfg.false_three C
  · rcases le_or_gt k 12 with h12 | h13
    · exact Cfg.false_table C (by omega) h12
    · exact Cfg.false_uniform C (by omega)

end JSP773.EqBA1

namespace JSP773.EqB

open OAI.NumberTheory.Vojta.Unbounded.Four Polynomial

attribute [local instance] Classical.decEq

/-- **Milestone M1** (Appendix A §§3–5, equal lengths, one pole): `(k-1) deg G < k deg F`. -/
theorem onePole_strict_degree_bound_equal {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    (k - 1) * D.G.natDegree < k * D.F.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have h := EqBA1.strict_bound_equal (f := -(D.F + C 1)) (g := -(D.G + C 1))
    (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one]) hk D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at h

end JSP773.EqB
