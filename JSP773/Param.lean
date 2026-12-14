import JSP773.GenusZero
import JSP773.Assembly

/-!
# Stage 3c-1 of JSP-000773: solutions as parameter values

On an exceptional curve with parametrisation `pf(t) = f·(t-a)^m`, `pg(t) = g·(t-a)^m`, every solution
`(x, y)` comes from a value `τ = t(P) ∈ K` with `pf(τ) = x (τ-a)^m`, `pg(τ) = y (τ-a)^m`; apart from
finitely many solutions, `τ ≠ a`.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

/-- Parameter values of solutions. -/
def ParamSet (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : Polynomial K) : Set (ℕ × ℕ) :=
  {q | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
    ∃ τ : K, τ ≠ a ∧ pf.eval τ = (q.1 : K) * (τ - a) ^ m ∧ pg.eval τ = (q.2 : K) * (τ - a) ^ m}

theorem sols_subset_param [DivisorTheory] (k ℓ : ℕ) {f g : F}
    {O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} (hO : O₂ ∈ poleSet f g) {t : F}
    (ht : Leading O₂ 1 t) (a : K) (m : ℕ) (pf pg : Polynomial K)
    (hpf : Polynomial.aeval t pf = f * (t - algebraMap K F a) ^ m)
    (hpg : Polynomial.aeval t pg = g * (t - algebraMap K F a) ^ m) :
    ∃ Z : Set (ℕ × ℕ), Z.Finite ∧
      {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧ ∃ P, IsSol k ℓ f g P q.1 q.2} ⊆ ParamSet k ℓ a m pf pg ∪ Z := by
  have hu0 : t - algebraMap K F a ≠ 0 := by
    intro h
    exact ht.nonconstant one_pos ⟨a, (sub_eq_zero.mp h).symm⟩
  set S := {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F |
    P.ord (t - algebraMap K F a) ≠ 0}
  have hS : S.Finite := FinitenessOfSupport.finite _
  set φ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F → K × K := fun P => (P.res f, P.res g)
  set Z := {q : ℕ × ℕ | ((q.1 : K), (q.2 : K)) ∈ φ '' S}
  have hZ : Z.Finite := by
    refine (hS.image φ).preimage ?_
    intro q _ q' _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨Z, hZ, ?_⟩
  rintro ⟨x, y⟩ ⟨hxk, P, hf, hg, hx, hy, -, hpr⟩
  have hPO : P ≠ O₂ := by
    rintro rfl
    rcases hO with h | h
    · exact absurd hf (not_le.mpr h)
    · exact absurd hg (not_le.mpr h)
  have htr : P.Reg t := ht.reg hPO
  have hur : P.Reg (t - algebraMap K F a) := P.reg_sub htr (P.reg_algebraMap a)
  have hres_u : P.res (t - algebraMap K F a) = P.res t - a := by
    rw [P.res_sub htr (P.reg_algebraMap a), P.res_algebraMap]
  by_cases hτ : P.res t = a
  · right
    refine ⟨P, ?_, ?_⟩
    · show P.ord (t - algebraMap K F a) ≠ 0
      have hvan : P.Van (t - algebraMap K F a) := by
        rw [← P.res_eq_zero_iff hur, hres_u, hτ, sub_self]
      exact ((P.van_iff hu0).mp hvan).ne'
    · simp [φ, hx, hy]
  · left
    refine ⟨hxk, hpr, P.res t, hτ, ?_, ?_⟩
    · rw [← P.res_aeval htr, hpf, P.res_mul hf (P.reg_pow hur m), P.res_pow, hres_u, hx]
    · rw [← P.res_aeval htr, hpg, P.res_mul hg (P.reg_pow hur m), P.res_pow, hres_u, hy]

/-- What remains: finiteness of parameter solutions for every parametrisation of an exceptional
curve. -/
def ParamFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ s : Curve, Exceptional k ℓ s →
    ∀ (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn),
      O₂ ∈ poleSet (uf s) (vf s) → Leading O₂ 1 t →
      ∀ (a : K) (m : ℕ) (pf pg : Polynomial K),
        Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m →
        Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m →
        ((poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
          ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a) →
        (ParamSet k ℓ a m pf pg).Finite

theorem exceptionalFinite_of_paramFinite (h : ParamFinite) : ExceptionalFinite := by
  intro k ℓ hℓ hk s hs
  have := functionFieldTheory
  obtain ⟨-, O₂, t, hO, ht, a, m, pf, pg, hpf, hpg, hc⟩ := exceptional_param k ℓ (by omega) (by omega) s hs
  obtain ⟨Z, hZ, hsub⟩ := sols_subset_param k ℓ hO ht a m pf pg hpf hpg
  refine ((h k ℓ hℓ hk s hs O₂ t hO ht a m pf pg hpf hpg hc).union hZ).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpr, hev⟩
  exact hsub ⟨hxy, sol_of_locus s (by simp at hxy ⊢; omega) hpr hev⟩

theorem erdos931_of_paramFinite (h : ParamFinite) : Erdos931Statement :=
  erdos931_of_exceptionalFinite (exceptionalFinite_of_paramFinite h)

end JSP773
