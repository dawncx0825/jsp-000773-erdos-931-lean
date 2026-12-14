import JSP773.Matching

/-!
# JSP-000773: reduction to a statement about polynomials over `K`

`PolyFinite` says: for polynomials `pf, pg` over the algebraic numbers, a point `a` and `m : ℕ`
satisfying the matching condition (at most one parameter value where exactly one of the two blocks
vanishes when `m = 0`; none apart from `a` otherwise), only finitely many admissible pairs
`(x, y)` arise as `x = pf(τ)/(τ-a)^m`, `y = pg(τ)/(τ-a)^m`. It implies Erdős 931.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open Polynomial

/-- The remaining polynomial statement. -/
def PolyFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ (a : K) (m : ℕ) (pf pg : K[X]),
    numPoly k a m pf ≠ 0 → numPoly ℓ a m pg ≠ 0 →
    ((m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a}) →
    (ParamSet k ℓ a m pf pg).Finite

/-- If a block polynomial vanishes identically there are no parameter solutions. -/
lemma paramSet_empty_of_numPoly_eq_zero {k : ℕ} {a : K} {m : ℕ} {p : K[X]}
    (h : numPoly k a m p = 0) (x : ℕ) (τ : K) (hτ : τ ≠ a)
    (hx : p.eval τ = (x : K) * (τ - a) ^ m) : False := by
  rw [numPoly, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  have := congrArg (eval τ) h0
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_zero, hx] at this
  have hpow : (τ - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hτ)
  have h2 : ((x + i : ℕ) : K) = 0 := by
    push_cast
    exact (mul_eq_zero.mp (by rw [add_mul]; exact this)).resolve_right hpow
  have : x + i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  exact this (by exact_mod_cast h2)

theorem paramFinite_of_polyFinite (H : PolyFinite) : ParamFinite := by
  intro k ℓ hℓ hk s hs O₂ t hO ht a m pf pg hpf hpg hc
  by_cases hA : numPoly k a m pf = 0
  · convert Set.finite_empty
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, τ, hτ, hx, -⟩
    exact paramSet_empty_of_numPoly_eq_zero hA x τ hτ hx
  by_cases hB : numPoly ℓ a m pg = 0
  · convert Set.finite_empty
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, τ, hτ, -, hy⟩
    exact paramSet_empty_of_numPoly_eq_zero hB y τ hτ hy
  exact H k ℓ hℓ hk a m pf pg hA hB
    (exceptional_badSet k ℓ (by omega) (by omega) s hs O₂ t ht a m pf pg hpf hpg hc hA hB)

theorem erdos931_of_polyFinite (H : PolyFinite) : Erdos931Statement :=
  erdos931_of_paramFinite (paramFinite_of_polyFinite H)

end JSP773
