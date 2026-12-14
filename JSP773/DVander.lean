import JSP773.DShift

/-!
# Appendix D §2: the Vandermonde step

The first consequence of (7). Suppose a least-slack group of `s` terms with pairwise distinct
`α = a - k r` survives, and that the operators of (7) can be applied `i` times for every `i < s`.
Each application multiplies the surviving coefficients by a polynomial of degree `i` in `α` with a
nonzero leading coefficient, and the resulting relation among the group's coefficients vanishes.
A triangular family of such polynomials spans every polynomial of degree `< s`, so the usual
interpolation argument forces every coefficient of the group to vanish.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- Interpolation: if the first `s` power moments of `d` against pairwise distinct nodes `α`
vanish, and there are at most `s` nodes, then `d` vanishes. -/
theorem eq_zero_of_moments {ι : Type*} [DecidableEq ι] {S : Finset ι} {α d : ι → 𝕜} {s : ℕ}
    (hcard : S.card ≤ s) (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * α j ^ i = 0) :
    ∀ j ∈ S, d j = 0 := by
  classical
  intro j₀ hj₀
  set Q : 𝕜[X] := ∏ j ∈ S.erase j₀, (X - C (α j)) with hQ
  have hQdeg : Q.natDegree = (S.erase j₀).card := by
    rw [hQ, natDegree_prod _ _ fun j _ => X_sub_C_ne_zero (α j)]
    simp [natDegree_X_sub_C]
  -- every polynomial of degree `< s` pairs to zero with `d`
  have hpair : ∀ P : 𝕜[X], P.natDegree < s → ∑ j ∈ S, d j * P.eval (α j) = 0 := by
    intro P hP
    have : ∀ j ∈ S, d j * P.eval (α j)
        = ∑ i ∈ range (P.natDegree + 1), P.coeff i * (d j * α j ^ i) := by
      intro j _
      rw [eval_eq_sum_range, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum, h i (by rw [mem_range] at hi; omega), mul_zero]
  have hcard' : Q.natDegree < s := by
    have := card_erase_lt_of_mem hj₀
    omega
  have := hpair Q hcard'
  -- only the `j₀` summand survives
  rw [sum_eq_single j₀] at this
  · have hne : Q.eval (α j₀) ≠ 0 := by
      rw [hQ, eval_prod]
      refine prod_ne_zero_iff.mpr fun j hj => ?_
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      intro he
      exact (mem_erase.mp hj).1 (hinj j (mem_of_mem_erase hj) j₀ hj₀ he.symm)
    exact (mul_eq_zero.mp this).resolve_right hne
  · intro j hj hne
    have hQj : Q.eval (α j) = 0 := by
      rw [hQ, eval_prod]
      refine prod_eq_zero (i := j) (mem_erase.mpr ⟨hne, hj⟩) ?_
      simp
    rw [hQj, mul_zero]
  · intro hj; exact absurd hj₀ hj

/-- A triangular family spans: if `(P i).natDegree ≤ i` and `(P i).coeff i ≠ 0`, then every
polynomial of degree at most `n` is a linear combination of `P 0, …, P n`. -/
theorem mem_span_triangular {P : ℕ → 𝕜[X]} (hdeg : ∀ i, (P i).natDegree ≤ i)
    (hlc : ∀ i, (P i).coeff i ≠ 0) :
    ∀ (n : ℕ) (Q : 𝕜[X]), Q.natDegree ≤ n →
      ∃ c : ℕ → 𝕜, Q = ∑ i ∈ range (n + 1), C (c i) * P i := by
  intro n
  induction n with
  | zero =>
    intro Q hQ
    refine ⟨fun _ => Q.coeff 0 / (P 0).coeff 0, ?_⟩
    rw [sum_range_one]
    have h0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hdeg 0))
    have hQ0 : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
    calc Q = C (Q.coeff 0) := hQ0
      _ = C (Q.coeff 0 / (P 0).coeff 0) * C ((P 0).coeff 0) := by
          rw [← C_mul, div_mul_cancel₀ _ (hlc 0)]
      _ = C (Q.coeff 0 / (P 0).coeff 0) * P 0 := by rw [← h0]
  | succ n ih =>
    intro Q hQ
    set lam : 𝕜 := Q.coeff (n + 1) / (P (n + 1)).coeff (n + 1) with hlam
    set Q' : 𝕜[X] := Q - C lam * P (n + 1) with hQ'
    have hdeg' : Q'.natDegree ≤ n := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
      rw [hQ', coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with he | hlt
      · rw [← he, hlam, div_mul_cancel₀ _ (hlc (n + 1)), sub_self]
      · have h1 : Q.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have h2 : (P (n + 1)).coeff N = 0 :=
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg (n + 1)) (by omega))
        rw [h1, h2, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih Q' hdeg'
    refine ⟨Function.update c (n + 1) lam, ?_⟩
    rw [sum_range_succ, Function.update_self]
    have hrest : ∑ i ∈ range (n + 1), C (Function.update c (n + 1) lam i) * P i
        = ∑ i ∈ range (n + 1), C (c i) * P i := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by rw [mem_range] at hi; omega)]
    rw [hrest, ← hc, hQ']
    ring

/-- Interpolation against a triangular family of weights. -/
theorem eq_zero_of_triangular_moments {ι : Type*} [DecidableEq ι] {S : Finset ι} {α d : ι → 𝕜}
    {s : ℕ} {P : ℕ → 𝕜[X]} (hdeg : ∀ i, (P i).natDegree ≤ i) (hlc : ∀ i, (P i).coeff i ≠ 0)
    (hcard : S.card ≤ s) (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * (P i).eval (α j) = 0) :
    ∀ j ∈ S, d j = 0 := by
  classical
  refine eq_zero_of_moments hcard hinj ?_
  intro i hi
  obtain ⟨c, hc⟩ := mem_span_triangular hdeg hlc i (X ^ i) (by simp)
  have hev : ∀ j, (α j : 𝕜) ^ i = ∑ t ∈ range (i + 1), c t * (P t).eval (α j) := by
    intro j
    have h1 : ((α j : 𝕜)) ^ i = (X ^ i : 𝕜[X]).eval (α j) := by simp
    rw [h1, hc, eval_finset_sum]
    exact sum_congr rfl fun t _ => by simp
  calc ∑ j ∈ S, d j * α j ^ i
      = ∑ j ∈ S, ∑ t ∈ range (i + 1), c t * (d j * (P t).eval (α j)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hev j, mul_sum]
        exact sum_congr rfl fun t _ => by ring
    _ = ∑ t ∈ range (i + 1), c t * ∑ j ∈ S, d j * (P t).eval (α j) := by
        rw [sum_comm]
        exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm
    _ = 0 := by
        refine sum_eq_zero fun t ht => ?_
        rw [mem_range] at ht
        rw [h t (by omega), mul_zero]

/-! ### The weights produced by iterating (7)

One application of (7) raises the exponent by `c = w + h - 1` and multiplies a surviving
coefficient by an affine function of `α` whose slope `m` depends only on the grid: `m = 1` on the
step-1 grid `JSP773.DSec1.lev` used here (`kX_next`, `kY_next`), `m = 2` on the step-2 grid of the
write-up. After `i` applications the weight is therefore `∏_{t < i} (m α + (c t + K))`, a
polynomial of degree `i` in `α` with leading coefficient `m^i`.
-/

/-- `∏_{t < i} (m X + (c t + K))`: the weight picked up after `i` applications of (7). -/
def shiftPoly (m c K : 𝕜) (i : ℕ) : 𝕜[X] :=
  ∏ t ∈ range i, (C m * X + C (c * t + K))

lemma shiftPoly_natDegree {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).natDegree = i := by
  have hne : ∀ t ∈ range i, (C m * X + C (c * t + K) : 𝕜[X]) ≠ 0 := by
    intro t _ ht
    have hd := congrArg natDegree ht
    rw [natDegree_linear hm] at hd
    simp at hd
  rw [shiftPoly, natDegree_prod _ _ hne]
  simp only [natDegree_linear hm, sum_const, card_range, smul_eq_mul, mul_one]

lemma shiftPoly_leadingCoeff {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).leadingCoeff = m ^ i := by
  rw [shiftPoly, leadingCoeff_prod]
  simp only [leadingCoeff_linear hm, prod_const, card_range]

lemma shiftPoly_coeff {m : 𝕜} (hm : m ≠ 0) (c K : 𝕜) (i : ℕ) :
    (shiftPoly m c K i).coeff i ≠ 0 := by
  have h := shiftPoly_leadingCoeff hm c K i
  rw [leadingCoeff, shiftPoly_natDegree hm] at h
  rw [h]
  exact pow_ne_zero _ hm

lemma shiftPoly_eval (m c K : 𝕜) (i : ℕ) (x : 𝕜) :
    (shiftPoly m c K i).eval x = ∏ t ∈ range i, (m * x + (c * t + K)) := by
  rw [shiftPoly, eval_prod]
  exact prod_congr rfl fun t _ => by simp

/-- **Appendix D §2, first consequence.** If the surviving coefficients `d` of a least-slack group
of at most `s` terms with pairwise distinct `α` satisfy the `s` relations produced by iterating (7),
then they all vanish. -/
theorem eq_zero_of_shift_relations {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α d : ι → 𝕜} {s : ℕ} {m c K : 𝕜} (hm : m ≠ 0) (hcard : S.card ≤ s)
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * ∏ t ∈ range i, (m * α j + (c * t + K)) = 0) :
    ∀ j ∈ S, d j = 0 := by
  refine eq_zero_of_triangular_moments (P := fun i => shiftPoly m c K i)
    (fun i => (shiftPoly_natDegree hm c K i).le) (fun i => shiftPoly_coeff hm c K i) hcard hinj ?_
  intro i hi
  simpa [shiftPoly_eval] using h i hi

/-- The step-1 grid: the weights are monic, so the relations read `∏_{t < i} (α + (c t + K))`. -/
theorem eq_zero_of_shift_relations_one {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {α d : ι → 𝕜} {s : ℕ} {c K : 𝕜} (hcard : S.card ≤ s)
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, α j = α j' → j = j')
    (h : ∀ i < s, ∑ j ∈ S, d j * ∏ t ∈ range i, (α j + (c * t + K)) = 0) :
    ∀ j ∈ S, d j = 0 := by
  refine eq_zero_of_shift_relations (m := 1) (c := c) (K := K) one_ne_zero hcard hinj fun i hi => ?_
  simpa using h i hi

end JSP773.DSec1
