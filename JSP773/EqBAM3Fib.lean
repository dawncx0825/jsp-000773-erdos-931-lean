import JSP773.EqBAM3Avg
import JSP773.EqBAM3Conic

/-!
# Appendix A milestone M3, upstream half: from the pencil to the conic (Venkat §4.8)

This file turns the two-pole pencil into the rational averaging system of
`JSP773/EqBAM3Avg.lean` and reads Venkat §4.8's conclusion back as a polynomial identity

  `conicClear m U F = conicClear m W G`,  `U` monic of degree `2`, `W` of degree `2`,

which is exactly the hypothesis of `TwoPoleData.not_equal_degree_of_conic`
(`JSP773/EqBAM3Conic.lean`).  Everything is over a generic algebraically closed field of
characteristic zero; the single input from `realF`/`realG` is isolated as the hypothesis `hsq`.

## The steps (Venkat §4.8, p. 13; plan_A §3.6 with §8.4(iii))

1. `lvl` — the level of a marked point.  It is well defined because two members of the pencil
   cannot vanish at the same `t ≠ 0` (`level_unique`), and the matching makes every marked point
   of `F` a marked point of `G` and conversely (`tmarks_eq`).
2. `filter_eq_fib`, `sum_filter_moment` — the marked `Finset` filtered by level is the `Multiset`
   fibre `LTr.fib`, with `rootMultiplicity` as the counting weight.  (M3 has no extremal
   hypothesis, so the fibres can be ramified; this is why the weights are needed and why
   `EqBA2.msum_eq_sum_filter`, which assumes `Nodup`, does not apply.)
3. `moment_one_cast`, `moment_two_cast` — the `ℚ`-valued moments of the `g`-level over an `f`-fibre are, after mapping
   into `𝕜`, the Laurent traces `LTr.ltr F m G m` and `LTr.ltr F m (G^2) (2m)`.  `LTr.ltr_affine`
   and `LTr.ltr_quadratic` make them affine resp. quadratic in the level, with top coefficients
   `-m(r₊ + r₋)` and `m(r₊² + r₋²)`, `r₊ = lc G / lc F`, `r₋ = G(0)/F(0)` — Venkat's `(r₊ʲ+r₋ʲ)/2`
   after dividing by the fibre size `2m`.
4. `quad_descend` — a function `ℕ → ℚ` that agrees on `[1, k]` with a quadratic over `𝕜` is a
   quadratic over `ℚ`, with the *same* coefficients (`k ≥ 3` points determine them).  This is what
   plan_A §8.4(iii) means by "全部在 ℚ 上做".
5. `JSP773.EqB.M3A.Avg.main` gives `λ = l₁l₂ ≤ 1`; the hypothesis `hsq` (realness of `r₊`, `r₋`)
   turns `λ - 1 = z²` into `λ = 1` and hence `r₊² = r₋²`; then the monic fixed quadratic and the
   maximum principle give `U(f(t)) = W(g(t))` at every marked point.
6. The counting of Venkat §4.8's last paragraph: `X^{4m}` cancels because `lc W = 1/r₊²`, so
   `Π = X^{2m}(U(f) - W(g))` has degree `< 4m`, while `|E| ≥ 2m(k-1) ≥ 4m` (`tmarks_card_ge`,
   from `EqBA2.mult_tgrid` and `deg Δ_F ≤ 2m`).  Hence `Π = 0`.

## Coordinate convention

`lvl` is the **level**: the marked points of `F` at level `i` have `f = F/X^m` equal to `-i`.  The
polynomials produced in step 5 are polynomials in the level; the two returned here are already
composed with `-X`, i.e. they are polynomials in the *value* of `f` resp. `g`, as
`TwoPoleData.not_equal_degree_of_conic` requires.  Concretely `U = X² - g·X` is the `-X`-composite
of the level-polynomial `X² + g·X`, and likewise for `W`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB.M3F

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜] [DecidableEq 𝕜]

/-! ### Quadratic polynomials by their coefficients -/

/-- A quadratic polynomial written by its coefficients. -/
def qp (e2 e1 e0 : 𝕜) : 𝕜[X] := C e2 * X ^ 2 + C e1 * X + C e0

@[simp] lemma qp_coeff_two (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 2 = e2 := by
  simp [qp, coeff_X_pow]

@[simp] lemma qp_coeff_one (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 1 = e1 := by
  simp [qp, coeff_X_pow]

@[simp] lemma qp_coeff_zero (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).coeff 0 = e0 := by
  simp [qp, coeff_X_pow]

lemma qp_natDegree_le (e2 e1 e0 : 𝕜) : (qp e2 e1 e0).natDegree ≤ 2 := natDegree_quadratic_le

lemma qp_natDegree {e2 : 𝕜} (h : e2 ≠ 0) (e1 e0 : 𝕜) : (qp e2 e1 e0).natDegree = 2 :=
  natDegree_quadratic h

lemma qp_monic (e1 e0 : 𝕜) : (qp 1 e1 e0).Monic := by
  rw [Monic, leadingCoeff, qp_natDegree one_ne_zero, qp_coeff_two]

lemma qp_eval (e2 e1 e0 y : 𝕜) : (qp e2 e1 e0).eval y = e2 * y ^ 2 + e1 * y + e0 := by
  simp only [qp, eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-! ### The level of a marked point -/

/-- The level of `t` in the pencil of `F` over the grid `[1, k]` (`0` if `t` is not marked).  At a
marked `t ≠ 0` exactly one summand survives, by `level_unique`. -/
def lvl (F : 𝕜[X]) (m k : ℕ) (t : 𝕜) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 k).filter (fun i : ℕ => (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0), i

lemma level_unique {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0) {i i' : ℕ}
    (h : (LTr.pencil F m (i : 𝕜)).eval t = 0) (h' : (LTr.pencil F m (i' : 𝕜)).eval t = 0) :
    i = i' := by
  rw [LTr.eval_pencil] at h h'
  have htm : (t : 𝕜) ^ m ≠ 0 := pow_ne_zero _ ht
  have key : ((i : 𝕜) - (i' : 𝕜)) * t ^ m = 0 := by linear_combination h - h'
  rcases mul_eq_zero.mp key with hh | hh
  · exact Nat.cast_injective (sub_eq_zero.mp hh)
  · exact absurd hh htm

lemma lvl_eq {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (h : (LTr.pencil F m (i : 𝕜)).eval t = 0) :
    lvl F m k t = i := by
  have hsingle :
      (Finset.Icc 1 k).filter (fun j : ℕ => (LTr.pencil F m ((j : ℕ) : 𝕜)).eval t = 0)
        = ({i} : Finset ℕ) := by
    refine Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hik⟩, h⟩, fun j hj => ?_⟩
    exact level_unique hm ht (Finset.mem_filter.mp hj).2 h
  rw [lvl, hsingle, Finset.sum_singleton]

lemma lvl_spec {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) {t : 𝕜} (ht : t ≠ 0)
    (hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m (i : 𝕜)).eval t = 0) :
    1 ≤ lvl F m k t ∧ lvl F m k t ≤ k ∧
      (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)).eval t = 0 := by
  obtain ⟨i, hi1, hik, h⟩ := hex
  rw [lvl_eq hm ht hi1 hik h]
  exact ⟨hi1, hik, h⟩

/-- A marked point is nonzero (`F(0) ≠ 0`). -/
lemma ne_zero_of_mem_tmarks {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {t : 𝕜} (ht : t ∈ EqBA2.tmarks F k m) : t ≠ 0 := by
  rintro rfl
  exact EqBA2.zero_notMem_tmarks hm hF h0 k ht

/-! ### The marked set -/

lemma mem_tmarks_iff {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {t : 𝕜} :
    t ∈ EqBA2.tmarks F k m ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m (i : 𝕜)).eval t = 0 := by
  rw [EqBA2.mem_tmarks hm hF]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a + 1, by omega, by omega, by exact_mod_cast h⟩
  · rintro ⟨i, hi1, hik, h⟩
    refine ⟨i - 1, by omega, ?_⟩
    have : ((i - 1 + 1 : ℕ) : 𝕜) = (i : 𝕜) := by congr 1; omega
    rw [this]; exact h

/-- The marked points of a level are exactly the fibre, as a `Finset`. -/
lemma filter_eq_fib {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i) = (LTr.fib F m (i : 𝕜)).toFinset := by
  ext t
  rw [Finset.mem_filter, Multiset.mem_toFinset, LTr.fib,
    mem_roots (LTr.pencil_ne_zero hm hF _)]
  constructor
  · rintro ⟨ht, hlv⟩
    have ht0 : t ≠ 0 := ne_zero_of_mem_tmarks hm hF h0 ht
    obtain ⟨-, -, h3⟩ := lvl_spec hm ht0 ((mem_tmarks_iff hm hF).mp ht)
    rw [hlv] at h3
    exact h3
  · intro hroot
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [IsRoot, LTr.eval_pencil, zero_pow (by omega : m ≠ 0), mul_zero, add_zero] at hroot
      exact h0 hroot
    exact ⟨(mem_tmarks_iff hm hF).mpr ⟨i, hi1, hik, hroot⟩, lvl_eq hm ht0 hi1 hik hroot⟩

/-- The multiplicity-weighted sum over one level is the `Multiset` sum over the fibre. -/
lemma sum_filter_moment {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (φ : 𝕜 → ℚ) :
    ∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
        ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ) * φ t
      = ((LTr.fib F m (i : 𝕜)).map φ).sum := by
  have hstep : ∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
      ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ) * φ t
      = ∑ t ∈ (LTr.fib F m (i : 𝕜)).toFinset,
          (LTr.fib F m (i : 𝕜)).count t • φ t := by
    rw [← filter_eq_fib hm hF h0 hi1 hik]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hlv := (Finset.mem_filter.mp ht).2
    rw [hlv, nsmul_eq_mul, LTr.fib, count_roots]
  rw [hstep, Finset.sum_multiset_map_count]

/-! ### Casting the moments into `𝕜` -/

private lemma msum_neg (s : Multiset 𝕜) (h : 𝕜 → 𝕜) :
    (s.map (fun t => -h t)).sum = -(s.map h).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

/-- The `ℚ`-valued level of a marked point, read in `𝕜`, is `-(G(t)/t^n)`. -/
lemma level_cast {G : 𝕜[X]} {n l : ℕ} (hn : 1 ≤ n) {t : 𝕜} (ht : t ≠ 0)
    (hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    ((lvl G n l t : ℕ) : 𝕜) = -(G.eval t / t ^ n) := by
  obtain ⟨-, -, h3⟩ := lvl_spec hn ht hex
  rw [LTr.eval_pencil] at h3
  have htn : (t : 𝕜) ^ n ≠ 0 := pow_ne_zero _ ht
  field_simp
  linear_combination h3

/-- The first moment of the `g`-level over an `f`-fibre, in `𝕜`. -/
lemma moment_one_cast {F G : 𝕜[X]} {m n l : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hn : 1 ≤ n) {x : 𝕜}
    (hmk : ∀ t ∈ LTr.fib F m x,
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    (((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).sum : ℚ)) : 𝕜)
      = -(LTr.ltr F m G n x) := by
  rw [show ((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).sum : ℚ) : 𝕜)
      = (((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ))).map
          (fun r : ℚ => (r : 𝕜))).sum from map_multiset_sum (Rat.castHom 𝕜).toAddMonoidHom _,
    Multiset.map_map]
  rw [LTr.ltr, ← msum_neg]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := LTr.ne_zero_of_mem_fib hm hF hF0 ht
  have h := level_cast (G := G) (n := n) (l := l) hn ht0 (hmk t ht)
  simpa using h

/-- The second moment of the `g`-level over an `f`-fibre, in `𝕜`. -/
lemma moment_two_cast {F G : 𝕜[X]} {m n l : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hn : 1 ≤ n) {x : 𝕜}
    (hmk : ∀ t ∈ LTr.fib F m x,
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G n (j : 𝕜)).eval t = 0) :
    (((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).sum : ℚ)) : 𝕜)
      = LTr.ltr F m (G ^ 2) (2 * n) x := by
  rw [show ((((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).sum : ℚ) : 𝕜)
      = (((LTr.fib F m x).map (fun t => ((lvl G n l t : ℕ) : ℚ) ^ 2)).map
          (fun r : ℚ => (r : 𝕜))).sum from map_multiset_sum (Rat.castHom 𝕜).toAddMonoidHom _,
    Multiset.map_map, LTr.ltr]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  have ht0 := LTr.ne_zero_of_mem_fib hm hF hF0 ht
  have htn : (t : 𝕜) ^ n ≠ 0 := pow_ne_zero _ ht0
  have h := level_cast (G := G) (n := n) (l := l) hn ht0 (hmk t ht)
  simp only [Function.comp_apply, Rat.cast_pow, Rat.cast_natCast]
  rw [show (((lvl G n l t : ℕ) : 𝕜)) = -(G.eval t / t ^ n) from h, eval_pow,
    show 2 * n = n * 2 from Nat.mul_comm 2 n, pow_mul]
  field_simp

/-! ### Descending a quadratic from `𝕜` to `ℚ` -/

/-- A function `ℕ → ℚ` agreeing on `[1, k]` (`k ≥ 3`) with a quadratic over `𝕜` is a quadratic over
`ℚ` with the same coefficients. -/
lemma quad_descend {k : ℕ} (hk : 3 ≤ k) (v : ℕ → ℚ) (Aq Bq Cq : 𝕜)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ k → ((v i : ℚ) : 𝕜) = Aq + Bq * (i : 𝕜) + Cq * (i : 𝕜) ^ 2) :
    ∃ aa bb cc : ℚ, ((aa : ℚ) : 𝕜) = Aq ∧ ((bb : ℚ) : 𝕜) = Bq ∧ ((cc : ℚ) : 𝕜) = Cq ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → v i = aa + bb * (i : ℚ) + cc * (i : ℚ) ^ 2 := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have h3 := h 3 (by omega) (by omega)
  push_cast at h1 h2 h3
  refine ⟨3 * v 1 - 3 * v 2 + v 3, (-5 * v 1 + 8 * v 2 - 3 * v 3) / 2,
    (v 1 - 2 * v 2 + v 3) / 2, ?_, ?_, ?_, fun i hi1 hik => ?_⟩
  · push_cast
    linear_combination 3 * h1 - 3 * h2 + h3
  · push_cast
    linear_combination (-5 * h1 + 8 * h2 - 3 * h3) / 2
  · push_cast
    linear_combination (h1 - 2 * h2 + h3) / 2
  · have hi := h i hi1 hik
    refine Rat.cast_injective (α := 𝕜) ?_
    push_cast
    push_cast at hi
    linear_combination hi + (-3 + (5 / 2) * (i : 𝕜) - (1 / 2) * (i : 𝕜) ^ 2) * h1
      + (3 - 4 * (i : 𝕜) + (i : 𝕜) ^ 2) * h2
      + (-1 + (3 / 2) * (i : 𝕜) - (1 / 2) * (i : 𝕜) ^ 2) * h3

/-! ### The marked count -/

/-- Venkat's `|E| ≥ 2d(k-1)` (Riemann–Hurwitz for `f`), here from `deg Δ_F ≤ 2m`. -/
lemma tmarks_card_ge {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (h0 : F.eval 0 ≠ 0) : 2 * m * k ≤ (EqBA2.tmarks F k m).card + 2 * m := by
  have hdeg : (EqBA2.tgrid F k m).natDegree = 2 * m * k := by
    rw [EqBA2.tgrid, natDegree_prod _ _ (fun a _ => LTr.pencil_ne_zero hm hF _),
      Finset.sum_congr rfl (fun a _ => LTr.pencil_natDegree hm hF ((a + 1 : ℕ) : 𝕜)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hsum := EqBA2.sum_rootMultiplicity_eq (EqBA2.tgrid_ne_zero hm hF k)
    (EqBA2.tmarks F k m) (le_refl _)
  have hone : ∀ t ∈ EqBA2.tmarks F k m,
      rootMultiplicity t (EqBA2.tgrid F k m) = rootMultiplicity t (LTr.ram F m) + 1 := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact EqBA2.zero_notMem_tmarks hm hF h0 k ht
    rw [EqBA2.mult_tgrid hm hF k ht0, if_pos ht]
  rw [Finset.sum_congr rfl hone, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, hdeg] at hsum
  have hram : ∑ t ∈ EqBA2.tmarks F k m, rootMultiplicity t (LTr.ram F m) ≤ 2 * m := by
    calc ∑ t ∈ EqBA2.tmarks F k m, rootMultiplicity t (LTr.ram F m)
        = ∑ t ∈ EqBA2.tmarks F k m, (LTr.ram F m).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (LTr.ram F m).roots := Fibre.sum_count_le _ _
      _ ≤ (LTr.ram F m).natDegree := card_roots' _
      _ ≤ 2 * m := LTr.ram_natDegree_le hm hF
  omega

/-! ### `conicClear`: degree and top coefficient -/

lemma conicClear_natDegree_le {F : 𝕜[X]} {m : ℕ} (hF : F.natDegree = 2 * m) (U : 𝕜[X]) :
    (EqB.M3.conicClear m U F).natDegree ≤ 4 * m := by
  have e1 : (C (U.coeff 2) * F ^ 2).natDegree ≤ 4 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    rw [hF]
    omega
  have e2 : (C (U.coeff 1) * F * X ^ m).natDegree ≤ 4 * m := by
    refine natDegree_mul_le.trans ?_
    have h1 : (C (U.coeff 1) * F).natDegree ≤ 2 * m :=
      (natDegree_C_mul_le _ _).trans (le_of_eq hF)
    rw [natDegree_X_pow]
    omega
  have e3 : (C (U.coeff 0) * X ^ (2 * m)).natDegree ≤ 4 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    omega
  rw [EqB.M3.conicClear]
  exact (natDegree_add_le _ _).trans
    ((max_le ((natDegree_add_le _ _).trans (max_le e1 e2)) e3))

lemma conicClear_coeff_top {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (U : 𝕜[X]) :
    (EqB.M3.conicClear m U F).coeff (4 * m) = U.coeff 2 * F.coeff (2 * m) ^ 2 := by
  have h1 : (C (U.coeff 2) * F ^ 2).coeff (4 * m) = U.coeff 2 * F.coeff (2 * m) ^ 2 := by
    rw [coeff_C_mul, sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hF) (le_of_eq hF), sq]
  have h2 : (C (U.coeff 1) * F * X ^ m).coeff (4 * m) = 0 := by
    have hz : F.coeff (4 * m - m) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hF]; omega)
    rw [coeff_mul_X_pow', if_pos (by omega), coeff_C_mul, hz, mul_zero]
  have h3 : (C (U.coeff 0) * X ^ (2 * m)).coeff (4 * m) = 0 := by
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  rw [EqB.M3.conicClear, coeff_add, coeff_add, h1, h2, h3, add_zero, add_zero]

/-! ### The averaging system of the pencil -/

/-- **Venkat §4.8's averaging data for the two-pole pencil.**  The marked set is `tmarks F k m`
(the same as `tmarks G l m`, by the matching); the weights are the ramification multiplicities, so
no unramifiedness hypothesis is needed. -/
def mkAvg {F G : 𝕜[X]} {k l m : ℕ} (hl3 : 3 ≤ l) (hk3 : 3 ≤ k) (hm : 1 ≤ m)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hEeq : EqBA2.tmarks F k m = EqBA2.tmarks G l m) : M3A.Avg 𝕜 where
  E := EqBA2.tmarks F k m
  a := lvl F m k
  b := lvl G m l
  p := fun t => ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)
  q := fun t => ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)
  k := k
  l := l
  M := 2 * (m : ℚ)
  hk := hk3
  hl := hl3
  hM := by
    have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    linarith
  hp := by
    intro t ht
    have ht0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    have h := (lvl_spec hm ht0 ((mem_tmarks_iff hm hF).mp ht)).2.2
    have hpos := (rootMultiplicity_pos (LTr.pencil_ne_zero hm hF _)).mpr h
    exact_mod_cast hpos
  hq := by
    intro t ht
    have ht0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    have h := (lvl_spec hm ht0 ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).2.2
    have hpos := (rootMultiplicity_pos (LTr.pencil_ne_zero hm hG _)).mpr h
    exact_mod_cast hpos
  ha := fun t ht =>
    ⟨(lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht) ((mem_tmarks_iff hm hF).mp ht)).1,
     (lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht) ((mem_tmarks_iff hm hF).mp ht)).2.1⟩
  hb := fun t ht =>
    ⟨(lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht)
        ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).1,
     (lvl_spec hm (ne_zero_of_mem_tmarks hm hF hF0 ht)
        ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))).2.1⟩
  hfa := by
    intro i hi1 hik
    have h := sum_filter_moment hm hF hF0 hi1 hik (fun _ => (1 : ℚ))
    simp only [mul_one] at h
    rw [h, Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hF, nsmul_eq_mul, mul_one]
    push_cast
    ring
  hfb := by
    intro j hj1 hjl
    rw [hEeq]
    have h := sum_filter_moment hm hG hG0 hj1 hjl (fun _ => (1 : ℚ))
    simp only [mul_one] at h
    rw [h, Multiset.map_const', Multiset.sum_replicate, LTr.fib_card hm hG, nsmul_eq_mul, mul_one]
    push_cast
    ring

/-! ### The main generic theorem -/

/-- **Venkat §4.8 over a generic field.**  The two-pole pencil with equal per-pole orders and
exactly matching marked sets produces a monic quadratic `U` and a quadratic `W` with
`U(F/X^m) = W(G/X^m)`, in the cleared form `conicClear`.  The hypothesis `hsq` is the single piece
of realness the step needs: a rational number equal to the square of `(r₊² - r₋²)/(2r₊r₋)` — which
is real because `r₊`, `r₋` are — is nonnegative. -/
theorem conic_of_matching {F G : 𝕜[X]} {k l m : ℕ} (hl : 3 ≤ l) (hk : l ≤ k)
    (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Finset.Icc 1 l, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hsq : ∀ q : ℚ, (q : 𝕜) =
        (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
          / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 → 0 ≤ q) :
    ∃ U W : 𝕜[X], U.Monic ∧ U.natDegree = 2 ∧ W.natDegree = 2 ∧
      M3.conicClear m U F = M3.conicClear m W G := by
  classical
  have hk3 : 3 ≤ k := le_trans hl hk
  have hra : F.leadingCoeff ≠ 0 := LTr.lc_ne_zero hm hF
  have hrc : G.leadingCoeff ≠ 0 := LTr.lc_ne_zero hm hG
  have hFc : F.coeff (2 * m) = F.leadingCoeff := by rw [leadingCoeff, hF]
  have hGc : G.coeff (2 * m) = G.leadingCoeff := by rw [leadingCoeff, hG]
  have hmne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2mne : (2 * (m : 𝕜)) ≠ 0 := mul_ne_zero two_ne_zero hmne
  -- the two marked sets agree
  have hEeq : EqBA2.tmarks F k m = EqBA2.tmarks G l m := by
    have hprod : ∀ (P : 𝕜[X]) (N : ℕ) (t : 𝕜),
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ (LTr.pencil P m (i : 𝕜)).eval t = 0)
          ↔ (∏ i ∈ Finset.Icc 1 N, (P.eval t + (i : 𝕜) * t ^ m)) = 0 := by
      intro P N t
      rw [Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        exact ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [← LTr.eval_pencil]; exact h3⟩
      · rintro ⟨i, hi, h3⟩
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
        exact ⟨i, h1, h2, by rw [LTr.eval_pencil]; exact h3⟩
    ext t
    by_cases ht0 : t = 0
    · subst ht0
      constructor
      · intro h; exact absurd h (EqBA2.zero_notMem_tmarks hm hF hF0 k)
      · intro h; exact absurd h (EqBA2.zero_notMem_tmarks hm hG hG0 l)
    · rw [mem_tmarks_iff hm hF, mem_tmarks_iff hm hG, hprod F k t, hprod G l t, hmatch t ht0]
  -- the averaging system
  obtain ⟨A, hAE, hAa, hAb, hAp, hAq, hAk, hAl, hAM⟩ :
      ∃ A : M3A.Avg 𝕜, A.E = EqBA2.tmarks F k m ∧ A.a = lvl F m k ∧ A.b = lvl G m l ∧
        A.p = (fun t => ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)) ∧
        A.q = (fun t => ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)) ∧
        A.k = k ∧ A.l = l ∧ A.M = 2 * (m : ℚ) :=
    ⟨mkAvg hl hk3 hm hF hG hF0 hG0 hEeq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSval : ∀ (w : ℕ → ℚ) (i : ℕ), A.S w i
      = (∑ t ∈ (EqBA2.tmarks F k m).filter (fun t => lvl F m k t = i),
          ((rootMultiplicity t (LTr.pencil F m ((lvl F m k t : ℕ) : 𝕜)) : ℕ) : ℚ)
            * w (lvl G m l t)) / (2 * (m : ℚ)) := by
    intro w i
    simp only [M3A.Avg.S, hAE, hAa, hAb, hAp, hAM]
  have hTval : ∀ (v : ℕ → ℚ) (j : ℕ), A.T v j
      = (∑ t ∈ (EqBA2.tmarks G l m).filter (fun t => lvl G m l t = j),
          ((rootMultiplicity t (LTr.pencil G m ((lvl G m l t : ℕ) : 𝕜)) : ℕ) : ℚ)
            * v (lvl F m k t)) / (2 * (m : ℚ)) := by
    intro v j
    simp only [M3A.Avg.T, hAE, hAa, hAb, hAq, hAM, hEeq]
  -- every marked point of one side is marked on the other
  have hmkG : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t ∈ LTr.fib F m ((i : ℕ) : 𝕜),
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ l ∧ (LTr.pencil G m ((j : ℕ) : 𝕜)).eval t = 0 := by
    intro i hi1 hik t ht
    have hroot : (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hF _)).mp ht
    have htm : t ∈ EqBA2.tmarks F k m := (mem_tmarks_iff hm hF).mpr ⟨i, hi1, hik, hroot⟩
    exact (mem_tmarks_iff hm hG).mp (hEeq ▸ htm)
  have hmkF : ∀ j : ℕ, 1 ≤ j → j ≤ l → ∀ t ∈ LTr.fib G m ((j : ℕ) : 𝕜),
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (LTr.pencil F m ((i : ℕ) : 𝕜)).eval t = 0 := by
    intro j hj1 hjl t ht
    have hroot : (LTr.pencil G m ((j : ℕ) : 𝕜)).eval t = 0 :=
      (mem_roots (LTr.pencil_ne_zero hm hG _)).mp ht
    have htm : t ∈ EqBA2.tmarks G l m := (mem_tmarks_iff hm hG).mpr ⟨j, hj1, hjl, hroot⟩
    exact (mem_tmarks_iff hm hF).mp (hEeq ▸ htm)
  -- ### the four moments
  obtain ⟨u1, hu1⟩ := LTr.ltr_affine hm hF hF0 (A := G) (le_of_eq hG)
  have hu1' : ∀ x : 𝕜, LTr.ltr F m G m x
      = u1 + -(m : 𝕜) * (G.leadingCoeff / F.leadingCoeff + G.eval 0 / F.eval 0) * x := by
    intro x; rw [hu1 x, hGc, coeff_zero_eq_eval_zero]
  obtain ⟨b1, a1, z1, hb1, ha1, hz1, hS1'⟩ := quad_descend (𝕜 := 𝕜) (k := k) hk3
    (fun i => A.S M3A.lev1 i) (-u1 / (2 * (m : 𝕜)))
    ((G.leadingCoeff / F.leadingCoeff + G.eval 0 / F.eval 0) / 2) 0 (by
      intro i hi1 hik
      have e1 : A.S M3A.lev1 i
          = (((LTr.fib F m ((i : ℕ) : 𝕜)).map (fun t => ((lvl G m l t : ℕ) : ℚ))).sum)
              / (2 * (m : ℚ)) := by
        rw [hSval M3A.lev1 i]
        congr 1
        simpa using sum_filter_moment hm hF hF0 hi1 hik (fun t => ((lvl G m l t : ℕ) : ℚ))
      rw [e1, Rat.cast_div, moment_one_cast (G := G) (l := l) hm hF hF0 hm (hmkG i hi1 hik),
        hu1' ((i : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hz1' : z1 = 0 := Rat.cast_injective (α := 𝕜) (by rw [hz1]; simp)
  have hS1 : ∀ i, 1 ≤ i → i ≤ A.k → A.S M3A.lev1 i = b1 + a1 * (i : ℚ) := by
    intro i hi1 hik
    rw [hAk] at hik
    have h := hS1' i hi1 hik
    rw [hz1'] at h
    simpa using h
  have hG2deg : (G ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    rw [hG]; omega
  obtain ⟨u2, v2, hu2⟩ := LTr.ltr_quadratic hm hF hF0 (A := G ^ 2) hG2deg
  have hG2top : (G ^ 2).coeff (4 * m) = G.leadingCoeff ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hG) (le_of_eq hG), hGc, sq]
  have hG2zero : (G ^ 2).coeff 0 = (G.eval 0) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_zero_eq_eval_zero, sq]
  have hu2' : ∀ x : 𝕜, LTr.ltr F m (G ^ 2) (2 * m) x
      = u2 + v2 * x
        + (m : 𝕜) * (G.leadingCoeff ^ 2 / F.leadingCoeff ^ 2
            + (G.eval 0) ^ 2 / (F.eval 0) ^ 2) * x ^ 2 := by
    intro x; rw [hu2 x, hG2top, hG2zero]
  obtain ⟨d1, c1, l1, hd1, hc1, hl1, hS2'⟩ := quad_descend (𝕜 := 𝕜) (k := k) hk3
    (fun i => A.S M3A.lev2 i) (u2 / (2 * (m : 𝕜))) (v2 / (2 * (m : 𝕜)))
    (((G.leadingCoeff / F.leadingCoeff) ^ 2 + (G.eval 0 / F.eval 0) ^ 2) / 2) (by
      intro i hi1 hik
      have e1 : A.S M3A.lev2 i
          = (((LTr.fib F m ((i : ℕ) : 𝕜)).map (fun t => ((lvl G m l t : ℕ) : ℚ) ^ 2)).sum)
              / (2 * (m : ℚ)) := by
        rw [hSval M3A.lev2 i]
        congr 1
        simpa using sum_filter_moment hm hF hF0 hi1 hik (fun t => ((lvl G m l t : ℕ) : ℚ) ^ 2)
      rw [e1, Rat.cast_div, moment_two_cast (G := G) (l := l) hm hF hF0 hm (hmkG i hi1 hik),
        hu2' ((i : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hS2 : ∀ i, 1 ≤ i → i ≤ A.k →
      A.S M3A.lev2 i = d1 + c1 * (i : ℚ) + l1 * (i : ℚ) ^ 2 := by
    intro i hi1 hik
    rw [hAk] at hik
    exact hS2' i hi1 hik
  -- the `T` side, by the same computation with `F` and `G` exchanged
  obtain ⟨w1, hw1⟩ := LTr.ltr_affine hm hG hG0 (A := F) (le_of_eq hF)
  have hw1' : ∀ x : 𝕜, LTr.ltr G m F m x
      = w1 + -(m : 𝕜) * (F.leadingCoeff / G.leadingCoeff + F.eval 0 / G.eval 0) * x := by
    intro x; rw [hw1 x, hFc, coeff_zero_eq_eval_zero]
  obtain ⟨b2, a2, z2, hb2, ha2, hz2, hT1'⟩ := quad_descend (𝕜 := 𝕜) (k := l) hl
    (fun j => A.T M3A.lev1 j) (-w1 / (2 * (m : 𝕜)))
    ((F.leadingCoeff / G.leadingCoeff + F.eval 0 / G.eval 0) / 2) 0 (by
      intro j hj1 hjl
      have e1 : A.T M3A.lev1 j
          = (((LTr.fib G m ((j : ℕ) : 𝕜)).map (fun t => ((lvl F m k t : ℕ) : ℚ))).sum)
              / (2 * (m : ℚ)) := by
        rw [hTval M3A.lev1 j]
        congr 1
        simpa using sum_filter_moment hm hG hG0 hj1 hjl (fun t => ((lvl F m k t : ℕ) : ℚ))
      rw [e1, Rat.cast_div, moment_one_cast (G := F) (l := k) hm hG hG0 hm (hmkF j hj1 hjl),
        hw1' ((j : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hz2' : z2 = 0 := Rat.cast_injective (α := 𝕜) (by rw [hz2]; simp)
  have hT1 : ∀ j, 1 ≤ j → j ≤ A.l → A.T M3A.lev1 j = b2 + a2 * (j : ℚ) := by
    intro j hj1 hjl
    rw [hAl] at hjl
    have h := hT1' j hj1 hjl
    rw [hz2'] at h
    simpa using h
  have hF2deg : (F ^ 2).natDegree ≤ 4 * m := by
    refine natDegree_pow_le.trans ?_
    rw [hF]; omega
  obtain ⟨w2, x2, hw2⟩ := LTr.ltr_quadratic hm hG hG0 (A := F ^ 2) hF2deg
  have hF2top : (F ^ 2).coeff (4 * m) = F.leadingCoeff ^ 2 := by
    rw [sq, show 4 * m = 2 * m + 2 * m from by omega,
      coeff_mul_add_eq_of_natDegree_le (le_of_eq hF) (le_of_eq hF), hFc, sq]
  have hF2zero : (F ^ 2).coeff 0 = (F.eval 0) ^ 2 := by
    rw [sq, mul_coeff_zero, coeff_zero_eq_eval_zero, sq]
  have hw2' : ∀ x : 𝕜, LTr.ltr G m (F ^ 2) (2 * m) x
      = w2 + x2 * x
        + (m : 𝕜) * (F.leadingCoeff ^ 2 / G.leadingCoeff ^ 2
            + (F.eval 0) ^ 2 / (G.eval 0) ^ 2) * x ^ 2 := by
    intro x; rw [hw2 x, hF2top, hF2zero]
  obtain ⟨d2, c2, l2, hd2, hc2, hl2, hT2'⟩ := quad_descend (𝕜 := 𝕜) (k := l) hl
    (fun j => A.T M3A.lev2 j) (w2 / (2 * (m : 𝕜))) (x2 / (2 * (m : 𝕜)))
    (((F.leadingCoeff / G.leadingCoeff) ^ 2 + (F.eval 0 / G.eval 0) ^ 2) / 2) (by
      intro j hj1 hjl
      have e1 : A.T M3A.lev2 j
          = (((LTr.fib G m ((j : ℕ) : 𝕜)).map (fun t => ((lvl F m k t : ℕ) : ℚ) ^ 2)).sum)
              / (2 * (m : ℚ)) := by
        rw [hTval M3A.lev2 j]
        congr 1
        simpa using sum_filter_moment hm hG hG0 hj1 hjl (fun t => ((lvl F m k t : ℕ) : ℚ) ^ 2)
      rw [e1, Rat.cast_div, moment_two_cast (G := F) (l := k) hm hG hG0 hm (hmkF j hj1 hjl),
        hw2' ((j : ℕ) : 𝕜)]
      push_cast
      field_simp
      try ring)
  have hT2 : ∀ j, 1 ≤ j → j ≤ A.l →
      A.T M3A.lev2 j = d2 + c2 * (j : ℚ) + l2 * (j : ℚ) ^ 2 := by
    intro j hj1 hjl
    rw [hAl] at hjl
    exact hT2' j hj1 hjl
  -- ### `λ ≤ 1`, and `λ = 1` from realness
  obtain ⟨hlamle, hcond⟩ := A.main hS1 hS2 hT1 hT2
  have hzsq : ((l1 * l2 - 1 : ℚ) : 𝕜)
      = (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
          / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 := by
    push_cast
    rw [hl1, hl2]
    field_simp
    ring
  have hlam1 : l1 * l2 = 1 := by
    have h0 := hsq (l1 * l2 - 1) hzsq
    linarith
  have hz : (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
      / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) = 0 := by
    have h2 : (((G.leadingCoeff / F.leadingCoeff) ^ 2 - (G.eval 0 / F.eval 0) ^ 2)
        / (2 * (G.leadingCoeff / F.leadingCoeff) * (G.eval 0 / F.eval 0))) ^ 2 = 0 := by
      rw [← hzsq, hlam1]; simp
    exact (pow_eq_zero_iff (two_ne_zero)).mp h2
  have hAB : (G.leadingCoeff / F.leadingCoeff) ^ 2 = (G.eval 0 / F.eval 0) ^ 2 := by
    rcases div_eq_zero_iff.mp hz with h | h
    · linear_combination h
    · exact absurd h (by
        refine mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hrc hra)) (div_ne_zero hG0 hF0))
  have hABinv : (F.leadingCoeff / G.leadingCoeff) ^ 2 = (F.eval 0 / G.eval 0) ^ 2 := by
    have e1 : ((G.leadingCoeff / F.leadingCoeff) ^ 2)⁻¹ = (F.leadingCoeff / G.leadingCoeff) ^ 2 := by
      rw [← inv_pow, inv_div]
    have e2 : ((G.eval 0 / F.eval 0) ^ 2)⁻¹ = (F.eval 0 / G.eval 0) ^ 2 := by
      rw [← inv_pow, inv_div]
    rw [← e1, ← e2, hAB]
  have hl2val : ((l2 : ℚ) : 𝕜) = (F.leadingCoeff / G.leadingCoeff) ^ 2 := by
    rw [hl2, ← hABinv]; ring
  have hl2ne : ((l2 : ℚ) : 𝕜) ≠ 0 := by
    rw [hl2val]
    exact pow_ne_zero _ (div_ne_zero hra hrc)
  have hcoefftop : F.leadingCoeff ^ 2 = ((l2 : ℚ) : 𝕜) * G.leadingCoeff ^ 2 := by
    rw [hl2val, div_pow]
    field_simp
  -- ### the two polynomials, in the value coordinate (`U'.comp (-X)`)
  obtain ⟨g, hgpt⟩ := hcond hlam1
  refine ⟨qp 1 (-(g : 𝕜)) 0,
    qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
      (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜)),
    qp_monic _ _, qp_natDegree one_ne_zero _ _, qp_natDegree hl2ne _ _, ?_⟩
  have hpt : ∀ t ∈ EqBA2.tmarks F k m,
      (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F).eval t
        = (M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).eval t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_tmarks hm hF hF0 ht
    rw [M3.conicClear_eval m (qp_natDegree_le _ _ _) F ht0,
      M3.conicClear_eval m (qp_natDegree_le _ _ _) G ht0]
    congr 1
    rw [qp_eval, qp_eval]
    have hiF := level_cast (G := F) (n := m) (l := k) hm ht0 ((mem_tmarks_iff hm hF).mp ht)
    have hjG := level_cast (G := G) (n := m) (l := l) hm ht0
      ((mem_tmarks_iff hm hG).mp (hEeq ▸ ht))
    have hgq := hgpt t (hAE ▸ ht)
    rw [hAa, hAb] at hgq
    have hgk : ((lvl F m k t : ℕ) : 𝕜) ^ 2 + (g : 𝕜) * ((lvl F m k t : ℕ) : 𝕜)
        = ((l2 : ℚ) : 𝕜) * ((lvl G m l t : ℕ) : 𝕜) ^ 2
          + (((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)) * ((lvl G m l t : ℕ) : 𝕜)
          + (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜)) := by
      have h := congrArg (fun r : ℚ => (r : 𝕜)) hgq
      push_cast at h
      push_cast
      linear_combination h
    rw [hiF, hjG] at hgk
    linear_combination hgk
  -- ### the zero/pole count
  have hzero : M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
      - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
          (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G = 0 := by
    by_contra hne
    have hdeg : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).natDegree ≤ 4 * m :=
      (natDegree_sub_le _ _).trans
        (max_le (conicClear_natDegree_le hF _) (conicClear_natDegree_le hG _))
    have hctop : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).coeff (4 * m) = 0 := by
      rw [coeff_sub, conicClear_coeff_top hm hF, conicClear_coeff_top hm hG, qp_coeff_two,
        qp_coeff_two, hFc, hGc, one_mul, sub_eq_zero]
      exact hcoefftop
    have hdeg' : (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
        - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
            (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).natDegree < 4 * m := by
      rcases lt_or_eq_of_le hdeg with h | h
      · exact h
      · exact absurd (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h, hctop])) hne
    have hsub : EqBA2.tmarks F k m
        ⊆ (M3.conicClear m (qp 1 (-(g : 𝕜)) 0) F
            - M3.conicClear m (qp ((l2 : ℚ) : 𝕜) (-(((c2 : ℚ) : 𝕜) + (g : 𝕜) * ((a2 : ℚ) : 𝕜)))
                (((d2 : ℚ) : 𝕜) + (g : 𝕜) * ((b2 : ℚ) : 𝕜))) G).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, sub_eq_zero]
      exact hpt t ht
    have hcard : (EqBA2.tmarks F k m).card ≤ _ :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (card_roots' _))
    have hbig := tmarks_card_ge (F := F) (m := m) (k := k) hm hF hF0
    have h3 : 2 * m * 3 ≤ 2 * m * k := Nat.mul_le_mul_left _ hk3
    omega
  exact sub_eq_zero.mp hzero

end JSP773.EqB.M3F
