import JSP773.DTwoPoleCore
import JSP773.DGlobal

/-!
# Appendix D §1, two-pole (Laurent) case

Here `f = F / X^m` and `g = G / X^n` with `deg F = 2m`, `deg G = 2n`, `F(0) ≠ 0`, `G(0) ≠ 0`:
both have a pole of order `m` (resp. `n`) at `0` and at `∞`. Clearing denominators turns

* the derivative `f'` into `derL F m = X F' - m F` (degree `2m` again), and
* the grid product `P(f) = ∏ (f - x_i)` into `gridL xs F m k = ∏ (F - x_i X^m)`,

and the two sides of condition (3) are balanced by the extra factors `X^{m(k-1)}`, `X^{n(ℓ-1)}`
in `alphaL`, `betaL`: with those, the value `μ = α'/β'` at a common mark is *exactly* the same
`cA e Q'(y_j) / (cB d P'(x_i))` as in the one-pole case, so condition (3) is unchanged.

Since both poles are at `0` and `∞` on both sides, the marked preimages coincide exactly
(no lone mark), which replaces the prefactor `(X - t*)^{w-1}` of the one-pole case by the
uniform power `X^U`, `U = m A + n B + m k x + n ℓ y`.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜] {xs ys : ℕ → 𝕜}

/-- Cleared derivative: `f' = derL F m / X^{m+1}` for `f = F / X^m`. -/
def derL (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

/-- Cleared grid product: `P(f) = gridL xs F m k / X^{mk}`. -/
def gridL (xs : ℕ → 𝕜) (F : 𝕜[X]) (m k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (F - C (xs i) * X ^ m)

def alphaL (cA : 𝕜) (ys : ℕ → 𝕜) (F G : 𝕜[X]) (m n k ℓ : ℕ) : 𝕜[X] :=
  C cA * derL F m * gridL ys G n ℓ * X ^ (m * (k - 1))

def betaL (cB : 𝕜) (xs : ℕ → 𝕜) (F G : 𝕜[X]) (m n k ℓ : ℕ) : 𝕜[X] :=
  C cB * derL G n * gridL xs F m k * X ^ (n * (ℓ - 1))

def DenL (xs ys : ℕ → 𝕜) (F G : 𝕜[X]) (k ℓ m n w x y : ℕ) : 𝕜[X] :=
  gridL xs F m k ^ (w - x) * gridL ys G n ℓ ^ (w - y)

/-! ### Factors of the grid -/

lemma factorL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (c : 𝕜) :
    F - C c * X ^ m ≠ 0 := by
  intro h
  apply hF0
  have := congrArg (eval 0) h
  simpa [zero_pow (by omega : m ≠ 0)] using this

lemma gridL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ) :
    gridL xs F m k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => factorL_ne_zero hm hF0 _

lemma eval_gridL_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (xs : ℕ → 𝕜) (k : ℕ) :
    (gridL xs F m k).eval 0 = F.eval 0 ^ k := by
  rw [gridL, eval_prod]
  simp [zero_pow (by omega : m ≠ 0)]

lemma natDegree_factorL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    (F - C c * X ^ m).natDegree = 2 * m := by
  have h : (C c * X ^ m).natDegree < F.natDegree := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le c _).trans (le_of_eq (natDegree_X_pow m))) ?_
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h, hF]

lemma natDegree_gridL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ) :
    (gridL xs F m k).natDegree = k * (2 * m) := by
  rw [gridL, natDegree_prod _ _ fun i _ => factorL_ne_zero hm hF0 _]
  simp [natDegree_factorL hm hF]

lemma gridL_split {F : 𝕜[X]} {m k i : ℕ} (hi : i < k) (xs : ℕ → 𝕜) :
    gridL xs F m k = (F - C (xs i) * X ^ m) * ∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m) :=
  (mul_prod_erase _ (fun i' : ℕ => F - C (xs i') * X ^ m) (mem_range.mpr hi)).symm

lemma eval_restL {F : 𝕜[X]} {m k i : ℕ} (hi : i < k) {xs : ℕ → 𝕜} {τ : 𝕜}
    (h : F.eval τ = xs i * τ ^ m) :
    (∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m)).eval τ = dPg xs k i * τ ^ (m * (k - 1)) := by
  rw [eval_prod]
  have e : ∀ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m).eval τ = (xs i - xs i') * τ ^ m := by
    intro i' _; simp [h]; ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_const, card_erase_of_mem (mem_range.mpr hi),
    card_range, dPg, ← pow_mul, mul_comm m (k - 1), pow_mul]

lemma eval_gridL_eq_zero_iff {F : 𝕜[X]} {m k : ℕ} {xs : ℕ → 𝕜} {τ : 𝕜} :
    (gridL xs F m k).eval τ = 0 ↔ ∃ i < k, (F - C (xs i) * X ^ m).eval τ = 0 := by
  rw [gridL, eval_prod, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, mem_range.mp hi, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, mem_range.mpr hi, h⟩

lemma multL_grid_sum {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) (xs : ℕ → 𝕜) (k : ℕ)
    (t : 𝕜) : rootMultiplicity t (gridL xs F m k) =
      ∑ i ∈ range k, rootMultiplicity t (F - C (xs i) * X ^ m) := by
  induction k with
  | zero => simp [gridL]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridL, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridL_ne_zero hm hF0 xs k) (factorL_ne_zero hm hF0 _)

/-- At `τ ≠ 0` at most one grid level can be met, so the grid's multiplicity is that level's. -/
lemma multL_grid_eq {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {xs : ℕ → 𝕜} (hxs : Set.InjOn xs (range k : Set ℕ)) {τ : 𝕜} (hτ : τ ≠ 0)
    {i : ℕ} (hi : i < k) (hfi : F.eval τ = xs i * τ ^ m) :
    rootMultiplicity τ (gridL xs F m k) = rootMultiplicity τ (F - C (xs i) * X ^ m) := by
  rw [multL_grid_sum hm hF0, sum_eq_single i]
  · intro i' hi' hne
    have hval : (F - C (xs i') * X ^ m).eval τ ≠ 0 := by
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hfi]
      rw [show xs i * τ ^ m - xs i' * τ ^ m = (xs i - xs i') * τ ^ m by ring]
      exact mul_ne_zero (sub_ne_zero.mpr fun h =>
        hne (hxs (by simpa using hi') (by simpa using hi) h.symm)) (pow_ne_zero _ hτ)
    exact rootMultiplicity_eq_zero (by simpa [IsRoot] using hval)
  · intro h; exact absurd (mem_range.mpr hi) h

lemma multL_grid_zero {F : 𝕜[X]} {m k : ℕ} (hm : 1 ≤ m) (hF0 : F.eval 0 ≠ 0) {xs : ℕ → 𝕜} {τ : 𝕜}
    (h : (gridL xs F m k).eval τ ≠ 0) : rootMultiplicity τ (gridL xs F m k) = 0 :=
  rootMultiplicity_eq_zero (by simpa [IsRoot] using h)

/-! ### The cleared derivative -/

lemma derL_sub {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    X * derivative (F - C c * X ^ m) - C (m : 𝕜) * (F - C c * X ^ m) = derL F m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [derL, derivative_sub, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
  push_cast
  ring

/-- Writing `F - c X^m = (X - τ)^{q+1} u` gives
`derL F m = (X - τ)^q ((q+1) X u + (X - τ)(X u' - m u))`. -/
lemma derL_of_factor {F u : 𝕜[X]} {τ c : 𝕜} {q m : ℕ} (hm : 1 ≤ m)
    (hu : F - C c * X ^ m = (X - C τ) ^ (q + 1) * u) :
    derL F m = (X - C τ) ^ q *
      (C ((q : 𝕜) + 1) * X * u + (X - C τ) * (X * derivative u - C (m : 𝕜) * u)) := by
  rw [← derL_sub hm c, hu, derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one]
  simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
  ring

lemma natDegree_derL_le {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (derL F m).natDegree ≤ 2 * m := by
  have h1 : (X * derivative F).natDegree ≤ 2 * m := by
    have h2 : (derivative F).natDegree ≤ F.natDegree - 1 := natDegree_derivative_le F
    have h3 : (X * derivative F).natDegree ≤ (X : 𝕜[X]).natDegree + (derivative F).natDegree :=
      natDegree_mul_le
    rw [natDegree_X] at h3
    omega
  have h4 : (C (m : 𝕜) * F).natDegree ≤ 2 * m := by
    refine (natDegree_C_mul_le _ _).trans ?_
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h4)

lemma coeff_derL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (derL F m).coeff (2 * m) = (m : 𝕜) * F.leadingCoeff := by
  have h1 : (X * derivative F).coeff (2 * m) = (2 * m : ℕ) * F.coeff (2 * m) := by
    obtain ⟨t, ht⟩ : ∃ t, 2 * m = t + 1 := ⟨2 * m - 1, by omega⟩
    rw [ht, coeff_X_mul, coeff_derivative, ← ht]
    push_cast [ht]
    ring
  rw [derL, coeff_sub, h1, coeff_C_mul, leadingCoeff, hF]
  push_cast
  ring

lemma natDegree_derL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F ≠ 0) :
    (derL F m).natDegree = 2 * m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_derL_le hm hF) ?_
  rw [coeff_derL hm hF]
  exact mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (leadingCoeff_ne_zero.mpr hF0)

lemma derL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (hF0 : F ≠ 0) :
    derL F m ≠ 0 := by
  intro h
  have := coeff_derL hm hF (F := F)
  rw [h, coeff_zero] at this
  exact (mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) (leadingCoeff_ne_zero.mpr hF0))
    this.symm

/-! ### Local regularity at a common mark -/

/-- Factor a root out of a nonzero polynomial. -/
lemma factor_root {p : 𝕜[X]} (hp : p ≠ 0) {τ : 𝕜} (hτ : p.eval τ = 0) :
    ∃ q u, rootMultiplicity τ p = q + 1 ∧ p = (X - C τ) ^ (q + 1) * u ∧ u.eval τ ≠ 0 := by
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp τ
  have hpos : 0 < rootMultiplicity τ p := (rootMultiplicity_pos hp).mpr (by simp [IsRoot, hτ])
  refine ⟨rootMultiplicity τ p - 1, u, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hpos]; exact hu
  · rwa [dvd_iff_isRoot, IsRoot] at hnd

/-- **Common marks, Laurent case.** Condition (3) at the level pair `(i, j)` makes `Φ♭` divisible
by the local part of `Den` at a common mark `τ ≠ 0`. The point `μ = α'/β'` is the same
`cA e Q'(y_j)/(cB d P'(x_i))` as in the one-pole case: the extra powers of `X` cancel because
`n(ℓ-1) + m(k-1)` occurs on both sides. -/
theorem commonL_dvd {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    {τ : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ)
    (hfi : F.eval τ = xs i * τ ^ m) (hgj : G.eval τ = ys j * τ ^ n)
    (hT : ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    (X - C τ) ^ ((w - x) * rootMultiplicity τ (F - C (xs i) * X ^ m) +
        (w - y) * rootMultiplicity τ (G - C (ys j) * X ^ n)) ∣
      PhiH R A B w F (X ^ m) G (X ^ n)
        (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  have hFfac : (F - C (xs i) * X ^ m).eval τ = 0 := by simp [hfi]
  have hGfac : (G - C (ys j) * X ^ n).eval τ = 0 := by simp [hgj]
  obtain ⟨q, u, hq, hu, hu0⟩ := factor_root (factorL_ne_zero hm hF0 (xs i)) hFfac
  obtain ⟨q', v, hq', hv, hv0⟩ := factor_root (factorL_ne_zero hn hG0 (ys j)) hGfac
  rw [hq, hq']
  set P := X - C τ
  set Rg := ∏ j' ∈ (range ℓ).erase j, (G - C (ys j') * X ^ n)
  set Sf := ∏ i' ∈ (range k).erase i, (F - C (xs i') * X ^ m)
  set α' := C cA * (C ((q : 𝕜) + 1) * X * u + P * (X * derivative u - C (m : 𝕜) * u)) * v * Rg *
    X ^ (m * (k - 1))
  set β' := C cB * (C ((q' : 𝕜) + 1) * X * v + P * (X * derivative v - C (n : 𝕜) * v)) * u * Sf *
    X ^ (n * (ℓ - 1))
  have hα : alphaL cA ys F G m n k ℓ = P ^ (q + q' + 1) * α' := by
    rw [alphaL, derL_of_factor hm hu, gridL_split (F := G) (m := n) hj ys, hv]; ring
  have hβ : betaL cB xs F G m n k ℓ = P ^ (q + q' + 1) * β' := by
    rw [betaL, derL_of_factor hn hv, gridL_split (F := F) (m := m) hi xs, hu]; ring
  have hdPk : dPg xs k i ≠ 0 := dPg_ne_zero hxs hi
  have hq1 : ((q : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hq1' : ((q' : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q'
  have hμ : P ∣ α' - C (cA * ((q + 1 : ℕ) : 𝕜) * dPg ys ℓ j /
      (cB * ((q' + 1 : ℕ) : 𝕜) * dPg xs k i)) * β' := by
    rw [dvd_iff_isRoot, IsRoot]
    simp only [α', β', P, eval_sub, eval_mul, eval_C, eval_add, eval_X, eval_pow, sub_self,
      zero_mul, add_zero, Rg, Sf, eval_restL hj hgj, eval_restL hi hfi]
    push_cast
    field_simp
    ring
  have hfu : F = (F - C (xs i) * X ^ m) + C (xs i) * X ^ m := by ring
  have hgv : G = (G - C (ys j) * X ^ n) + C (ys j) * X ^ n := by ring
  have key := localH_dvd (P := P) (x := x) (y := y) (f₁ := X ^ m) (g₁ := X ^ n)
    hR ⟨u, hu⟩ ⟨v, hv⟩ hα hβ hμ (hT (q + 1) (q' + 1) (by omega) (by omega))
  rw [← hfu, ← hgv] at key
  refine (pow_dvd_pow P ?_).trans key
  have k1 : (w - x) * (q + 1) + x * (q + 1) = w * (q + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hxw]
  have k2 : (w - y) * (q' + 1) + y * (q' + 1) = w * (q' + 1) := by
    rw [← add_mul, Nat.sub_add_cancel hyw]
  have k3 : (q + q' + 1) * w + w = w * (q + 1) + w * (q' + 1) := by ring
  have k4 : (q + 1) * x = x * (q + 1) := by ring
  have k5 : (q' + 1) * y = y * (q' + 1) := by ring
  rw [k4, k5]
  generalize (w - x) * (q + 1) = p1 at *
  generalize x * (q + 1) = p2 at *
  generalize w * (q + 1) = p3 at *
  generalize (w - y) * (q' + 1) = p4 at *
  generalize y * (q' + 1) = p5 at *
  generalize w * (q' + 1) = p6 at *
  generalize (q + q' + 1) * w = p7 at *
  omega

/-! ### Regularity of the Laurent differential -/

lemma rootMultiplicity_X_pow_zero (U : ℕ) : rootMultiplicity (0 : 𝕜) ((X : 𝕜[X]) ^ U) = U := by
  have h1 : rootMultiplicity (0 : 𝕜) (X : 𝕜[X]) = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : 𝕜))
  rw [rootMultiplicity_pow' X_ne_zero, h1, mul_one]

lemma rootMultiplicity_X_pow_ne {τ : 𝕜} (hτ : τ ≠ 0) (U : ℕ) :
    rootMultiplicity τ ((X : 𝕜[X]) ^ U) = 0 :=
  rootMultiplicity_eq_zero (by simp [IsRoot, hτ])

/-- **Regularity of the differential, Laurent case.** No lone marks (that is `hmatch`), so the
whole of `Den` divides `Φ♭` once the uniform power `X^U` is taken out. -/
theorem denL_dvd {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hXU : (X : 𝕜[X]) ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b') :
    DenL xs ys F G k ℓ m n w x y * X ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n)
    (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) with hΦ
  by_cases hq : Φ = 0
  · rw [hq]; exact dvd_zero _
  have hFg := gridL_ne_zero hm hF0 xs k
  have hGg := gridL_ne_zero hn hG0 ys ℓ
  have hDen : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hFg) (pow_ne_zero _ hGg)
  have hD : DenL xs ys F G k ℓ m n w x y * X ^ U ≠ 0 :=
    mul_ne_zero hDen (pow_ne_zero _ X_ne_zero)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := DenL xs ys F G k ℓ m n w x y * X ^ U) IsAlgClosed.card_roots_eq_natDegree]
  rw [C_mul_dvd (leadingCoeff_ne_zero.mpr hD), Multiset.prod_X_sub_C_dvd_iff_le_roots hq,
    Multiset.le_iff_count]
  intro τ
  rw [count_roots, count_roots, le_rootMultiplicity_iff hq, rootMultiplicity_mul hD, DenL,
    rootMultiplicity_mul hDen, rootMultiplicity_pow' hFg, rootMultiplicity_pow' hGg]
  by_cases hz : τ = 0
  · subst hz
    rw [multL_grid_zero hm hF0 (xs := xs) (by rw [eval_gridL_zero hm]; exact pow_ne_zero _ hF0),
      multL_grid_zero hn hG0 (xs := ys) (by rw [eval_gridL_zero hn]; exact pow_ne_zero _ hG0),
      rootMultiplicity_X_pow_zero]
    simpa using hXU
  · rw [rootMultiplicity_X_pow_ne hz, add_zero]
    by_cases hfm : (gridL xs F m k).eval τ = 0
    · obtain ⟨i, hi, hfi⟩ := eval_gridL_eq_zero_iff.mp hfm
      obtain ⟨j, hj, hgj⟩ := eval_gridL_eq_zero_iff.mp ((hmatch τ hz).mp hfm)
      have hfi' : F.eval τ = xs i * τ ^ m := by
        have h := hfi
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
        exact eq_of_sub_eq_zero h
      have hgj' : G.eval τ = ys j * τ ^ n := by
        have h := hgj
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
        exact eq_of_sub_eq_zero h
      rw [multL_grid_eq hm hF hF0 hxs hz hi hfi', multL_grid_eq hn hG hG0 hys hz hj hgj']
      exact commonL_dvd hm hn hF0 hG0 hxs hcB hR hxw hyw hi hj hfi' hgj' (hT i hi j hj)
    · have hgm : (gridL ys G n ℓ).eval τ ≠ 0 := fun h => hfm ((hmatch τ hz).mpr h)
      rw [multL_grid_zero hm hF0 hfm, multL_grid_zero hn hG0 hgm]
      simp

/-! ### Terms, degrees and the slack -/

/-- The monomial term `F^a (X^m)^{A-a} G^b (X^n)^{B-b} c_r α^r β^{w-r}` of `Φ♭`. -/
def termH (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) (p : ℕ × ℕ × ℕ) : 𝕜[X] :=
  (f₀ ^ p.1 * f₁ ^ (A - p.1)) * (g₀ ^ p.2.1 * g₁ ^ (B - p.2.1)) *
    (C ((R p.1 p.2.1).coeff p.2.2) * α ^ p.2.2 * β ^ (w - p.2.2))

lemma phiH_eq_sum (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f₀ f₁ g₀ g₁ α β : 𝕜[X]) :
    PhiH R A B w f₀ f₁ g₀ g₁ α β =
      ∑ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), termH R A B w f₀ f₁ g₀ g₁ α β p := by
  unfold PhiH
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [hom_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  rfl

lemma termH_eq_zero {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 = 0) : termH R A B w f₀ f₁ g₀ g₁ α β p = 0 := by
  simp [termH, hc]

lemma termH_ne_zero {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} (hf₀ : f₀ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) : termH R A B w f₀ f₁ g₀ g₁ α β p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)))
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ))

lemma natDegree_termH {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} {f₀ f₁ g₀ g₁ α β : 𝕜[X]} (hf₀ : f₀ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {p : ℕ × ℕ × ℕ}
    (hc : (R p.1 p.2.1).coeff p.2.2 ≠ 0) :
    (termH R A B w f₀ f₁ g₀ g₁ α β p).natDegree =
      p.1 * f₀.natDegree + (A - p.1) * f₁.natDegree +
        (p.2.1 * g₀.natDegree + (B - p.2.1) * g₁.natDegree) +
        (p.2.2 * α.natDegree + (w - p.2.2) * β.natDegree) := by
  rw [termH,
    natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)))
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ)),
    natDegree_mul (mul_ne_zero (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁))
      (mul_ne_zero (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁)),
    natDegree_mul (pow_ne_zero _ hf₀) (pow_ne_zero _ hf₁),
    natDegree_mul (pow_ne_zero _ hg₀) (pow_ne_zero _ hg₁),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hα)) (pow_ne_zero _ hβ),
    natDegree_C_mul hc]
  simp only [natDegree_pow]

lemma natDegree_alphaL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA : 𝕜} (hcA : cA ≠ 0) :
    (alphaL cA ys F G m n k ℓ).natDegree = 2 * m + ℓ * (2 * n) + m * (k - 1) := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  rw [alphaL, natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA)
      (derL_ne_zero hm hF hFne)) (gridL_ne_zero hn hG0 ys ℓ)) (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hcA) (derL_ne_zero hm hF hFne))
      (gridL_ne_zero hn hG0 ys ℓ), natDegree_C_mul hcA, natDegree_derL hm hF hFne,
    natDegree_gridL hn hG hG0, natDegree_X_pow]

lemma natDegree_betaL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cB : 𝕜} (hcB : cB ≠ 0) :
    (betaL cB xs F G m n k ℓ).natDegree = 2 * n + k * (2 * m) + n * (ℓ - 1) := by
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  rw [betaL, natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB)
      (derL_ne_zero hn hG hGne)) (gridL_ne_zero hm hF0 xs k)) (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr hcB) (derL_ne_zero hn hG hGne))
      (gridL_ne_zero hm hF0 xs k), natDegree_C_mul hcB, natDegree_derL hn hG hGne,
    natDegree_gridL hm hF hF0, natDegree_X_pow]

lemma alphaL_ne_zero {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cA : 𝕜} (hcA : cA ≠ 0) :
    alphaL cA ys F G m n k ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcA)
    (derL_ne_zero hm hF (fun h => hF0 (by simp [h])))) (gridL_ne_zero hn hG0 ys ℓ))
    (pow_ne_zero _ (X_ne_zero (R := 𝕜)))

lemma betaL_ne_zero {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {cB : 𝕜} (hcB : cB ≠ 0) :
    betaL cB xs F G m n k ℓ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hcB)
    (derL_ne_zero hn hG (fun h => hG0 (by simp [h])))) (gridL_ne_zero hm hF0 xs k))
    (pow_ne_zero _ (X_ne_zero (R := 𝕜)))

lemma natDegree_DenL {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n) (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (w x y : ℕ) :
    (DenL xs ys F G k ℓ m n w x y).natDegree = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) := by
  rw [DenL, natDegree_mul (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ)), natDegree_pow, natDegree_pow,
    natDegree_gridL hm hF hF0, natDegree_gridL hn hG hG0]

/-- Exponent of the term `(a, b, r)` of `Φ♭`. -/
def expoH (k ℓ m n A B w : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * (2 * m) + (A - p.1) * m + (p.2.1 * (2 * n) + (B - p.2.1) * n) +
    (p.2.2 * (2 * m + ℓ * (2 * n) + m * (k - 1)) +
      (w - p.2.2) * (2 * n + k * (2 * m) + n * (ℓ - 1)))

/-- `X`-valuation of the term `(a, b, r)`: it is `U + m D`, so nonnegative slack gives `X^U`. -/
lemma valX_identityH {k ℓ m n A B w x y U : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hU : U = m * A + n * B + m * k * x + n * ℓ * y) {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B)
    (hr : p.2.2 ≤ w) :
    ((m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
        n * (ℓ - 1) * (w - p.2.2) : ℕ) : ℤ) = U + slack k ℓ m n w x y p := by
  simp only [slack, hU]
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hr, Nat.cast_sub hk,
    Nat.cast_sub hl]
  ring

/-- `deg(term) + m D = deg Den + U`: the Laurent analogue of `slack_identity`. -/
lemma slack_identityH {k ℓ m n A B w x y U : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B) (hr : p.2.2 ≤ w) :
    ((expoH k ℓ m n A B w p : ℕ) : ℤ) + slack k ℓ m n w x y p =
      (((w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U : ℕ) : ℤ) := by
  simp only [expoH, slack, hU]
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub hr, Nat.cast_sub hxw,
    Nat.cast_sub hyw, Nat.cast_sub hk, Nat.cast_sub hl]
  ring

lemma X_pow_dvd_termH {F G : 𝕜[X]} {k ℓ m n : ℕ} {cA cB : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    {p : ℕ × ℕ × ℕ} (ha : p.1 < A) (hb : p.2.1 < B) (hr : p.2.2 ≤ w)
    (hs : 0 ≤ slack k ℓ m n w x y p) :
    (X : 𝕜[X]) ^ U ∣ termH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) p := by
  have d1 : (X : 𝕜[X]) ^ (m * (A - p.1)) ∣ F ^ p.1 * (X ^ m) ^ (A - p.1) := by
    rw [← pow_mul]; exact dvd_mul_left _ _
  have d2 : (X : 𝕜[X]) ^ (n * (B - p.2.1)) ∣ G ^ p.2.1 * (X ^ n) ^ (B - p.2.1) := by
    rw [← pow_mul]; exact dvd_mul_left _ _
  have d3 : (X : 𝕜[X]) ^ (m * (k - 1) * p.2.2) ∣
      C ((R p.1 p.2.1).coeff p.2.2) * alphaL cA ys F G m n k ℓ ^ p.2.2 := by
    rw [pow_mul]
    exact ((pow_dvd_pow_of_dvd (by rw [alphaL]; exact dvd_mul_left _ _) _)).mul_left _
  have d4 : (X : 𝕜[X]) ^ (n * (ℓ - 1) * (w - p.2.2)) ∣
      betaL cB xs F G m n k ℓ ^ (w - p.2.2) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rw [betaL]; exact dvd_mul_left _ _) _
  have htot := mul_dvd_mul (mul_dvd_mul d1 d2) (mul_dvd_mul d3 d4)
  rw [← pow_add, ← pow_add, ← pow_add] at htot
  refine (pow_dvd_pow X ?_).trans htot
  have hid := valX_identityH (m := m) (n := n) (x := x) (y := y) hk hl hU ha hb hr
  have hge : (U : ℤ) ≤ ((m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
      n * (ℓ - 1) * (w - p.2.2) : ℕ) : ℤ) := by rw [hid]; linarith
  have hge' : U ≤ m * (A - p.1) + n * (B - p.2.1) + m * (k - 1) * p.2.2 +
      n * (ℓ - 1) * (w - p.2.2) := by exact_mod_cast hge
  omega

lemma X_pow_dvd_PhiH {F G : 𝕜[X]} {k ℓ m n : ℕ} {cA cB : 𝕜} {R : ℕ → ℕ → 𝕜[X]} {A B w x y U : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hU : U = m * A + n * B + m * k * x + n * ℓ * y)
    (hs : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 ≤ slack k ℓ m n w x y p) :
    (X : 𝕜[X]) ^ U ∣ PhiH R A B w F (X ^ m) G (X ^ n)
      (alphaL cA ys F G m n k ℓ) (betaL cB xs F G m n k ℓ) := by
  rw [phiH_eq_sum]
  refine dvd_sum fun p hp => ?_
  by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
  · rw [termH_eq_zero hc]; exact dvd_zero _
  · simp only [mem_product, mem_range] at hp
    exact X_pow_dvd_termH hk hl hU hp.1 hp.2.1 (by omega) (hs p (by simp [mem_product, mem_range]; omega) hc)

/-- **Appendix D §1, two-pole (Laurent) case.** Same shape as `no_unique_least_slack`: under
condition (3) at every pair of grid levels, with coinciding marked preimages (`hmatch`) and
positive slack (4) on every monomial of `R`, no monomial can be the unique one of least slack. -/
theorem no_unique_least_slack_two {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hxs : Set.InjOn xs (range k : Set ℕ)) (hys : Set.InjOn ys (range ℓ : Set ℕ))
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {R : ℕ → ℕ → 𝕜[X]} {A B w x y : ℕ}
    (hR : ∀ a b, (R a b).natDegree ≤ w) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL xs F m k).eval τ = 0 ↔ (gridL ys G n ℓ).eval τ = 0))
    (hT : ∀ i < k, ∀ j < ℓ, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cA * e * dPg ys ℓ j / (cB * d * dPg xs k i))) ^ (w - (e * (x + a') + d * (y + b'))) ∣
        shift R (xs i) (ys j) A B a' b')
    (hpos : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      0 < slack k ℓ m n w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ range A ×ˢ (range B ×ˢ range (w + 1)))
    (hc₀ : (R p₀.1 p₀.2.1).coeff p₀.2.2 ≠ 0)
    (huniq : ∀ p ∈ range A ×ˢ (range B ×ˢ range (w + 1)), p ≠ p₀ →
      (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
        slack k ℓ m n w x y p₀ < slack k ℓ m n w x y p) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by simp [h])
  have hGne : G ≠ 0 := fun h => hG0 (by simp [h])
  set S := range A ×ˢ (range B ×ˢ range (w + 1)) with hS
  set α := alphaL cA ys F G m n k ℓ with hαdef
  set β := betaL cB xs F G m n k ℓ with hβdef
  set U := m * A + n * B + m * k * x + n * ℓ * y with hU
  set Φ := PhiH R A B w F (X ^ m) G (X ^ n) α β with hΦdef
  have hαne : α ≠ 0 := alphaL_ne_zero hm hn hF hF0 hG0 hcA
  have hβne : β ≠ 0 := betaL_ne_zero hm hn hG hF0 hG0 hcB
  have hXm : (X : 𝕜[X]) ^ m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hXn : (X : 𝕜[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  have hrange : ∀ p ∈ S, p.1 < A ∧ p.2.1 < B ∧ p.2.2 ≤ w := fun p hp => by
    simp only [hS, mem_product, mem_range] at hp; omega
  -- degrees of the terms
  have hdegt : ∀ p ∈ S, (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      (termH R A B w F (X ^ m) G (X ^ n) α β p).natDegree = expoH k ℓ m n A B w p := by
    intro p _ hc
    rw [natDegree_termH hFne hXm hGne hXn hαne hβne hc, hF, hG, natDegree_X_pow, natDegree_X_pow,
      hαdef, hβdef, natDegree_alphaL hm hn hF hG hF0 hG0 hcA,
      natDegree_betaL hm hn hF hG hF0 hG0 hcB, expoH]
  obtain ⟨E₀, hE₀⟩ : ∃ E, E = expoH k ℓ m n A B w p₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (w - x) * (k * (2 * m)) + (w - y) * (ℓ * (2 * n)) + U := ⟨_, rfl⟩
  have hid : ∀ p ∈ S, ((expoH k ℓ m n A B w p : ℕ) : ℤ) + slack k ℓ m n w x y p = (D : ℤ) := by
    intro p hp
    obtain ⟨ha, hb, hr⟩ := hrange p hp
    rw [hD]
    exact slack_identityH hk hl hxw hyw hU ha hb hr
  have hlt : ∀ p ∈ S, p ≠ p₀ → (R p.1 p.2.1).coeff p.2.2 ≠ 0 →
      expoH k ℓ m n A B w p < E₀ := by
    intro p hp hne hc
    have h1 := hid p hp; have h2 := hid p₀ hp₀; have h3 := huniq p hp hne hc
    rw [← hE₀] at h2; push_cast at h1 h2; omega
  have hcoeff : Φ.coeff E₀ ≠ 0 := by
    rw [hΦdef, phiH_eq_sum, finset_sum_coeff, ← hS, sum_eq_single p₀]
    · rw [hE₀, ← hdegt p₀ hp₀ hc₀, coeff_natDegree, leadingCoeff_ne_zero]
      exact termH_ne_zero hFne hXm hGne hXn hαne hβne hc₀
    · intro p hp hne
      by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
      · rw [termH_eq_zero hc, coeff_zero]
      · apply coeff_eq_zero_of_natDegree_lt
        rw [hdegt p hp hc]
        exact hlt p hp hne hc
    · exact fun h => absurd hp₀ h
  have hdegle : Φ.natDegree ≤ E₀ := by
    rw [hΦdef, phiH_eq_sum, ← hS]
    refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    by_cases hc : (R p.1 p.2.1).coeff p.2.2 = 0
    · rw [termH_eq_zero hc, natDegree_zero]; exact Nat.zero_le _
    · rw [hdegt p hp hc]
      by_cases hpp : p = p₀
      · rw [hpp, hE₀]
      · exact (hlt p hp hpp hc).le
  have hdeg : Φ.natDegree = E₀ := natDegree_eq_of_le_of_coeff_ne_zero hdegle hcoeff
  have hΦ : Φ ≠ 0 := by intro h; rw [h, coeff_zero] at hcoeff; exact hcoeff rfl
  have hXU : (X : 𝕜[X]) ^ U ∣ Φ := by
    rw [hΦdef]
    exact X_pow_dvd_PhiH hk hl hU fun p hp hc => le_of_lt (hpos p hp hc)
  have hdvd := denL_dvd hm hn hF hG hF0 hG0 hxs hys hcB hR hxw hyw hmatch hXU hT
  have hDne : DenL xs ys F G k ℓ m n w x y * X ^ U ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))) (pow_ne_zero _ X_ne_zero)
  have hDenne : DenL xs ys F G k ℓ m n w x y ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (gridL_ne_zero hm hF0 xs k))
      (pow_ne_zero _ (gridL_ne_zero hn hG0 ys ℓ))
  have hle := natDegree_le_of_dvd hdvd hΦ
  rw [natDegree_mul hDenne (pow_ne_zero _ (X_ne_zero (R := 𝕜))),
    natDegree_DenL hm hn hF hG hF0 hG0, natDegree_X_pow, hdeg, ← hD] at hle
  have h2 := hid p₀ hp₀
  have h3 := hpos p₀ hp₀ hc₀
  rw [← hE₀] at h2
  push_cast at h2
  omega

end JSP773.DSec1
