import JSP773.EqBAM3ConicAr
import JSP773.OnePoleEqual

/-!
# Appendix A milestone M3: the two-pole conic endgame (`m = n`)

This file proves the **self-contained endgame** of M3: assuming the identity `U(f) = W(g)` with
`U, W` quadratic — which Venkat §4.8 produces from the fibre traces, and which is *not* proved
here — the two-pole situation with equal per-pole orders `m = n` is impossible.

## What is assumed, and in what form

With `f = F/X^m`, `g = G/X^n` the identity `U(f) = W(g)` is an identity of rational functions;
multiplying by `X^(2m)` (`deg U = deg W = 2`) it becomes the polynomial identity

  `U₂·F² + U₁·F·X^m + U₀·X^(2m) = W₂·G² + W₁·G·X^n + W₀·X^(2n)`,

which is `conicClear D.m U D.F = conicClear D.n W D.G` below (`conicClear_eval` checks that
`conicClear m U F` really is `X^(2m)·U(F/X^m)` at every `τ ≠ 0`).  `U` monic of degree `2` and
`W` of degree `2` are Venkat §4.8's output (`lc W = 1/r₊² ≠ 0`); `W.natDegree = 2` is in fact
forced by the rest (`deg F = 2m` makes the left side of degree `4m`), but it costs the upstream
half nothing, so it is assumed.  **Nothing else about `U, W` is assumed** — in particular not
that their coefficients are real: the midpoints `A₀, B₀` and the discriminant `L₀` come out of
`matching` and of `realF/realG` by themselves.

## The route (plan_A §3.2–§3.3, §8.4; Venkat §3.3 ported, Theorem 3.1 *not* cited)

**This deviates from the manuscript**: power-separation §1 sends the two-pole case `n = m` to
Venkat §4.8 → Theorem 4.1 → Bilu–Tichy.  Bilu–Tichy is **not used** here, and neither is Venkat's
Theorem 3.1 (whose own proof needs Siegel, which Mathlib lacks): the argument of Venkat §3.3 is
re-run inside `𝕜[X]` on our own parameter `t`.  Steps 1–5 below follow §3.3 line by line; steps
6–7 deviate from it in three places (all plan_A §8.4(ii)):
the root-of-unity step for `bc/(ad)` is not needed (the factorisation gives `bc = -ad` outright);
`L₀ = R(k)/R(ℓ)` is replaced by the *second largest* squares, which avoids the parity of the
spans; and the asymptotic `x/y → √L₀` is replaced by a single admissible pair.

1. Complete the square: `(F - A₀X^m)² - L₀(G - B₀X^m)² = γ·X^(2m)` (`complete_square`).
2. Comparing the `X^(4m)` coefficients gives `a² = L₀c²` (`a = lc F`, `c = lc G`), so
   `L₀ = (a/c)²`; choosing `s` with `s² = L₀` (and, after a sign flip, `a = s·c`) the factor
   `P₁ = (F - A₀X^m) - s(G - B₀X^m)` loses its top coefficient while `P₂` keeps `2a ≠ 0`.
3. `γ = 0`: then `P₁ = 0`, i.e. `G = αF + βX^m` is affine in `F`; excluded by `affine_core`
   (both `α = 1` and the reflection `α = -1`, cf. plan_A §8.4(i)).
4. `γ ≠ 0`: `natDegree P₁ + natDegree P₂ = 2m` forces `P₁ = C p` and `P₂ = C(γ/p)·X^(2m)`, i.e.
   **`F` and `G` are trinomials in `X^m`**: `f = A₀ + a u + b/u`, `g = B₀ + c u + d/u`
   (`u = t^m`), with `b·c = -(a·d)` *automatic* (plan_A §8.4(ii)).
5. The fibre involution `u ↦ b/(au)` fixes `f` and sends `g` to `2B₀ - g` (`invol`); by the
   *exact* matching this gives `2B₀ - H = H`, i.e. `B₀` is the midpoint of the `g`-block, and
   symmetrically for `A₀` (`midpoint_aux`).
6. Every marked level is linked to one on the other side (`link_aux`), and each linked pair
   satisfies `(v-A₀)² - L₀(h-B₀)² = γ` (`rel_of_id`).  Two such relations make `L₀` and `γ`
   *rational*; `L₀ > 0` then follows from `a, c` being real (the single use of `realF/realG`).
7. `EqB.M3.arith` finishes: the top two squares must correspond, giving `L₀ = (k-2)/(ℓ-2) ≥ 1`,
   and then one admissible pair with `x + k ≤ y` contradicts `0 < 2x+k+1 < 2y+ℓ+1`.

Venkat's Theorem 3.1 branch "one place at infinity" (§3.4) cannot arise: the quadratic form
`X² - L₀Y²` has `L₀ ≠ 0`, i.e. two distinct points at infinity.

## Where the hypotheses are used

* `hk : ℓ ≤ k` — in `arith` (`q(ℓ-2) = k-2` with `ℓ-2 ≤ k-2` gives `q ≥ 1`, and
  `(ℓ-1)² ≤ (k-1)²`), and in `affine_core` (`|α|(k-1) ≤ ℓ-1 ≤ k-1` forces `α = ±1`).
* the order relation `x + k ≤ y` — in `arith`'s last step and in `affine_core`'s last step.
  Both are indispensable: for `k < ℓ` one gets `L₀ < 1` and no contradiction, which is exactly
  where the genuine `(3,4)` Pell family of Venkat §1 lives.
* `hℓ : 3 ≤ ℓ` — so that the `g`-block has two distinct squares (`ℓ - 2 ≠ 0`).
* real coefficients — only for `0 < L₀` (`hreal`).
* **equal prime supports is not used** (the `infinite` field is consumed only through one of its
  points, and the prime-support component is discarded).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace JSP773.EqB

open Polynomial

namespace M3

section Generic

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [IsAlgClosed 𝕜]

/-! ### The cleared form of `U(F/X^m)` -/

/-- `conicClear m U F = X^(2m) · U(F/X^m)` for `U` of degree at most `2`. -/
def conicClear (m : ℕ) (U F : 𝕜[X]) : 𝕜[X] :=
  C (U.coeff 2) * F ^ 2 + C (U.coeff 1) * F * X ^ m + C (U.coeff 0) * X ^ (2 * m)

/-- `conicClear` is what its name says: at every `τ ≠ 0` it is `τ^(2m)·U(F(τ)/τ^m)`. -/
theorem conicClear_eval (m : ℕ) {U : 𝕜[X]} (hU : U.natDegree ≤ 2) (F : 𝕜[X]) {τ : 𝕜}
    (hτ : τ ≠ 0) :
    (conicClear m U F).eval τ = τ ^ (2 * m) * U.eval (F.eval τ / τ ^ m) := by
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ
  rw [eval_eq_sum_range' (n := 3) (by omega) (F.eval τ / τ ^ m)]
  simp only [conicClear, eval_add, eval_mul, eval_pow, eval_C, eval_X, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  rw [show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul]
  field_simp
  ring

/-- Conversely, a pointwise identity off `0` is a polynomial identity (a nonzero polynomial has
finitely many roots).  This is the bridge for composing with the `U(f) = W(g)` of Venkat §4.8,
which is produced as an identity of functions on the curve. -/
theorem conicClear_eq_of_eval {m n : ℕ} (U W F G : 𝕜[X])
    (h : ∀ τ : 𝕜, τ ≠ 0 → (conicClear m U F).eval τ = (conicClear n W G).eval τ) :
    conicClear m U F = conicClear n W G := by
  have hsub : (Set.univ \ {(0 : 𝕜)}) ⊆ {x : 𝕜 | (conicClear m U F - conicClear n W G).IsRoot x} := by
    intro τ hτ
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hτ
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, sub_eq_zero]
    exact h τ hτ
  have hinf := ((Set.infinite_univ (α := 𝕜)).diff (Set.finite_singleton 0)).mono hsub
  have := eq_zero_of_infinite_isRoot _ hinf
  linear_combination this

/-! ### Completing the square -/

/-- Completing the square in both variables.  The scalar hypotheses say `A = -u₁/2`,
`B = -w₁/(2w₂)` and `γ = (w₀ - w₁²/(4w₂)) - (u₀ - u₁²/4)`, written without division. -/
theorem complete_square {m : ℕ} {F G : 𝕜[X]} {u1 u0 w2 w1 w0 A B γ : 𝕜}
    (hA : A + A = -u1) (hB : w2 * B + w2 * B = -w1) (hγ : γ = w0 - u0 + A ^ 2 - w2 * B ^ 2)
    (h : F ^ 2 + C u1 * F * X ^ m + C u0 * X ^ (2 * m)
       = C w2 * G ^ 2 + C w1 * G * X ^ m + C w0 * X ^ (2 * m)) :
    (F - C A * X ^ m) ^ 2 - C w2 * (G - C B * X ^ m) ^ 2 = C γ * X ^ (2 * m) := by
  have hA' : C A + C A = - C u1 := by simpa using congrArg (C : 𝕜 → 𝕜[X]) hA
  have hB' : C w2 * C B + C w2 * C B = - C w1 := by
    simpa using congrArg (C : 𝕜 → 𝕜[X]) hB
  have hγ' : C γ = C w0 - C u0 + C A ^ 2 - C w2 * C B ^ 2 := by
    simpa using congrArg (C : 𝕜 → 𝕜[X]) hγ
  linear_combination h - (F * X ^ m) * hA' + (G * X ^ m) * hB' - X ^ (2 * m) * hγ'

/-! ### Small polynomial facts -/

/-- Every level of `f = F/X^m` is attained at some `τ ≠ 0`. -/
theorem exists_level_root {m : ℕ} (hm : 1 ≤ m) {P : 𝕜[X]} (h0 : P.eval 0 ≠ 0)
    (hc : P.coeff (2 * m) ≠ 0) (v : 𝕜) : ∃ τ : 𝕜, τ ≠ 0 ∧ P.eval τ = v * τ ^ m := by
  have hXm : (C v * X ^ m).coeff (2 * m) = 0 := by
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  have hRc : (P - C v * X ^ m).coeff (2 * m) ≠ 0 := by
    rwa [coeff_sub, hXm, sub_zero]
  have hnd : 0 < (P - C v * X ^ m).natDegree :=
    lt_of_lt_of_le (by omega) (le_natDegree_of_ne_zero hRc)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hnd).ne'
  have hv : P.eval τ = v * τ ^ m := by
    have := hτ
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_C, eval_X, sub_eq_zero] at this
    exact this
  refine ⟨τ, ?_, hv⟩
  rintro rfl
  exact h0 (by rw [hv, zero_pow (by omega : m ≠ 0), mul_zero])

/-- Subtracting `z·X^m` does not change the `X^(2m)`-coefficient. -/
theorem coeff_sub_shift {m : ℕ} (hm : 1 ≤ m) (z : 𝕜) (R : 𝕜[X]) :
    (R - C z * X ^ m).coeff (2 * m) = R.coeff (2 * m) := by
  rw [coeff_sub, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]

/-- … nor the degree, when that degree is `2m`. -/
theorem natDegree_sub_shift {m : ℕ} (hm : 1 ≤ m) (z : 𝕜) {R : 𝕜[X]} (hR : R.natDegree = 2 * m) :
    (R - C z * X ^ m).natDegree = 2 * m := by
  have hRne : R ≠ 0 := by rintro rfl; rw [natDegree_zero] at hR; omega
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · refine le_trans (natDegree_sub_le _ _) ?_
    simp only [max_le_iff, hR, le_refl, true_and]
    exact le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; omega)
  · rw [coeff_sub_shift hm, ← hR]
    exact mt leadingCoeff_eq_zero.mp hRne

/-- The marked product vanishes exactly at the marked levels. -/
theorem prod_level_eq_zero_iff (n m : ℕ) (P : 𝕜[X]) (τ : 𝕜) :
    (∏ i ∈ Finset.Icc 1 n, (P.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      ∃ i ∈ Finset.Icc 1 n, P.eval τ = -(i : 𝕜) * τ ^ m := by
  rw [Finset.prod_eq_zero_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- The conic relation at one parameter value. -/
theorem rel_of_id {m : ℕ} {F G : 𝕜[X]} {A₀ B₀ L γ : 𝕜}
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m))
    (τ v w : 𝕜) (hτ : τ ≠ 0) (hv : F.eval τ = v * τ ^ m) (hw : G.eval τ = w * τ ^ m) :
    (v - A₀) ^ 2 - L * (w - B₀) ^ 2 = γ := by
  have h := congrArg (Polynomial.eval τ) hid
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X] at h
  rw [hv, hw, show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
  have hτm : (τ ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hτ)
  refine mul_right_cancel₀ hτm ?_
  linear_combination h

/-- Each marked level on the `F`-side is linked to one on the `G`-side. -/
theorem link_aux {k ℓ m : ℕ} (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (haF : F.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (rel : 𝕜 → 𝕜 → Prop)
    (hrel : ∀ τ v w : 𝕜, τ ≠ 0 → F.eval τ = v * τ ^ m → G.eval τ = w * τ ^ m → rel v w)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ ℓ ∧ rel (-(i : 𝕜)) (-(j : 𝕜)) := by
  obtain ⟨τ, hτ0, hτ⟩ := exists_level_root hm hF0 haF (-(i : 𝕜))
  have hFz := (prod_level_eq_zero_iff k m F τ).mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hτ⟩
  obtain ⟨j, hj, hjv⟩ := (prod_level_eq_zero_iff ℓ m G τ).mp ((hmatch τ hτ0).mp hFz)
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hrel τ _ _ hτ0 hτ hjv⟩

/-! ### The fibre involution and the midpoint property -/

/-- The fibre involution `u ↦ b/(a u)` of `f = A + a u + b/u`: it fixes `f` and reflects `g`
in `B`.  (Venkat §3.3; `bc = -ad` is what makes the reflection exact.) -/
theorem invol {m : ℕ} (hm : 1 ≤ m) {F G : 𝕜[X]} {a b A c d B : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbc : b * c = -(a * d))
    (hFev : ∀ t : 𝕜, F.eval t = b + A * t ^ m + a * (t ^ m) ^ 2)
    (hGev : ∀ t : 𝕜, G.eval t = d + B * t ^ m + c * (t ^ m) ^ 2)
    {τ : 𝕜} (hτ : τ ≠ 0) :
    ∃ σ : 𝕜, σ ≠ 0 ∧ F.eval σ * τ ^ m = F.eval τ * σ ^ m ∧
      G.eval σ * τ ^ m + G.eval τ * σ ^ m = (B + B) * (τ ^ m * σ ^ m) := by
  have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (b / (a * τ ^ m)) (show 0 < m by omega)
  have hσm : σ ^ m ≠ 0 := by rw [hσ]; exact div_ne_zero hb (mul_ne_zero ha hτm)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hσm (by rw [zero_pow (by omega : m ≠ 0)])
  have hc : c = -(a * d) / b := by rw [eq_div_iff hb]; linear_combination hbc
  refine ⟨σ, hσ0, ?_, ?_⟩
  · rw [hFev, hFev, hσ]; field_simp; ring
  · rw [hGev, hGev, hσ, hc]; field_simp; ring

/-- The exact matching plus the involution force `B` to be the midpoint of the `g`-block
`{-1,…,-ℓ}`, i.e. `2B = -(ℓ+1)`. -/
theorem midpoint_aux {k ℓ m : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) {F G : 𝕜[X]} {a b A c d B : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hbc : b * c = -(a * d))
    (hFev : ∀ t : 𝕜, F.eval t = b + A * t ^ m + a * (t ^ m) ^ 2)
    (hGev : ∀ t : 𝕜, G.eval t = d + B * t ^ m + c * (t ^ m) ^ 2)
    (hG0 : G.eval 0 ≠ 0) (hGc : G.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0)) :
    B + B = -((ℓ : 𝕜) + 1) := by
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ →
      ∃ j' : ℕ, 1 ≤ j' ∧ j' ≤ ℓ ∧ B + B + (j : 𝕜) = -(j' : 𝕜) := by
    intro j hj1 hj2
    obtain ⟨τ, hτ0, hτ⟩ := exists_level_root hm hG0 hGc (-(j : 𝕜))
    have hτm : τ ^ m ≠ 0 := pow_ne_zero _ hτ0
    have hGz := (prod_level_eq_zero_iff ℓ m G τ).mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hτ⟩
    obtain ⟨i, hi, hiv⟩ := (prod_level_eq_zero_iff k m F τ).mp ((hmatch τ hτ0).mpr hGz)
    obtain ⟨σ, hσ0, e1, e2⟩ := invol hm ha hb hbc hFev hGev hτ0
    have hσm : σ ^ m ≠ 0 := pow_ne_zero _ hσ0
    have hFσ : F.eval σ = -(i : 𝕜) * σ ^ m := by
      refine mul_right_cancel₀ hτm ?_
      rw [e1, hiv]; ring
    have hFz := (prod_level_eq_zero_iff k m F σ).mpr ⟨i, hi, hFσ⟩
    obtain ⟨j', hj', hj'v⟩ := (prod_level_eq_zero_iff ℓ m G σ).mp ((hmatch σ hσ0).mp hFz)
    refine ⟨j', (Finset.mem_Icc.mp hj').1, (Finset.mem_Icc.mp hj').2, ?_⟩
    refine mul_right_cancel₀ (mul_ne_zero hτm hσm) ?_
    rw [hj'v, hτ] at e2
    linear_combination -e2
  obtain ⟨j₁, h1a, h1b, h1e⟩ := key 1 le_rfl hℓ
  obtain ⟨j₂, h2a, h2b, h2e⟩ := key ℓ hℓ le_rfl
  have hcast : ((1 + j₁ : ℕ) : 𝕜) = ((ℓ + j₂ : ℕ) : 𝕜) := by
    push_cast
    push_cast at h1e h2e
    linear_combination h1e - h2e
  have hnat : 1 + j₁ = ℓ + j₂ := Nat.cast_injective hcast
  have hj₁ : j₁ = ℓ := by omega
  subst hj₁
  push_cast at h1e
  linear_combination h1e

/-! ### The affine branch -/

/-- Two poles, `m = n`, `g` affine in `f`: impossible.  (plan_A §3.5(i), with the `X^m` factor
and the reflection `α = -1` of §8.4(i).) -/
theorem affine_core {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (haF : F.coeff (2 * m) ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    {α β : 𝕜} (hα : α ≠ 0) (hGev : ∀ τ : 𝕜, G.eval τ = α * F.eval τ + β * τ ^ m) : False := by
  have hrel : ∀ τ v w : 𝕜, τ ≠ 0 → F.eval τ = v * τ ^ m → G.eval τ = w * τ ^ m →
      α * v + β = w := by
    intro τ v w hτ hv hw
    refine mul_right_cancel₀ (pow_ne_zero m hτ) ?_
    rw [hGev τ, hv] at hw
    linear_combination hw
  have hlink := link_aux hm hF0 haF hmatch (fun v w => α * v + β = w) hrel
  obtain ⟨j₁, hj₁a, hj₁b, e₁⟩ := hlink 1 le_rfl (by omega)
  obtain ⟨j₂, hj₂a, hj₂b, e₂⟩ := hlink 2 (by omega) (by omega)
  obtain ⟨jk, hjka, hjkb, ek⟩ := hlink k (by omega) le_rfl
  push_cast at e₁ e₂ ek
  -- `α` is the integer `j₂ - j₁`
  have hαint : α = (((j₂ : ℤ) - j₁ : ℤ) : 𝕜) := by push_cast; linear_combination e₁ - e₂
  have hspan : ((((j₂ : ℤ) - j₁) * ((k : ℤ) - 1) : ℤ) : 𝕜) = (((jk : ℤ) - j₁ : ℤ) : 𝕜) := by
    push_cast
    push_cast at hαint
    linear_combination e₁ - ek - ((k : 𝕜) - 1) * hαint
  have hspanZ : ((j₂ : ℤ) - j₁) * ((k : ℤ) - 1) = (jk : ℤ) - j₁ := Int.cast_injective hspan
  have hne : (j₂ : ℤ) - j₁ ≠ 0 := by
    intro h
    exact hα (by rw [hαint, h]; simp)
  have hk3 : 3 ≤ k := le_trans hℓ hk
  have ht : (j₂ : ℤ) - j₁ = 1 ∨ (j₂ : ℤ) - j₁ = -1 := by
    rcases lt_trichotomy ((j₂ : ℤ) - j₁) 0 with h | h | h
    · right
      by_contra hc
      have h2 : (j₂ : ℤ) - j₁ ≤ -2 := by omega
      nlinarith [hspanZ, (by exact_mod_cast hjka : (1 : ℤ) ≤ jk),
        (by exact_mod_cast hj₁b : (j₁ : ℤ) ≤ ℓ), (by exact_mod_cast hk : (ℓ : ℤ) ≤ k),
        (by exact_mod_cast hℓ : (3 : ℤ) ≤ ℓ)]
    · exact absurd h hne
    · left
      by_contra hc
      have h2 : 2 ≤ (j₂ : ℤ) - j₁ := by omega
      nlinarith [hspanZ, (by exact_mod_cast hjkb : (jk : ℤ) ≤ ℓ),
        (by exact_mod_cast hj₁a : (1 : ℤ) ≤ j₁), (by exact_mod_cast hk : (ℓ : ℤ) ≤ k),
        (by exact_mod_cast hℓ : (3 : ℤ) ≤ ℓ)]
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy⟩ := hpt
  have hxy' := hrel τ x y hτ0 hx hy
  rcases ht with ht | ht
  · -- `α = 1`, hence `β = 0` and `g = f`
    have hα1 : α = 1 := by rw [hαint, ht]; simp
    rw [hα1, one_mul] at e₁ ek
    -- `jk = k - 1 + j₁ ≤ ℓ ≤ k` forces `j₁ = 1` and `β = 0`
    have hjkZ : ((jk : ℤ)) = (k : ℤ) - 1 + j₁ := by
      have : ((jk : ℕ) : 𝕜) = ((k : ℕ) : 𝕜) - 1 + ((j₁ : ℕ) : 𝕜) := by
        push_cast; linear_combination ek - e₁
      have h2 : (((jk : ℤ)) : 𝕜) = (((k : ℤ) - 1 + j₁ : ℤ) : 𝕜) := by push_cast; push_cast at this
                                                                      linear_combination this
      exact Int.cast_injective h2
    have hj1 : j₁ = 1 := by
      have := (by exact_mod_cast hjkb : (jk : ℤ) ≤ ℓ)
      have := (by exact_mod_cast hk : (ℓ : ℤ) ≤ k)
      have := (by exact_mod_cast hj₁a : (1 : ℤ) ≤ j₁)
      omega
    subst hj1
    have hβ : β = 0 := by push_cast at e₁; linear_combination e₁
    rw [hα1, hβ, one_mul, add_zero] at hxy'
    have : x = y := Nat.cast_injective hxy'
    omega
  · -- `α = -1`: the reflection, `y = -x - 1 - j₁ < 0`
    have hα1 : α = -1 := by rw [hαint, ht]; simp
    rw [hα1] at e₁ hxy'
    have hcast : ((y + x + 1 + j₁ : ℕ) : 𝕜) = ((0 : ℕ) : 𝕜) := by
      push_cast
      push_cast at e₁ hxy'
      linear_combination e₁ - hxy'
    have := Nat.cast_injective hcast
    omega

/-! ### The main endgame -/

/-- The core of M3 after the square has been completed and the square root `s` of `L` chosen
with `a = s·c`.  (Both sign choices are reduced to this one in `conic_core`.) -/
theorem core_aux {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * m)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    (hreal : ∀ q : ℚ, (F.coeff (2 * m)) ^ 2 = (q : 𝕜) * (G.coeff (2 * m)) ^ 2 → 0 < q)
    {A₀ B₀ L γ s : 𝕜} (hs : s ^ 2 = L)
    (htop : F.coeff (2 * m) = s * G.coeff (2 * m))
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m)) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  have hGne : G ≠ 0 := fun h => hG0 (by rw [h]; simp)
  set a := F.coeff (2 * m) with ha_def
  set c := G.coeff (2 * m) with hc_def
  have ha : a ≠ 0 := by
    rw [ha_def, ← hdF]; exact mt leadingCoeff_eq_zero.mp hFne
  have hc : c ≠ 0 := by
    rw [hc_def, ← hdG]; exact mt leadingCoeff_eq_zero.mp hGne
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [zero_mul] at htop; exact ha htop
  set P := F - C A₀ * X ^ m with hP_def
  set Q := G - C B₀ * X ^ m with hQ_def
  have hPc : P.coeff (2 * m) = a := coeff_sub_shift hm _ _
  have hQc : Q.coeff (2 * m) = c := coeff_sub_shift hm _ _
  have hPd : P.natDegree = 2 * m := natDegree_sub_shift hm _ hdF
  have hQd : Q.natDegree = 2 * m := natDegree_sub_shift hm _ hdG
  have hP0 : P.eval 0 = F.eval 0 := by
    rw [hP_def]; simp [zero_pow (by omega : m ≠ 0)]
  -- the factorisation
  have hfac : (P - C s * Q) * (P + C s * Q) = C γ * X ^ (2 * m) := by
    have hsq : (C s : 𝕜[X]) ^ 2 = C L := by rw [← C_pow, hs]
    linear_combination hid - (Q ^ 2) * hsq
  have hP₂c : (P + C s * Q).coeff (2 * m) = a + a := by
    rw [coeff_add, coeff_C_mul, hPc, hQc, htop]
  have ha2 : a + a ≠ 0 := fun h => ha (by linear_combination h / 2)
  have hP₂ne : (P + C s * Q) ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hP₂c
    exact ha2 hP₂c.symm
  have hP₂d : (P + C s * Q).natDegree = 2 * m := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · refine le_trans (natDegree_add_le _ _) ?_
      simp only [max_le_iff, hPd, le_refl, true_and]
      exact le_trans (natDegree_C_mul_le _ _) (by rw [hQd])
    · rw [hP₂c]; exact ha2
  by_cases hγ : γ = 0
  · -- the affine branch
    subst hγ
    rw [map_zero, zero_mul, mul_eq_zero] at hfac
    have hP₁ : P - C s * Q = 0 := hfac.resolve_right hP₂ne
    have hGaff : ∀ τ : 𝕜, G.eval τ = s⁻¹ * F.eval τ + (B₀ - A₀ * s⁻¹) * τ ^ m := by
      intro τ
      have h := congrArg (Polynomial.eval τ) hP₁
      simp only [hP_def, hQ_def, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X,
        eval_zero] at h
      field_simp
      linear_combination -h
    exact affine_core hℓ hk hm hF0 (by rw [← ha_def]; exact ha) hmatch hpt
      (inv_ne_zero hs0) hGaff
  · -- the trinomial branch
    have hP₁ne : P - C s * Q ≠ 0 := by
      intro h
      rw [h, zero_mul] at hfac
      exact (mul_ne_zero (by simpa using hγ) (pow_ne_zero (2 * m) (X_ne_zero (R := 𝕜)))) hfac.symm
    have hsum : (P - C s * Q).natDegree + (P + C s * Q).natDegree = 2 * m := by
      rw [← natDegree_mul hP₁ne hP₂ne, hfac, natDegree_C_mul_X_pow _ _ hγ]
    have hP₁d : (P - C s * Q).natDegree = 0 := by omega
    set p := (P - C s * Q).coeff 0 with hp_def
    have hp : p ≠ 0 := by
      intro h
      exact hP₁ne (by rw [eq_C_of_natDegree_eq_zero hP₁d, ← hp_def, h, map_zero])
    have hP₁eq : P - C s * Q = C p := by
      rw [eq_C_of_natDegree_eq_zero hP₁d, ← hp_def]
    have hP₂eq : P + C s * Q = C (γ / p) * X ^ (2 * m) := by
      have hpγ : p * (γ / p) = γ := by field_simp
      refine mul_left_cancel₀ (a := (C p : 𝕜[X])) (by simpa using hp) ?_
      calc (C p : 𝕜[X]) * (P + C s * Q) = (P - C s * Q) * (P + C s * Q) := by rw [hP₁eq]
        _ = C γ * X ^ (2 * m) := hfac
        _ = C p * (C (γ / p) * X ^ (2 * m)) := by rw [← mul_assoc, ← map_mul, hpγ]
    -- the two trinomial expansions
    have hPeq : P + P = C p + C (γ / p) * X ^ (2 * m) := by
      linear_combination hP₁eq + hP₂eq
    have hQeq : C s * Q + C s * Q = C (γ / p) * X ^ (2 * m) - C p := by
      linear_combination hP₂eq - hP₁eq
    have hFev : ∀ t : 𝕜, F.eval t = p / 2 + A₀ * t ^ m + (γ / (2 * p)) * (t ^ m) ^ 2 := by
      intro t
      have h := congrArg (Polynomial.eval t) hPeq
      simp only [hP_def, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
      field_simp at h ⊢
      linear_combination h
    have hGev : ∀ t : 𝕜, G.eval t = (-(p / (2 * s))) + B₀ * t ^ m
        + (γ / (2 * (s * p))) * (t ^ m) ^ 2 := by
      intro t
      have h := congrArg (Polynomial.eval t) hQeq
      simp only [hQ_def, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
        show 2 * m = m * 2 from Nat.mul_comm 2 m, pow_mul] at h
      field_simp at h ⊢
      linear_combination h
    set b' := p / 2 with hb'_def
    set a' := γ / (2 * p) with ha'_def
    set d' := -(p / (2 * s)) with hd'_def
    set c' := γ / (2 * (s * p)) with hc'_def
    have hb' : b' ≠ 0 := div_ne_zero hp two_ne_zero
    have ha' : a' ≠ 0 := div_ne_zero hγ (mul_ne_zero two_ne_zero hp)
    have hd' : d' ≠ 0 := neg_ne_zero.mpr (div_ne_zero hp (mul_ne_zero two_ne_zero hs0))
    have hc' : c' ≠ 0 := div_ne_zero hγ (mul_ne_zero two_ne_zero (mul_ne_zero hs0 hp))
    have hbc : b' * c' = -(a' * d') := by
      rw [hb'_def, ha'_def, hc'_def, hd'_def]; field_simp
    have hbc' : d' * a' = -(c' * b') := by linear_combination -hbc
    -- the two midpoints
    have hB₀ : B₀ + B₀ = -((ℓ : 𝕜) + 1) :=
      midpoint_aux hm (by omega) ha' hb' hbc hFev hGev hG0 (by rw [← hc_def]; exact hc) hmatch
    have hA₀ : A₀ + A₀ = -((k : 𝕜) + 1) :=
      midpoint_aux hm (by omega) hc' hd' hbc' hGev hFev hF0 (by rw [← ha_def]; exact ha)
        (fun τ hτ => (hmatch τ hτ).symm)
    -- the linkage, in both directions
    have hlink1 : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ j : ℕ, 1 ≤ j ∧ j ≤ ℓ ∧
        (-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ :=
      link_aux hm hF0 (by rw [← ha_def]; exact ha) hmatch _ (rel_of_id hid)
    have hlink2 : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
        (-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ :=
      link_aux hm hG0 (by rw [← hc_def]; exact hc) (fun τ hτ => (hmatch τ hτ).symm)
        (fun w v => (v - A₀) ^ 2 - L * (w - B₀) ^ 2 = γ)
        (fun τ v w hτ hv hw => rel_of_id hid τ w v hτ hw hv)
    -- rescale: `(k+1-2i)² - L(ℓ+1-2j)² = 4γ`
    have hscale : ∀ i j : ℕ,
        ((-(i : 𝕜) - A₀) ^ 2 - L * (-(j : 𝕜) - B₀) ^ 2 = γ) →
        (((k : ℤ) + 1 - 2 * i : ℤ) : 𝕜) ^ 2 - L * (((ℓ : ℤ) + 1 - 2 * j : ℤ) : 𝕜) ^ 2 = 4 * γ := by
      intro i j h
      push_cast
      linear_combination (4 : 𝕜) * h + ((k : 𝕜) + 1 - 4 * (i : 𝕜) - 2 * A₀) * hA₀
        - L * ((ℓ : 𝕜) + 1 - 4 * (j : 𝕜) - 2 * B₀) * hB₀
    -- `L` and `γ` are rational
    obtain ⟨i₁, hi₁a, hi₁b, f₁⟩ := hlink2 1 le_rfl (by omega)
    obtain ⟨i₂, hi₂a, hi₂b, f₂⟩ := hlink2 2 (by omega) (by omega)
    have g₁ := hscale i₁ 1 f₁
    have g₂ := hscale i₂ 2 f₂
    set NN : ℤ := ((k : ℤ) + 1 - 2 * i₁) ^ 2 - ((k : ℤ) + 1 - 2 * i₂) ^ 2 with hNN
    set DD : ℤ := 4 * (ℓ : ℤ) - 8 with hDD
    have hℓZ : (3 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    have hDD0 : DD ≠ 0 := by rw [hDD]; omega
    have hDDk : ((DD : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.mpr hDD0
    have hNL : ((NN : ℤ) : 𝕜) = L * ((DD : ℤ) : 𝕜) := by
      rw [hNN, hDD]; push_cast; push_cast at g₁ g₂; linear_combination g₁ - g₂
    set q : ℚ := (NN : ℚ) / (DD : ℚ) with hq_def
    have hLq : L = ((q : ℚ) : 𝕜) := by
      rw [hq_def]
      push_cast
      rw [eq_div_iff hDDk]
      linear_combination -hNL
    set g : ℚ := (((k : ℚ) + 1 - 2 * i₁) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * 1) ^ 2) / 4 with hg_def
    have hγg : γ = ((g : ℚ) : 𝕜) := by
      rw [hg_def]
      push_cast
      push_cast at g₁
      rw [hLq] at g₁
      push_cast at g₁
      linear_combination -g₁ / 4
    -- positivity of `L`, the only use of the real coefficients
    have hsqac : a ^ 2 = L * c ^ 2 := by
      have hPlc : P.leadingCoeff = a := by
        rw [← hPc, ← hPd]; exact Polynomial.coeff_natDegree.symm
      have hQlc : Q.leadingCoeff = c := by
        rw [← hQc, ← hQd]; exact Polynomial.coeff_natDegree.symm
      have e1 : (P ^ 2).coeff (2 * m + 2 * m) = a * a := by
        have hcm := coeff_mul_degree_add_degree P P
        rw [hPd, hPlc] at hcm
        rw [pow_two]; exact hcm
      have e2 : (Q ^ 2).coeff (2 * m + 2 * m) = c * c := by
        have hcm := coeff_mul_degree_add_degree Q Q
        rw [hQd, hQlc] at hcm
        rw [pow_two]; exact hcm
      have e3 : (C γ * X ^ (2 * m)).coeff (2 * m + 2 * m) = 0 := by
        rw [coeff_C_mul, coeff_X_pow,
          if_neg (show ¬ 2 * m + 2 * m = 2 * m by omega), mul_zero]
      have h4 := congrArg (fun R : 𝕜[X] => R.coeff (2 * m + 2 * m)) hid
      simp only [coeff_sub, coeff_C_mul, e1, e2, e3] at h4
      linear_combination h4
    have hq0 : 0 < q := hreal q (by rw [← hLq]; exact hsqac)
    -- descend to `ℚ` and finish
    have hdesc : ∀ i j : ℕ,
        ((((k : ℤ) + 1 - 2 * i : ℤ) : 𝕜) ^ 2 - L * (((ℓ : ℤ) + 1 - 2 * j : ℤ) : 𝕜) ^ 2 = 4 * γ) →
        ((k : ℚ) + 1 - 2 * (i : ℚ)) ^ 2 - q * ((ℓ : ℚ) + 1 - 2 * (j : ℚ)) ^ 2 = 4 * g := by
      intro i j h
      rw [hLq, hγg] at h
      have : (((((k : ℚ) + 1 - 2 * (i : ℚ)) ^ 2
          - q * ((ℓ : ℚ) + 1 - 2 * (j : ℚ)) ^ 2 : ℚ)) : 𝕜) = (((4 * g : ℚ)) : 𝕜) := by
        push_cast
        push_cast at h
        linear_combination h
      exact_mod_cast this
    obtain ⟨τ, hτ0, x, y, hx, hy, hxy⟩ := hpt
    refine M3.arith (k := (k : ℤ)) (ℓ := (ℓ : ℤ)) (q := q) (g := g) (by exact_mod_cast hℓ)
      (by exact_mod_cast hk) hq0 ?_ ?_ (x := (x : ℤ)) (y := (y : ℤ)) (by positivity)
      (by exact_mod_cast hxy) ?_
    · intro i hi1 hi2
      lift i to ℕ using (by omega)
      obtain ⟨j, hj1, hj2, hj⟩ := hlink1 i (by exact_mod_cast hi1) (by exact_mod_cast hi2)
      exact ⟨(j : ℤ), by exact_mod_cast hj1, by exact_mod_cast hj2,
        by have := hdesc i j (hscale i j hj); push_cast; push_cast at this; linear_combination this⟩
    · intro j hj1 hj2
      lift j to ℕ using (by omega)
      obtain ⟨i, hi1, hi2, hi⟩ := hlink2 j (by exact_mod_cast hj1) (by exact_mod_cast hj2)
      exact ⟨(i : ℤ), by exact_mod_cast hi1, by exact_mod_cast hi2,
        by have := hdesc i j (hscale i j hi); push_cast; push_cast at this; linear_combination this⟩
    · -- the admissible point: here the level is `+x`, not `-i`
      have hrelpt : ((x : 𝕜) - A₀) ^ 2 - L * ((y : 𝕜) - B₀) ^ 2 = γ := rel_of_id hid τ x y hτ0 hx hy
      have hk𝕜 : (((k : ℤ) + 1 + 2 * (x : ℤ) : ℤ) : 𝕜) ^ 2
          - L * (((ℓ : ℤ) + 1 + 2 * (y : ℤ) : ℤ) : 𝕜) ^ 2 = 4 * γ := by
        push_cast
        linear_combination (4 : 𝕜) * hrelpt + ((k : 𝕜) + 1 + 4 * (x : 𝕜) - 2 * A₀) * hA₀
          - L * ((ℓ : 𝕜) + 1 + 4 * (y : 𝕜) - 2 * B₀) * hB₀
      rw [hLq, hγg] at hk𝕜
      have : (((((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2
          - q * ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 : ℚ)) : 𝕜) = (((4 * g : ℚ)) : 𝕜) := by
        push_cast
        push_cast at hk𝕜
        linear_combination hk𝕜
      have h2 : ((k : ℚ) + 1 + 2 * (x : ℚ)) ^ 2 - q * ((ℓ : ℚ) + 1 + 2 * (y : ℚ)) ^ 2 = 4 * g := by
        exact_mod_cast this
      push_cast
      push_cast at h2
      linear_combination h2

/-- The two-pole conic endgame over a generic field: the completed-square form. -/
theorem conic_core {k ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (hm : 1 ≤ m) {F G : 𝕜[X]}
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hdF : F.natDegree = 2 * m) (hdG : G.natDegree = 2 * m)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
       (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ m)) = 0))
    (hpt : ∃ τ : 𝕜, τ ≠ 0 ∧ ∃ x y : ℕ,
      F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ m ∧ x + k ≤ y)
    (hreal : ∀ q : ℚ, (F.coeff (2 * m)) ^ 2 = (q : 𝕜) * (G.coeff (2 * m)) ^ 2 → 0 < q)
    {A₀ B₀ L γ : 𝕜}
    (hid : (F - C A₀ * X ^ m) ^ 2 - C L * (G - C B₀ * X ^ m) ^ 2 = C γ * X ^ (2 * m)) :
    False := by
  have hFne : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  have hGne : G ≠ 0 := fun h => hG0 (by rw [h]; simp)
  have ha : F.coeff (2 * m) ≠ 0 := by rw [← hdF]; exact mt leadingCoeff_eq_zero.mp hFne
  have hc : G.coeff (2 * m) ≠ 0 := by rw [← hdG]; exact mt leadingCoeff_eq_zero.mp hGne
  -- the top coefficients give `a² = L c²`
  have hsqac : (F.coeff (2 * m)) ^ 2 = L * (G.coeff (2 * m)) ^ 2 := by
    have hPd := natDegree_sub_shift hm A₀ hdF
    have hQd := natDegree_sub_shift hm B₀ hdG
    have hPlc : (F - C A₀ * X ^ m).leadingCoeff = F.coeff (2 * m) := by
      rw [← coeff_sub_shift hm A₀ F, ← hPd]; exact Polynomial.coeff_natDegree.symm
    have hQlc : (G - C B₀ * X ^ m).leadingCoeff = G.coeff (2 * m) := by
      rw [← coeff_sub_shift hm B₀ G, ← hQd]; exact Polynomial.coeff_natDegree.symm
    have e1 : ((F - C A₀ * X ^ m) ^ 2).coeff (2 * m + 2 * m)
        = F.coeff (2 * m) * F.coeff (2 * m) := by
      have hcm := coeff_mul_degree_add_degree (F - C A₀ * X ^ m) (F - C A₀ * X ^ m)
      rw [hPd, hPlc] at hcm
      rw [pow_two]; exact hcm
    have e2 : ((G - C B₀ * X ^ m) ^ 2).coeff (2 * m + 2 * m)
        = G.coeff (2 * m) * G.coeff (2 * m) := by
      have hcm := coeff_mul_degree_add_degree (G - C B₀ * X ^ m) (G - C B₀ * X ^ m)
      rw [hQd, hQlc] at hcm
      rw [pow_two]; exact hcm
    have e3 : (C γ * X ^ (2 * m)).coeff (2 * m + 2 * m) = 0 := by
      rw [coeff_C_mul, coeff_X_pow, if_neg (show ¬ 2 * m + 2 * m = 2 * m by omega), mul_zero]
    have h4 := congrArg (fun R : 𝕜[X] => R.coeff (2 * m + 2 * m)) hid
    simp only [coeff_sub, coeff_C_mul, e1, e2, e3] at h4
    linear_combination h4
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq L (show 0 < 2 by norm_num)
  have hzero : (F.coeff (2 * m) - s * G.coeff (2 * m)) * (F.coeff (2 * m) + s * G.coeff (2 * m))
      = 0 := by
    linear_combination hsqac - (G.coeff (2 * m)) ^ 2 * hs
  rcases mul_eq_zero.mp hzero with h | h
  · exact core_aux hℓ hk hm hF0 hG0 hdF hdG hmatch hpt hreal hs (by linear_combination h) hid
  · exact core_aux hℓ hk hm hF0 hG0 hdF hdG hmatch hpt hreal (s := -s)
      (by rw [neg_sq]; exact hs) (by linear_combination h) hid

end Generic

end M3

end JSP773.EqB

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial
open JSP773.EqB.M3

/-- Two poles, equal per-pole orders, `g` affine in `f` (`G = αF + βX^m`): impossible.
This is the `γ = 0` branch of the conic endgame (plan_A §3.5(i) with the `X^m` factor of
§8.4(i)).  `α = 0` needs no separate hypothesis: it would make `G = βX^m`, hence `G(0) = 0`. -/
theorem TwoPoleData.not_affine {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : TwoPoleData k ℓ)
    (hmn : D.m = D.n) {α β : K}
    (hG : D.G = C α * D.F + C β * X ^ D.m) : False := by
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  have hm := D.m_pos
  have hα : α ≠ 0 := by
    rintro rfl
    exact D.G0 (by rw [hG]; simp [zero_pow (show D.m ≠ 0 by omega)])
  have ha : D.F.coeff (2 * D.m) ≠ 0 := by
    rw [← D.degF]
    exact mt leadingCoeff_eq_zero.mp (fun h => D.F0 (by rw [h]; simp))
  refine affine_core hℓ hk hm D.F0 ha ?_ ⟨τ, hτ0, x, y, hx, by rw [hmn]; exact hy, hxy⟩
    (α := α) (β := β) hα
    (fun t => by rw [hG]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X])
  intro t ht
  have := D.matching t ht
  rw [← hmn] at this
  exact this

/-- **The self-contained endgame of M3.**  Assume the two-pole situation with equal per-pole
orders (`D.m = D.n`) and the identity `U(f) = W(g)` of Venkat §4.8, in its cleared form

  `conicClear D.m U D.F = conicClear D.n W D.G`,

i.e. `X^(2m)·U(F/X^m) = X^(2n)·W(G/X^n)` as polynomials (see `conicClear_eval`), with `U` monic
quadratic and `W` quadratic.  Then `False`.

The step producing `U(f) = W(g)` from the fibre traces is **not** proved here (it is Venkat §4.8
and needs the shared trace core); it is exactly the hypothesis `hUW` together with `hU`, `hUdeg`,
`hWdeg`.  So the whole upstream obligation is: `U.Monic`, `U.natDegree = 2`, `W.natDegree = 2`,
and the identity (nothing about the coefficients of `U`, `W` being real).

**Coordinate convention.**  `U` and `W` are polynomials in the *value* of `f = F/X^m`
resp. `g = G/X^n`, where the marked levels are `f = -i` (`1 ≤ i ≤ k`, as in
`TwoPoleData.matching`) and the admissible points have `f = +x` (as in `TwoPoleData.infinite`).
`JSP773.EqB.LTr` parametrises the pencil by `x` with `f = -x`; a `U'`, `W'` produced in *that*
variable must be passed here as `U'.comp (-X)` and `W'.comp (-X)`, which are again monic of
degree `2` resp. of degree `2`. -/
theorem TwoPoleData.not_equal_degree_of_conic {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (hmn : D.m = D.n) (U W : K[X]) (hU : U.Monic) (hUdeg : U.natDegree = 2)
    (hWdeg : W.natDegree = 2)
    (hUW : conicClear D.m U D.F = conicClear D.n W D.G) : False := by
  have hm := D.m_pos
  have hu2 : U.coeff 2 = 1 := by rw [← hUdeg]; exact hU
  have hw2 : W.coeff 2 ≠ 0 := by
    rw [← hWdeg]; exact mt leadingCoeff_eq_zero.mp (fun h => by simp [h] at hWdeg)
  -- complete the square
  set A₀ : K := -(U.coeff 1) / 2 with hA₀
  set B₀ : K := -(W.coeff 1) / (2 * W.coeff 2) with hB₀
  set γ : K := (W.coeff 0 - U.coeff 0 + A₀ ^ 2 - W.coeff 2 * B₀ ^ 2) with hγ
  have hid : (D.F - C A₀ * X ^ D.m) ^ 2 - C (W.coeff 2) * (D.G - C B₀ * X ^ D.m) ^ 2
      = C γ * X ^ (2 * D.m) := by
    refine complete_square (u1 := U.coeff 1) (u0 := U.coeff 0) (w1 := W.coeff 1)
      (w0 := W.coeff 0) ?_ ?_ hγ ?_
    · rw [hA₀]; ring
    · rw [hB₀]; field_simp; ring
    · have := hUW
      rw [conicClear, conicClear, hu2, map_one, one_mul, ← hmn] at this
      linear_combination this
  -- the real-coefficient input: `L = (a/c)² > 0`
  have hreal : ∀ q : ℚ, (D.F.coeff (2 * D.m)) ^ 2
      = (q : K) * (D.G.coeff (2 * D.m)) ^ 2 → 0 < q := by
    intro q hq
    have hane : D.F.coeff (2 * D.m) ≠ 0 := by
      rw [← D.degF]; exact mt leadingCoeff_eq_zero.mp (fun h => D.F0 (by rw [h]; simp))
    have hcne : D.G.coeff (2 * D.m) ≠ 0 := by
      rw [hmn, ← D.degG]; exact mt leadingCoeff_eq_zero.mp (fun h => D.G0 (by rw [h]; simp))
    have hcxa : cx (D.F.coeff (2 * D.m)) = ((cx (D.F.coeff (2 * D.m))).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact D.realF _
    have hcxc : cx (D.G.coeff (2 * D.m)) = ((cx (D.G.coeff (2 * D.m))).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im]
      exact D.realG _
    have hane' : (cx (D.F.coeff (2 * D.m))).re ≠ 0 := by
      intro h
      apply hane
      have : cxHom (D.F.coeff (2 * D.m)) = 0 := by
        rw [show cxHom (D.F.coeff (2 * D.m)) = cx (D.F.coeff (2 * D.m)) from rfl, hcxa, h]
        simp
      simpa using this
    have hcne' : (cx (D.G.coeff (2 * D.m))).re ≠ 0 := by
      intro h
      apply hcne
      have : cxHom (D.G.coeff (2 * D.m)) = 0 := by
        rw [show cxHom (D.G.coeff (2 * D.m)) = cx (D.G.coeff (2 * D.m)) from rfl, hcxc, h]
        simp
      simpa using this
    have himg : cx (D.F.coeff (2 * D.m)) ^ 2 = (q : ℂ) * cx (D.G.coeff (2 * D.m)) ^ 2 := by
      have h := congrArg cxHom hq
      rw [map_pow cxHom, map_mul cxHom, map_pow cxHom, map_ratCast cxHom] at h
      exact h
    rw [hcxa, hcxc] at himg
    have hre : ((cx (D.F.coeff (2 * D.m))).re) ^ 2
        = (q : ℝ) * ((cx (D.G.coeff (2 * D.m))).re) ^ 2 := by
      have hC : ((((cx (D.F.coeff (2 * D.m))).re) ^ 2 : ℝ) : ℂ)
          = (((q : ℝ) * ((cx (D.G.coeff (2 * D.m))).re) ^ 2 : ℝ) : ℂ) := by
        push_cast
        push_cast at himg
        linear_combination himg
      exact_mod_cast hC
    have hA2 : 0 < ((cx (D.F.coeff (2 * D.m))).re) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hane'))
    have hC2 : 0 < ((cx (D.G.coeff (2 * D.m))).re) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hcne'))
    have hqR : (0 : ℝ) < (q : ℝ) := by
      rcases lt_trichotomy (q : ℝ) 0 with h | h | h
      · exfalso; nlinarith [hre]
      · exfalso; rw [h, zero_mul] at hre; linarith
      · exact h
    exact_mod_cast hqR
  obtain ⟨τ, hτ0, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  refine conic_core hℓ hk hm D.F0 D.G0 D.degF (by rw [hmn]; exact D.degG) ?_
    ⟨τ, hτ0, x, y, hx, by rw [hmn]; exact hy, hxy⟩ hreal hid
  intro t ht
  have := D.matching t ht
  rw [← hmn] at this
  exact this

/-- The same endgame with the hypothesis in its original shape: `U(f(τ)) = W(g(τ))` at every
parameter value `τ ≠ 0`, where `f = F/X^m` and `g = G/X^n`.  This is literally the output of
Venkat §4.8, so it is the form to compose with. -/
theorem TwoPoleData.not_equal_degree_of_conic_eval {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (hmn : D.m = D.n) (U W : K[X]) (hU : U.Monic) (hUdeg : U.natDegree = 2)
    (hWdeg : W.natDegree = 2)
    (hUW : ∀ τ : K, τ ≠ 0 →
      U.eval (D.F.eval τ / τ ^ D.m) = W.eval (D.G.eval τ / τ ^ D.n)) : False := by
  refine D.not_equal_degree_of_conic hℓ hk hmn U W hU hUdeg hWdeg ?_
  refine conicClear_eq_of_eval U W D.F D.G (fun τ hτ => ?_)
  rw [conicClear_eval _ (le_of_eq hUdeg) _ hτ, conicClear_eval _ (le_of_eq hWdeg) _ hτ,
    hUW τ hτ, hmn]

end JSP773
