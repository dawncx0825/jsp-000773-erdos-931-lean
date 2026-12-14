import JSP773.DGen32b
import JSP773.DTwoPoleChange

/-!
# §3.2's entry points, two-pole (Laurent) case

The Laurent instances of `DX32`'s two large-`k` tables and of the general attachment point
`exclusion_of_cond3_X_idx`.  Each is `DGen32b`'s abstract statement with `XCons1` discharged by
`DGen32.xCons1_two`, so the combinatorics — the classes, the layer indices, the counting — is
§3.2's own, unchanged.

The hypotheses that replace the one-pole `hlone` are the two-pole data: `F₀`, `G₀` of degrees
`2m`, `2n` nonvanishing at `0`, and `hmatch`, the exact coincidence of the marked preimages away
from `0`.  A `TwoPoleData` is brought to the integer grids `0, 1, …` that condition (3) is stated
on by `DTwoPoleChange.hmatch_int_of_prod` (`F ↦ -F - X^m`), which fixes the pole order, the degree
and nonvanishing at `0`, hence the slack.

Nothing here rewires `DX32` or `DCut32`; these are statements to be called.

The three `*_of_prod` corollaries at the end are what a caller should actually use: they take the
matching condition in the shape `TwoPoleData` states it (the product over `Icc 1 k` of
`F.eval τ + i * τ ^ m`) and do the change of grid themselves.  Without them the chain does not
close, because the only producer in the two-pole layer, `DTwoPoleGrid.hmatch_of_prod`, delivers
`hmatch` on `glev`, not on the integer grid that condition (3) is stated on.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **`exclusion_of_cond3_X_idx`, two-pole case.** -/
theorem exclusion_of_cond3_X_idx_two (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {F₀ G₀ : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ} (hAg : Ag + 1 = k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n ℓ).eval τ = 0))
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False :=
  exclusion_of_cond3_X_idx_abs w x y h hx hy hh hwh hxw hyw hm hn hcA hcB hAg
    (xCons1_two hm hn hk hl hF hG hF0 hG0 hcA hcB hmatch)
    hA₀ hB₀ hAk hR hRne hT0 hRbox hidxinj hcutidx

/-- **§3.2's large-`k` table for `ℓ = 4`, two-pole case.** -/
theorem excluded_32_four_two {F₀ G₀ : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n 4).eval τ = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False :=
  excluded_32_four_abs hm hn hcA hcB hAg hk
    (xCons1_two hm hn (by omega) (by norm_num) hF hG hF0 hG0 hcA hcB hmatch) hρL hρH

/-- **§3.2's large-`k` table for `ℓ = 3`, two-pole case.** -/
theorem excluded_32_three_two {F₀ G₀ : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F₀.natDegree = 2 * m) (hG : G₀.natDegree = 2 * n)
    (hF0 : F₀.eval 0 ≠ 0) (hG0 : G₀.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (fun t : ℕ => (t : 𝕜)) F₀ m k).eval τ = 0 ↔
        (gridL (fun t : ℕ => (t : 𝕜)) G₀ n 3).eval τ = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False :=
  excluded_32_three_abs hm hn hcA hcB hAg hk
    (xCons1_two hm hn (by omega) (by norm_num) hF hG hF0 hG0 hcA hcB hmatch) hρL hρH

/-! ### Caller-side glue: the matching condition as `TwoPoleData` states it

Each of the three entries above asks for `hmatch` on the integer grid.  These corollaries take the
product form instead and insert `DTwoPoleChange.toInt` (`F ↦ -F - X^m`, which fixes the pole order,
the degree `2m` and nonvanishing at `0`, hence the slack).  The one-step producer is
`hmatch_int_of_prod`. -/

/-- **`exclusion_of_cond3_X_idx_two`, from the structure's own product form.** -/
theorem exclusion_of_cond3_X_idx_two_of_prod (w x y h : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hh : 1 ≤ h) (hwh : w ≤ x + y + h) (hxw : x ≤ w) (hyw : y ≤ w)
    {F G : 𝕜[X]} {k ℓ m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ} (hAg : Ag + 1 = k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {A₀ B₀ : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k ∨ (A₀ ≤ 2 * k ∧ m < n))
    {R : ℕ → ℕ → 𝕜[X]} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ w x y)
    (hRbox : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀)
    {idx : ℕ → ℕ → ℕ}
    (hidxinj : ∀ r ≤ w, ∀ b < B₀, ∀ r' ≤ w, ∀ b' < B₀,
      idx r b = idx r' b' → r = r' ∧ b = b')
    (hcutidx : ∀ a b r : ℕ, r ≤ w → (R a b).coeff r ≠ 0 →
      ((idx r b * (w + h - 1) * m : ℕ) : ℤ)
        < slack k ℓ m n w x y (a, b, r)) :
    False :=
  exclusion_of_cond3_X_idx_two w x y h hx hy hh hwh hxw hyw hm hn hk hl
    (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg
    (hmatch_int_of_prod hprod) hA₀ hB₀ hAk hR hRne hT0 hRbox hidxinj hcutidx

/-- **`excluded_32_four_two`, from the structure's own product form.** -/
theorem excluded_32_four_two_of_prod {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 4, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 4 * n)
    (hρH : 3 * (n : ℤ) < k * m) :
    False :=
  excluded_32_four_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hk
    (hmatch_int_of_prod hprod) hρL hρH

/-- **`excluded_32_three_two`, from the structure's own product form.** -/
theorem excluded_32_three_two_of_prod {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρL : ((k : ℤ) - 1) * m ≤ 3 * n)
    (hρH : 2 * (n : ℤ) < k * m) :
    False :=
  excluded_32_three_two hm hn (toInt_natDegree hm hF) (toInt_natDegree hn hG)
    (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB hAg hk
    (hmatch_int_of_prod hprod) hρL hρH

end JSP773.DSec1
