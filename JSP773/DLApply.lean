import JSP773.DThm31Two
import JSP773.DX32Two
import JSP773.DLCount

/-!
# Discharging `lem:count`'s lower bound in the two-pole §3.1 entry

`DThm31Two.excluded_of_cond1_all_two_of_prod` assumes both degree bounds of the manuscript's
`lem:count` / `lem:upper`:

* `hA : (k - 1) q ≤ p ℓ`, which is `(k - 1) m ≤ ℓ n` rescaled by `m p = n q`;
* `hB : p (ℓ - 1) < k q`, which is `(ℓ - 1) n < k m` rescaled the same way.

`LCount.lower_bound_of_matching'` now proves the first outright from the matching hypothesis, so
`hA` need not be assumed.  `hB` is still an input: its non-strict form is
`LCount.upper_bound_of_matching`, and the strict form waits on the trace argument.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The rescaling `(k-1) m ≤ ℓ n  ⟹  (k-1) q ≤ p ℓ`, along `m p = n q`. -/
lemma hA_of_count {m n : ℕ} (hn : 1 ≤ n) {k ℓ Ag pn qn : ℕ} (hAg : Ag + 1 = k)
    (hpn : 1 ≤ pn) (hrho : (m : ℤ) * pn = (n : ℤ) * qn) (hcount : Ag * m ≤ ℓ * n) :
    ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ := by
  have hcountZ : (Ag : ℤ) * (m : ℤ) ≤ (ℓ : ℤ) * (n : ℤ) := by exact_mod_cast hcount
  have hpnZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hpn
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hk : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [hk]
  have e : (n : ℤ) * ((Ag : ℤ) * qn) = (Ag : ℤ) * (m : ℤ) * pn := by
    rw [show (Ag : ℤ) * (m : ℤ) * pn = (Ag : ℤ) * ((m : ℤ) * pn) from by ring, hrho]
    ring
  have key : (n : ℤ) * ((Ag : ℤ) * qn) ≤ (n : ℤ) * ((pn : ℤ) * ℓ) := by
    rw [e]
    calc (Ag : ℤ) * (m : ℤ) * pn ≤ (ℓ : ℤ) * (n : ℤ) * pn :=
          mul_le_mul_of_nonneg_right hcountZ hpnZ.le
      _ = (n : ℤ) * ((pn : ℤ) * ℓ) := by ring
  exact le_of_mul_le_mul_left key hnZ

/-- **§3.1's two-pole entry with `lem:count`'s lower bound discharged.**  Same as
`excluded_of_cond1_all_two_of_prod` but without the hypothesis `hA`: the matching hypothesis
already implies it, by `LCount.lower_bound_of_matching'`. -/
theorem excluded_of_cond1_all_two_count {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_all_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hBg hprod hq1 hqp hcop
    hl108 hlk hrho
    (hA_of_count hn hAg (by omega) hrho
      (JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod))
    hB

/-- The rescaling in the other direction: `(ℓ-1) n < k m  ⟹  p (ℓ-1) < k q`, along `m p = n q`.
Pairs with `hA_of_count`, so that the strict form of `lem:upper` can be stated in the natural pole
coordinates and converted here. -/
lemma hB_of_count {m n : ℕ} (hm : 1 ≤ m) {k ℓ Bg pn qn : ℕ} (hBg : Bg + 1 = ℓ)
    (hq1 : 1 ≤ qn) (hrho : (m : ℤ) * pn = (n : ℤ) * qn) (hcount : Bg * n < k * m) :
    (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn := by
  have hcountZ : (Bg : ℤ) * (n : ℤ) < (k : ℤ) * (m : ℤ) := by exact_mod_cast hcount
  have hqnZ : (0 : ℤ) < (qn : ℤ) := by exact_mod_cast hq1
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hl : ((ℓ : ℤ) - 1) = (Bg : ℤ) := by
    have : (Bg : ℤ) + 1 = (ℓ : ℤ) := by exact_mod_cast hBg
    omega
  rw [hl]
  have e : (m : ℤ) * ((pn : ℤ) * Bg) = (Bg : ℤ) * (n : ℤ) * qn := by
    rw [show (m : ℤ) * ((pn : ℤ) * Bg) = (Bg : ℤ) * ((m : ℤ) * pn) from by ring, hrho]
    ring
  have key : (m : ℤ) * ((pn : ℤ) * Bg) < (m : ℤ) * ((k : ℤ) * qn) := by
    rw [e]
    calc (Bg : ℤ) * (n : ℤ) * qn < (k : ℤ) * (m : ℤ) * qn :=
          mul_lt_mul_of_pos_right hcountZ hqnZ
      _ = (m : ℤ) * ((k : ℤ) * qn) := by ring
  exact lt_of_mul_lt_mul_left key hmZ.le

/-- **§3.1's two-pole entry stated entirely in pole coordinates.**  Both degree bounds of
`lem:count` / `lem:upper` are now written as `(k-1) m ≤ ℓ n` (proved here from the matching
hypothesis) and `(ℓ-1) n < k m` (still an input: this is the strict form, which the counting
argument gives only non-strictly, cf. `LCount.upper_bound_of_matching'`). -/
theorem excluded_of_cond1_all_two_pole {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hstrict : Bg * n < k * m) :
    False :=
  excluded_of_cond1_all_two_count hm hn hF hG hF0 hG0 hcA hcB hAg hBg hprod hq1 hqp hcop
    hl108 hlk hrho (hB_of_count hm hBg hq1 hrho hstrict)

/-! ### §3.2's two-pole entries

`DX32Two`'s two entries state `lem:count`'s lower bound already in pole coordinates
(`hρL : (k-1) m ≤ ℓ n` with `ℓ = 4`, resp. `ℓ = 3`), so the counting lemma discharges it directly.
The strict upper bound `hρH` stays an input. -/

/-- **§3.2, `ℓ = 4`, two-pole, with `lem:count`'s lower bound discharged.** -/
theorem excluded_32_four_two_count {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 128 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 4, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρH : 3 * (n : ℤ) < k * m) :
    False := by
  refine excluded_32_four_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hk hprod ?_ hρH
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hZ : (Ag : ℤ) * (m : ℤ) ≤ 4 * (n : ℤ) := by exact_mod_cast h
  have : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [this]; exact hZ

/-- **§3.2, `ℓ = 3`, two-pole, with `lem:count`'s lower bound discharged.** -/
theorem excluded_32_three_two_count {F G : 𝕜[X]} {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {Ag : ℕ}
    (hAg : Ag + 1 = k) (hk : 197 ≤ k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hρH : 2 * (n : ℤ) < k * m) :
    False := by
  refine excluded_32_three_two_of_prod hm hn hF hG hF0 hG0 hcA hcB hAg hk hprod ?_ hρH
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hZ : (Ag : ℤ) * (m : ℤ) ≤ 3 * (n : ℤ) := by exact_mod_cast h
  have : ((k : ℤ) - 1) = (Ag : ℤ) := by
    have : (Ag : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hAg
    omega
  rw [this]; exact hZ

/-! ### `m = n` forces `k = ℓ + 1`, from the non-strict bound alone

`SlopeWin.eq_imp_K` is pure arithmetic, but it reads `0 < m` off `SlopeWin.m_pos`, which uses the
*strict* window inequality `L * n < (K + 1) * m`.  In the two-pole setting `0 < m` is a field of the
data (`TwoPoleData.m_pos`), so the strict upper bound is not needed here: the non-strict counting
bound `(k - 1) m ≤ ℓ n` of `LCount` does the whole job. -/

/-- With `0 < m` given, equal pole orders force `k = ℓ + 1` using only the non-strict lower bound.
This is `SlopeWin.eq_imp_K` with its dependence on the strict window inequality removed. -/
lemma k_eq_succ_of_eq_orders {k ℓ m n : ℕ} (hm : 1 ≤ m) (hlk : ℓ < k)
    (hcount : (k - 1) * m ≤ ℓ * n) (he : m = n) : k = ℓ + 1 := by
  subst he
  have h1 : (k - 1) * m ≤ ℓ * m := by simpa using hcount
  have : k - 1 ≤ ℓ := Nat.le_of_mul_le_mul_right h1 hm
  omega

/-- **The `m = n` branch of the two-pole case, straight from the matching hypothesis.**  No strict
upper bound and no `Strict.strict_bound`: `LCount.lower_bound_of_matching'` is the only input. -/
theorem k_eq_succ_of_eq_orders_of_matching {F G : 𝕜[X]} {k ℓ m n Ag : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) (hAg : Ag + 1 = k)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    (hlk : ℓ < k) (he : m = n) : k = ℓ + 1 := by
  refine k_eq_succ_of_eq_orders hm hlk ?_ he
  have h := JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod
  have hk : k - 1 = Ag := by omega
  rw [hk]; exact h

end JSP773.DSec1
