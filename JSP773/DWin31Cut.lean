/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# §3.1's band, at the pair-level cut itself instead of `k ≥ 234`

`DWin31.nine_of_window` reaches (9) from `31 ≤ ℓ ≤ 107` and `234 ≤ k`, and it uses `k` only
through the pair-level cut

```
ℓ (3ℓ + 12) ≤ 2 (ℓ - 24) (k - 1)                                    (cut)
```

which `pairCut_234` establishes at `k = 234` and which is monotone in `k`.  For `ℓ` above `31`
the cut starts well below `234` — at `ℓ = 107` it already holds from `k = 216` — and the
manuscript's own range bookkeeping (`verify_ranges.py`) skips exactly the pairs satisfying
(cut), i.e. it leaves them to §3.1 and never enumerates them.  With the band stated as
`234 ≤ k` those pairs are claimed by no branch: **4,133 pairs with `32 ≤ ℓ ≤ 107` and
`ℓ < k < 234`** (e.g. `(157, 48)`).

So this file restates the band's two entries with (cut) as the hypothesis.  Nothing is
reproved: `nine_of_cut` is `nine_of_window`'s proof with its `h2` taken as a hypothesis, and
the rest is `excluded_of_cond1_nine_gen`, unchanged.  `ℓ ≤ 107` is not needed at all once
(cut) is assumed.  `DWin31.lean` is not touched; `excluded_of_cond1_234` stays as it is and is
recovered as the corollary `excluded_of_cond1_cut_of_234`.
-/
import JSP773.DWin31

namespace JSP773.DSec1

open Finset Polynomial JSP773.DFinal JSP773.DThm JSP773.DClip JSP773.DPar

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The pair-level cut, as a predicate on `(k, ℓ)`. -/
def PairCut (k ℓ : ℕ) : Prop :=
  (ℓ : ℤ) * (3 * ℓ + 12) ≤ 2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1)

/-- `k ≥ 234` gives the cut on `31 ≤ ℓ ≤ 107` — this is `pairCut_234` plus monotonicity. -/
theorem pairCut_of_234 {k ℓ : ℕ} (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk234 : 234 ≤ k) :
    PairCut k ℓ := by
  have hD := pairCut_234 (ℓ := (ℓ : ℤ)) (by exact_mod_cast hl31) (by exact_mod_cast hl107)
  have hL31 : (31 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hl31
  have hK : (234 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk234
  have hmono : 2 * ((ℓ : ℤ) - 24) * 233 ≤ 2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact le_trans hD hmono

/-- **(9) from the cut.**  `nine_of_window`'s proof with its `h2` as the hypothesis; `ℓ ≤ 107`
is no longer used. -/
theorem nine_of_cut {k ℓ pn qn : ℕ} (hl31 : 31 ≤ ℓ) (hcut : PairCut k ℓ)
    (hq1 : 1 ≤ qn) (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ) :
    48 * pn + 12 * qn + 3 * ℓ ≤ 2 * pn * ℓ := by
  have hL31 : (31 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hl31
  have hQ : (1 : ℤ) ≤ (qn : ℤ) := by exact_mod_cast hq1
  have hL24 : (0 : ℤ) ≤ (ℓ : ℤ) - 24 := by linarith
  have h2 : (ℓ : ℤ) * (3 * ℓ + 12) ≤ 2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1) := hcut
  have h3 : (qn : ℤ) * ((ℓ : ℤ) * (3 * ℓ + 12)) ≤ 2 * ((ℓ : ℤ) - 24) * ((pn : ℤ) * ℓ) := by
    calc (qn : ℤ) * ((ℓ : ℤ) * (3 * ℓ + 12))
        ≤ (qn : ℤ) * (2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 2 * ((ℓ : ℤ) - 24) * (((k : ℤ) - 1) * qn) := by ring
      _ ≤ 2 * ((ℓ : ℤ) - 24) * ((pn : ℤ) * ℓ) :=
          mul_le_mul_of_nonneg_left hA (by linarith)
  have h4 : 3 * ((ℓ : ℤ) * ℓ) ≤ 3 * ((qn : ℤ) * ((ℓ : ℤ) * ℓ)) := by
    have : (0 : ℤ) ≤ (ℓ : ℤ) * ℓ := by positivity
    nlinarith
  have h5 : (ℓ : ℤ) * (48 * pn + 12 * qn + 3 * ℓ) ≤ (ℓ : ℤ) * (2 * pn * ℓ) := by nlinarith
  have hLpos : (0 : ℤ) < (ℓ : ℤ) := by linarith
  have h6 : (48 * pn + 12 * qn + 3 * ℓ : ℤ) ≤ 2 * pn * ℓ := le_of_mul_le_mul_left h5 hLpos
  exact_mod_cast h6

/-- **One-pole case on the band, cut form.**  `excluded_of_cond1_234` with `ℓ ≤ 107`, `234 ≤ k`
replaced by `ℓ ≤ k` and the cut. -/
theorem excluded_of_cond1_cut
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl31 : 31 ≤ ℓ) (hlk : ℓ ≤ k) (hcut : PairCut k ℓ)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_nine_gen hf hg hcA hcB hAg hBg hp2 hq1 hqp hcop (by omega) hlk
    (nine_of_cut hl31 hcut hq1 hA) hrho hA hB
    (towerExcl_three hf hg hcA hcB hAg hBg hlone)

/-- **Two-pole case on the band, cut form.**  `excluded_of_cond1_234_two_pole` with the same
replacement; the strict upper bound is still an input, as there. -/
theorem excluded_of_cond1_cut_two_pole {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl31 : 31 ≤ ℓ) (hlk : ℓ ≤ k) (hcut : PairCut k ℓ)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hstrict : Bg * n < k * m) :
    False :=
  excluded_of_cond1_nine_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop (by omega) hlk
    (nine_of_cut hl31 hcut hq1
      (hA_of_count hn hAg (by omega) hrho
        (JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod)))
    hrho
    (hA_of_count hn hAg (by omega) hrho
      (JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod))
    (hB_of_count hm hBg hq1 hrho hstrict)
    (towerExcl_three_two hm hn (by omega) (by omega) (toInt_natDegree hm hF)
      (toInt_natDegree hn hG) (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB
      (hmatch_int_of_prod hprod))

/-- The band as `DWin31` states it is the cut form at `k = 234`. -/
theorem excluded_of_cond1_cut_of_234
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk234 : 234 ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn) :
    False :=
  excluded_of_cond1_cut hf hg hcA hcB hAg hBg hlone hp2 hq1 hqp hcop hl31 (by omega)
    (pairCut_of_234 hl31 hl107 hk234) hrho hA hB

end JSP773.DSec1
