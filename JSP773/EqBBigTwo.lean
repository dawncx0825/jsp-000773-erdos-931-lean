import JSP773.EqBCols
import JSP773.EqBArith
import JSP773.EqBBridge
import JSP773.EqBThmX
import JSP773.EqBW3

/-!
# Appendix B §§1–4: the two-pole case for `k ≥ 7`

**Leaf of this file.** `twoPole_ge7` : for `k ≥ 7` there is no `TwoPoleData k k`.

Plan: plan_B §1.2 (the Laurent half of B §2), §2.5 ("云端的整体引理是纯多项式的；**双极点没有做**"),
task **B14**.  Paper: B §2, last paragraph, Laurent case.

The cloud's `DSec1.no_relation_peilin` is polynomial-only, so the two-pole case goes through
*Theorem X* with `w = 3` instead — the same column relation, read as a coefficient table of weight
`3` via `colTerm`.

**The assembly** (all ingredients are already stated; this is plumbing):
1. `twoPole_orders` gives `1 ≤ m < n`; `TwoPoleData.strict_degree_bound` (milestone, `EqBMile`)
   gives `(k-1) n < k m`.
2. `exists_reduction` reduces `n/m = p/q` with `h = p - q ≥ 1` and `(k-1) h < q`.
3. `colRel_exists` produces `R : ColRel k q p`.
4. `localCert_of_colVanish` turns `R.hvanish` into `LocalCert k 3 R.Cols colTerm R.c v_i v_j P Q`
   for every level pair and every pair of local degrees.
5. The slacks: `(colTerm x).slack k m n = DSec1.slackT (k-1) (k-1) m n 3 1 1 x = s · dslack k q p x`
   (`slack_colTerm`, `slackT_eq_smul_dslack`), so `R.hpos` and `R.huniq` give Theorem X's `hpos`
   and `huniq` after multiplying by `s > 0`.
6. The coordinates: `cenL K k m D.F` and `cenL K k n D.G` (`cenL_facts` for
   `eval 0 ≠ 0` and the degrees), and `isMark_lauF` turns `D.matching` into Theorem X's `hmatch`.
7. `exclusion_twoPole` with `ι := Col`, `s := R.Cols`, `tm := colTerm`, `Cc := R.c`, `w := 3`,
   `x₀ := R.x₀`; `hwt` is `(colTerm x).wt = x.1 + (3 - x.1) = 3`, using `R.hr`.

Hints.
* `attribute [local instance] Classical.decEq` is needed for `EqBBridge`'s `Finset` statements.
* Compare with `EqBBigOne`, which is the same plumbing for the polynomial case and is already
  written out in full; this file should look very similar.
* Estimated 150 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

attribute [local instance] Classical.decEq

/-- **Appendix B, two poles, `k ≥ 7`.** -/
theorem twoPole_ge7 {k : ℕ} (hk : 7 ≤ k) : IsEmpty (TwoPoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hmn⟩ := twoPole_orders (by omega) D
  have hn : 1 ≤ D.n := by omega
  have hub : (k - 1) * D.n < k * D.m := TwoPoleData.strict_degree_bound (by omega) le_rfl D
  obtain ⟨s, q, p, h, hs, hq1, hmq, hnp, hpq, hh, hcop, hqh⟩ := exists_reduction hk1 hm hmn hub
  obtain ⟨R⟩ := colRel_exists hk hh hpq hqh hcop
  obtain ⟨hF0, hdF⟩ := cenL_facts (𝕜 := K) (k := k) hm D.F0 D.degF
  obtain ⟨hG0, hdG⟩ := cenL_facts (𝕜 := K) (k := k) hn D.G0 D.degG
  have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  have hslk : ∀ x : Col, x.1 ≤ 3 → (colTerm x).slack k D.m D.n = (s : ℤ) * dslack k q p x := by
    intro x hx
    rw [slack_colTerm hk1 hx, hmq, hnp, slackT_eq_smul_dslack hk1]
  refine exclusion_twoPole (𝕜 := K) (k := k) (w := 3) (ι := Col) (by omega) (by norm_num)
    (F := cenL K k D.m D.F) (G := cenL K k D.n D.G) (m := D.m) (n := D.n)
    hm hn (by omega) hF0 hG0 hdF hdG ?_ (s := R.Cols) (tm := colTerm) (Cc := R.c) ?_ ?_ ?_
    (x₀ := R.x₀) R.hx₀ R.hc₀ ?_
  · -- the matching condition
    intro τ hτ
    rw [isMark_lauF hk1 hm D.F0 D.degF hτ, isMark_lauF hk1 hn D.G0 D.degG hτ]
    exact D.matching τ hτ
  · -- every column has weight three
    intro x hx
    have hx3 := R.hr x hx
    simp only [colTerm, Term.wt]
    omega
  · -- the local certificates
    intro i hi j hj P Q hP hQ
    exact localCert_of_colVanish (by omega) R hi hj P Q hP hQ
  · -- positive slacks
    intro x hx hc
    rw [hslk x (R.hr x hx)]
    exact mul_pos hs0 (R.hpos x hx hc)
  · -- the least slack is unique
    intro x hx hne hc
    rw [hslk x (R.hr x hx), hslk R.x₀ (R.hr R.x₀ R.hx₀)]
    exact Int.mul_lt_mul_of_pos_left (R.huniq x hx hne hc) hs0

end JSP773.EqB
