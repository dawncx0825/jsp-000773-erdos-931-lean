import JSP773.EqBThmX
import JSP773.EqBBridge
import JSP773.EqBSlack
import JSP773.Cert.EqBData4
import JSP773.Cert.EqBData5
import JSP773.Cert.EqBData6

/-!
# Appendix B §5: lengths four, five and six

**Leaves of this file** (a tight pair: the same plumbing for one and for two poles).

Plan: plan_B §1.5, §2.1, task **B14**.  Paper: B §5.

For `k = 4, 5, 6` the cubic differential is replaced by the tables
`tbl4` (w = 10, β = 2), `tbl5` (w = 6, β = 1), `tbl6` (w = 5, β = 1) of `JSP773.Cert.EqBData*`,
and the exclusion is Theorem X again.

**The assembly** (identical for the three values of `k`; `interval_cases k` and then three
parallel blocks, or a private lemma taking `(w, beta, tb)` and the four certificate facts):
1. `onePole_degrees` / `twoPole_orders` give `1 ≤ m < n`;
   `OnePoleData.strict_degree_bound_equal` / `TwoPoleData.strict_degree_bound` (milestones) give
   `(k-1) n < k m`.
2. `localCert_of_certOK` (with `tbl?_nodup`, `tbl?_wt`, `tbl?_cert`) gives Theorem X's `hcert`
   for `s := tblSupp tbl?`, `tm := id`, `Cc := tblCoef tbl?`.
3. `thmX_slack_data` (with `tbl?_endpoint`) gives `x₀`, `hc₀`, `hpos`, `huniq`.
4. `hwt` is `tbl?_wt` transported along `List.mem_toFinset`.
5. The coordinates and the matching condition: `cenP`/`cenL`, `natDegree_cenP`, `cenL_facts`,
   `isMark_polyF` + `marksP_cenP` + `exists_lone` (one pole), `isMark_lauF` (two poles) — exactly
   as in `EqBBigOne` and `EqBBigTwo`.
6. `exclusion_onePole` / `exclusion_twoPole`.

Hints.
* Write the private lemma first, with hypotheses
  `(hk : 4 ≤ k) (hw : 1 ≤ w) (hbeta : 1 ≤ beta) (hnd …) (hwt …) (hcert …) (hep …)`, and the
  conclusion `IsEmpty (OnePoleData k k) ∧ IsEmpty (TwoPoleData k k)`; then the three cases are
  three applications.
* `interval_cases k` needs both bounds in context (`4 ≤ k`, `k ≤ 6`).
* Estimated 300 lines (plus the private lemma shared with `EqBBigTwo`'s plumbing).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset OAI.NumberTheory.Vojta.Unbounded.Four

attribute [local instance] Classical.decEq

/-- One pole: Theorem X applied to a verified coefficient table. -/
private theorem onePole_of_table {k w beta : ℕ} (hk4 : 4 ≤ k) (hw : 1 ≤ w) (hbeta : 1 ≤ beta)
    {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) (hep : endpointOK k w beta tb = true) :
    IsEmpty (OnePoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hmF, hdeg⟩ := onePole_degrees (by omega) D
  have hmG : 1 ≤ D.G.natDegree := by omega
  have hub : (k - 1) * D.G.natDegree < k * D.F.natDegree :=
    OnePoleData.strict_degree_bound_equal (by omega) D
  obtain ⟨t₀, ht₀, hc₀, hpos, huniq⟩ := thmX_slack_data hk4 hbeta hnd hep hmF hdeg hub
  obtain ⟨tstar, hlone⟩ := exists_lone D
  have hdf : (cenP K k D.F).natDegree = D.F.natDegree := natDegree_cenP hmF
  have hdg : (cenP K k D.G).natDegree = D.G.natDegree := natDegree_cenP hmG
  have hwt' : ∀ x ∈ tblSupp tb, (id x).wt = w := by
    intro x hx
    simp only [tblSupp, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨ex, hex, rfl⟩ := hx
    exact hwt ex hex
  refine exclusion_onePole (𝕜 := K) (k := k) (w := w) (ι := Term) hk4 hw
    (F := cenP K k D.F) (G := cenP K k D.G) (by rw [hdf]; exact hmF) (by rw [hdg]; exact hmG)
    (by rw [hdf, hdg]; omega) (δ := tstar) ?_ (s := tblSupp tb) (tm := id) (Cc := tblCoef tb)
    hwt' ?_ ?_ ht₀ hc₀ ?_
  · -- the matching condition
    intro τ hτ
    rw [isMark_polyF hk1 hmF, isMark_polyF hk1 hmG, marksP_cenP hk1 hmF, marksP_cenP hk1 hmG]
    constructor
    · intro hF; by_contra hG; exact hτ (hlone τ (Or.inl ⟨hF, hG⟩))
    · intro hG; by_contra hF; exact hτ (hlone τ (Or.inr ⟨hG, hF⟩))
  · -- the local certificates
    intro i hi j hj p q hp hq
    exact localCert_of_certOK hk4 hw hnd hwt hchk hi hj hp hq
  · -- positive slacks
    intro x hx hc
    rw [hdf, hdg]
    exact hpos x hx hc
  · -- the least slack is unique
    intro x hx hne hc
    rw [hdf, hdg]
    exact huniq x hx hne hc

/-- Two poles: Theorem X applied to a verified coefficient table. -/
private theorem twoPole_of_table {k w beta : ℕ} (hk4 : 4 ≤ k) (hw : 1 ≤ w) (hbeta : 1 ≤ beta)
    {tb : List (Term × ℤ)} (hnd : (tb.map Prod.fst).Nodup) (hwt : ∀ ex ∈ tb, ex.1.wt = w)
    (hchk : certOK k w tb = true) (hep : endpointOK k w beta tb = true) :
    IsEmpty (TwoPoleData k k) := by
  refine ⟨fun D => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hm, hmn⟩ := twoPole_orders (by omega) D
  have hn : 1 ≤ D.n := by omega
  have hub : (k - 1) * D.n < k * D.m := TwoPoleData.strict_degree_bound (by omega) le_rfl D
  obtain ⟨t₀, ht₀, hc₀, hpos, huniq⟩ := thmX_slack_data hk4 hbeta hnd hep hm hmn hub
  obtain ⟨hF0, hdF⟩ := cenL_facts (𝕜 := K) (k := k) hm D.F0 D.degF
  obtain ⟨hG0, hdG⟩ := cenL_facts (𝕜 := K) (k := k) hn D.G0 D.degG
  have hwt' : ∀ x ∈ tblSupp tb, (id x).wt = w := by
    intro x hx
    simp only [tblSupp, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨ex, hex, rfl⟩ := hx
    exact hwt ex hex
  refine exclusion_twoPole (𝕜 := K) (k := k) (w := w) (ι := Term) hk4 hw
    (F := cenL K k D.m D.F) (G := cenL K k D.n D.G) (m := D.m) (n := D.n)
    hm hn (by omega) hF0 hG0 hdF hdG ?_ (s := tblSupp tb) (tm := id) (Cc := tblCoef tb)
    hwt' ?_ hpos ht₀ hc₀ huniq
  · -- the matching condition
    intro τ hτ
    rw [isMark_lauF hk1 hm D.F0 D.degF hτ, isMark_lauF hk1 hn D.G0 D.degG hτ]
    exact D.matching τ hτ
  · -- the local certificates
    intro i hi j hj p q hp hq
    exact localCert_of_certOK hk4 hw hnd hwt hchk hi hj hp hq

/-- **Appendix B §5, one pole, `4 ≤ k ≤ 6`.** -/
theorem onePole_low {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) : IsEmpty (OnePoleData k k) := by
  interval_cases k
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl4_nodup tbl4_wt
      tbl4_cert tbl4_endpoint
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl5_nodup tbl5_wt
      tbl5_cert tbl5_endpoint
  · exact onePole_of_table (by norm_num) (by norm_num) (by norm_num) tbl6_nodup tbl6_wt
      tbl6_cert tbl6_endpoint

/-- **Appendix B §5, two poles, `4 ≤ k ≤ 6`.** -/
theorem twoPole_low {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) : IsEmpty (TwoPoleData k k) := by
  interval_cases k
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl4_nodup tbl4_wt
      tbl4_cert tbl4_endpoint
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl5_nodup tbl5_wt
      tbl5_cert tbl5_endpoint
  · exact twoPole_of_table (by norm_num) (by norm_num) (by norm_num) tbl6_nodup tbl6_wt
      tbl6_cert tbl6_endpoint

end JSP773.EqB
