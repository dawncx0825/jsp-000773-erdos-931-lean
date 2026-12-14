import JSP773.DLApply

/-!
# §3.1 on the band `31 ≤ ℓ ≤ 107`, `k ≥ 234`

The §3.1 chain (`DPar31`, and its pole-order-abstract copy in `DGen31b`) never uses `108 ≤ ℓ` for
anything but three facts:

* the slope-level inequality (9), `48p + 12q + 3ℓ ≤ 2pℓ` (no `k` in it), which reaches
  `kl_lt_card_cutMons_of_pos` as `h9`;
* `0 ≤ k - 3` and `0 < k`, read off `108 ≤ ℓ ≤ k`;
* `0 ≤ ℓ - 12`.

So this file restates the chain's last two steps with (9) and `12 ≤ ℓ ≤ k` as hypotheses
(`excluded_of_nine_wt_gen`, `excluded_of_cond1_nine_gen`), and supplies (9) on the new band from
the manuscript's lower slope bound `(k - 1) q ≤ p ℓ` (`nine_of_window`).

**Arithmetic.**  At `q = 1` the window turns (9) into the pair-level cut
`ℓ (3ℓ + 12) ≤ 2 (ℓ - 24)(k - 1)`; for `q ≥ 1` the same cut still gives (9), since
`3ℓ² ≤ 3qℓ²`.  At `k = 234` its margin `D(ℓ) = 466 (ℓ - 24) - ℓ (3ℓ + 12)` satisfies

`76 · D(ℓ) = 7 (107 - ℓ) + 3047 (ℓ - 31) + 228 (ℓ - 31)(107 - ℓ)`,

each term nonnegative on `31 ≤ ℓ ≤ 107`; everything is computed in `ℤ`, so there is no truncated
subtraction.  `234` is sharp at `ℓ = 31` (`D(31) = 7`, while `k = 233` falls short by `7`).

Nothing existing is changed: `nine_of_108`, `excluded_of_108_wt(_gen)` and
`excluded_of_cond1_all(_gen)` keep their statements and proofs; the entries here sit beside them.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial JSP773.DFinal JSP773.DThm JSP773.DClip JSP773.DPar

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-! ### The arithmetic -/

/-- **The pair-level cut at `k = 234`, on `31 ≤ ℓ ≤ 107`**, via the identity
`76 · D(ℓ) = 7 (107 - ℓ) + 3047 (ℓ - 31) + 228 (ℓ - 31)(107 - ℓ)`. -/
lemma pairCut_234 {ℓ : ℤ} (h31 : 31 ≤ ℓ) (h107 : ℓ ≤ 107) :
    ℓ * (3 * ℓ + 12) ≤ 2 * (ℓ - 24) * 233 := by
  have hid : 76 * (2 * (ℓ - 24) * 233 - ℓ * (3 * ℓ + 12))
      = 7 * (107 - ℓ) + 3047 * (ℓ - 31) + 228 * ((ℓ - 31) * (107 - ℓ)) := by ring
  have h1 : 0 ≤ (ℓ - 31) * (107 - ℓ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 76 * (2 * (ℓ - 24) * 233 - ℓ * (3 * ℓ + 12)) := by
    rw [hid]; nlinarith
  linarith

/-- `234` is sharp at `ℓ = 31`: the pair-level cut fails at `k = 233` by `7`. -/
example : ((31 : ℤ) * (3 * 31 + 12) - 2 * (31 - 24) * 232) = 7 := by norm_num

/-- **(9) on the band.**  `31 ≤ ℓ ≤ 107`, `k ≥ 234` and the window's lower bound
`(k - 1) q ≤ p ℓ` give `48p + 12q + 3ℓ ≤ 2pℓ`. -/
theorem nine_of_window {k ℓ pn qn : ℕ} (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk : 234 ≤ k)
    (hq1 : 1 ≤ qn) (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ) :
    48 * pn + 12 * qn + 3 * ℓ ≤ 2 * pn * ℓ := by
  have hD := pairCut_234 (ℓ := (ℓ : ℤ)) (by exact_mod_cast hl31) (by exact_mod_cast hl107)
  have hL31 : (31 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hl31
  have hK : (234 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hQ : (1 : ℤ) ≤ (qn : ℤ) := by exact_mod_cast hq1
  have hL24 : (0 : ℤ) ≤ (ℓ : ℤ) - 24 := by linarith
  -- the pair-level cut at this `k`
  have h2 : (ℓ : ℤ) * (3 * ℓ + 12) ≤ 2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1) := by
    have : 2 * ((ℓ : ℤ) - 24) * 233 ≤ 2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- times `q`, then the window
  have h3 : (qn : ℤ) * ((ℓ : ℤ) * (3 * ℓ + 12)) ≤ 2 * ((ℓ : ℤ) - 24) * ((pn : ℤ) * ℓ) := by
    calc (qn : ℤ) * ((ℓ : ℤ) * (3 * ℓ + 12))
        ≤ (qn : ℤ) * (2 * ((ℓ : ℤ) - 24) * ((k : ℤ) - 1)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 2 * ((ℓ : ℤ) - 24) * (((k : ℤ) - 1) * qn) := by ring
      _ ≤ 2 * ((ℓ : ℤ) - 24) * ((pn : ℤ) * ℓ) :=
          mul_le_mul_of_nonneg_left hA (by linarith)
  -- `3ℓ² ≤ 3qℓ²`
  have h4 : 3 * ((ℓ : ℤ) * ℓ) ≤ 3 * ((qn : ℤ) * ((ℓ : ℤ) * ℓ)) := by
    have : (0 : ℤ) ≤ (ℓ : ℤ) * ℓ := by positivity
    nlinarith
  have h5 : (ℓ : ℤ) * (48 * pn + 12 * qn + 3 * ℓ) ≤ (ℓ : ℤ) * (2 * pn * ℓ) := by
    nlinarith
  have hLpos : (0 : ℤ) < (ℓ : ℤ) := by linarith
  have h6 : (48 * pn + 12 * qn + 3 * ℓ : ℤ) ≤ 2 * pn * ℓ := le_of_mul_le_mul_left h5 hLpos
  exact_mod_cast h6

/-! ### The chain's last two steps, with (9) as a hypothesis -/

section Weighted

/-- **`excluded_of_108_wt_gen` with (9) in place of `108 ≤ ℓ`.**  The only other use of the old
bound was `0 ≤ k - 3` and `0 ≤ ℓ - 12`, so `12 ≤ ℓ ≤ k` replaces it. -/
theorem excluded_of_nine_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn)
    (hl12 : 12 ≤ ℓ) (hlk : ℓ ≤ k)
    (h9N : 48 * pn + 12 * qn + 3 * ℓ ≤ 2 * pn * ℓ)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hcop : Nat.Coprime pn qn)
    (hPQρ : (m : ℤ) * pn = (n : ℤ) * qn)
    (hmn : m ≠ n)
    (hwt : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * pn * s ≤ pt.1 → ∀ i j : ℕ, j ≤ pt.2.2 →
      i + j ≤ pt.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 pt)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hppos : 0 < pn := by omega
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk12R : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hl12 hlk)
  have hl12R : (12 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl12
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12' : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast h9N
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12' hρpos.le
    linarith
  exact excluded_of_cut_count_wt_gen hm hn hcA hcB hAg hBg hNa0 hNb0 hAk hcop hPQρ
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12' hkρ h9 hT hTpos hNa hNb)
    hmn hwt hexcl

/-- **`excluded_of_cond1_all_gen` with (9) in place of `108 ≤ ℓ`.**  Same proof, line for line;
only the length hypotheses differ. -/
theorem excluded_of_cond1_nine_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl12 : 12 ≤ ℓ) (hlk : ℓ ≤ k)
    (h9N : 48 * pn + 12 * qn + 3 * ℓ ≤ 2 * pn * ℓ)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  -- `ρ > 1`
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by
    rw [hαdef]; have : (0 : ℝ) < 3 / (2 * pn) := by positivity
    linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  -- hypothesis (1), in `ℝ`
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  -- the cut data
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU
  -- `hNa` with `Na = k` : `T r / α ≤ T r ≤ k`
  have hNa : ∀ r, ⌈T r / α⌉₊ ≤ k := by
    intro r
    refine Nat.ceil_le.2 ?_
    rcases le_or_gt (T r) 0 with h | h
    · have : T r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hαpos.le
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      calc T r / α ≤ 0 := by assumption
        _ ≤ (k : ℝ) := this
    · have hle : T r / α ≤ T r := by
        rw [div_le_iff₀ hαpos]; nlinarith [h, hα1]
      exact le_trans hle (hTb r).1
  -- `hNb` with `Nb = ℓ` : `T r / ρ ≤ ℓ`
  have hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ ℓ := by
    intro r
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hρpos]
    have := (hTb r).2
    rw [hTdef]
    simpa [mul_comm] using this
  -- `hkρ`
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  -- `hT`
  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  refine excluded_of_nine_wt_gen (Na := k) (Nb := ℓ) hm hn hcA hcB hAg hBg
    hp2 hq1 hl12 hlk h9N hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    hcop hrho (by omega) ?_ hexcl
  exact hwt_of_cutMons (by omega) (le_of_lt hmn) hppos hαdef hρmn (fun r => le_rfl)

end Weighted

/-! ### The band `31 ≤ ℓ ≤ 107`, `k ≥ 234` -/

/-- **§3.1 on the new band, pole orders abstract.**  `ρ = n/m = p/q` in lowest terms,
`31 ≤ ℓ ≤ 107`, `234 ≤ k`, and the manuscript's window (1).  `ℓ ≤ k` is automatic. -/
theorem excluded_of_cond1_234_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk234 : 234 ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False :=
  excluded_of_cond1_nine_gen hm hn hcA hcB hAg hBg hp2 hq1 hqp hcop (by omega) (by omega)
    (nine_of_window hl31 hl107 hk234 hq1 hA) hrho hA hB hexcl

/-- **One-pole case on the new band**, in the shape of `DPar.excluded_of_cond1_all`
(`f`, `g`, `hlone`), with `108 ≤ ℓ ≤ k` replaced by `31 ≤ ℓ ≤ 107`, `234 ≤ k`. -/
theorem excluded_of_cond1_234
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
  excluded_of_cond1_234_gen hf hg hcA hcB hAg hBg hp2 hq1 hqp hcop hl31 hl107 hk234 hrho hA hB
    (towerExcl_three hf hg hcA hcB hAg hBg hlone)

/-- **Two-pole case on the new band**, in the shape of `excluded_of_cond1_all_two_pole`
(product-form matching, the lower count bound discharged by `LCount`, the strict upper bound
still an input). -/
theorem excluded_of_cond1_234_two_pole {F G : 𝕜[X]} {k ℓ m n Ag Bg : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0)
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    (hprod : ∀ τ : 𝕜, τ ≠ 0 → ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0))
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl31 : 31 ≤ ℓ) (hl107 : ℓ ≤ 107) (hk234 : 234 ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hstrict : Bg * n < k * m) :
    False :=
  excluded_of_cond1_234_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop hl31 hl107 hk234 hrho
    (hA_of_count hn hAg (by omega) hrho
      (JSP773.LCount.lower_bound_of_matching' hm hn hF hG hF0 hG0 hAg hprod))
    (hB_of_count hm hBg hq1 hrho hstrict)
    (towerExcl_three_two hm hn (by omega) (by omega) (toInt_natDegree hm hF)
      (toInt_natDegree hn hG) (toInt_eval_zero hm hF0) (toInt_eval_zero hn hG0) hcA hcB
      (hmatch_int_of_prod hprod))

end JSP773.DSec1

end
