import JSP773.DGen31
import JSP773.DThm31
import JSP773.DPar31

/-!
# §3.1's chain with the pole orders abstract

Mechanical `m`, `n`-abstract copies of `DCut31.excluded_of_cut_count`, `DCut31.excluded_of_108`,
`DFinal31.excluded_of_108_all_k` and `DThm31`'s three entries, with `hlone` replaced by
`TowerExclAll`.  The arithmetic lemmas they use (`DmR_div`, `T_bounds`, `hcut_of_cutMons_shift`,
`kl_lt_card_cutMons_area`, `core_ineq`, `big_of_p16`, ...) are `f`, `g`-free already and are
imported, not copied.  The source files stay read-only.

The second section does the same for `DPar31`'s weighted-cut chain, which is the one §3.1 now
cites: `exclusion_wt`, `no_relation_three_wt`, `excluded_of_cut_count_wt`, `excluded_of_108_wt`
and `excluded_of_cond1_all`.  That chain carries no lower bound on `p` at all, so the Laurent
entry built on it covers every `p ≥ 2`, and `excluded_of_cond1_p16_gen` below is kept only as the
record of how the bound came down.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset Polynomial JSP773.DFinal JSP773.DThm JSP773.DClip

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem excluded_of_cut_count_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb s₀ : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun p => p.2.2 = r ∧ expo k ℓ m n 3 p = E)).card ≤ s₀)
    (hcut : ∀ p ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ p.2.2 → i + j + 1 ≤ p.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_gen hm hn hcA hcB hAg hBg hNa hNb hAk
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn hslice ?_ hexcl
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hcut p (Finset.mem_filter.1 hp).1

theorem excluded_of_108_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ))
    {T : Fin 4 → ℝ} (hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    {Na Nb s₀ : ℕ} (hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na) (hNb : ∀ r, ⌈T r / ρ⌉₊ ≤ Nb)
    (hNa0 : 0 < Na) (hNb0 : 0 < Nb) (hAk : Na ≤ k)
    (hmn : m ≠ n)
    (hslice : ∀ E r : ℕ, ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₀)
    (hcut : ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + s₀ →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 pt)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hppos : 0 < pn := by omega
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_gen (s₀ := s₀) hm hn hcA hcB hAg hBg hNa0 hNb0 hAk
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hslice hcut hexcl

theorem excluded_of_108_all_k_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hlong : (k - 1) * n < k * m)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  -- `ρ > 1`, i.e. `m < n`
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]
      nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  -- the branch condition `(k-1)n < km` says `ρ < k/(k-1)`
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ k := by omega
    push_cast [Nat.cast_sub h1]; ring
  have hlongZ : ((k : ℤ) - 1) * n < (k : ℤ) * m := by
    have : ((k - 1 : ℕ) : ℤ) * n < (k : ℤ) * m := by exact_mod_cast hlong
    rwa [hk1] at this
  have key2 : ((k : ℤ) - 1) * pn < (k : ℤ) * qn := by
    have e1 : (k : ℤ) * ((m : ℤ) * pn) = (k : ℤ) * ((n : ℤ) * qn) := by rw [hrho]
    have h1 : (((k : ℤ) - 1) * n) * pn < ((k : ℤ) * m) * pn :=
      mul_lt_mul_of_pos_right hlongZ hpZ
    have key : (((k : ℤ) - 1) * pn) * n < ((k : ℤ) * qn) * n := by nlinarith [h1, e1]
    nlinarith [key, hnZ]
  -- hence a box narrower than the spacing
  have hkp : k < pn := by
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hmul : (k : ℤ) * qn ≤ (k : ℤ) * ((pn : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    have : (k : ℤ) < pn := by nlinarith [key2, hmul]
    exact_mod_cast this
  -- and `ρ (ℓ - 12) ≤ (k-1)^{-1} k (ℓ - 12) ≤ k`, since `ℓ - 12 ≤ k - 1`
  have hkρZ : (pn : ℤ) * ((ℓ : ℤ) - 12) ≤ (k : ℤ) * qn := by
    have hlkZ : (ℓ : ℤ) - 12 ≤ (k : ℤ) - 1 := by
      have : (ℓ : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlk
      linarith
    nlinarith [key2, hpZ, hlkZ]
  -- the data of the cut
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  set α : ℝ := 1 + 3 / (2 * (pn : ℝ)) with hαdef
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hρpos : (0 : ℝ) < ρ := by rw [hρdef]; positivity
  have hα1 : (1 : ℝ) ≤ α := by rw [hαdef]; have : (0:ℝ) < 3 / (2 * pn) := by positivity
                               linarith
  have hαpos : (0 : ℝ) < α := by linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_le_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 12) ≤ (k : ℝ) * (qn : ℝ) := by exact_mod_cast hkρZ
    linarith
  have hρmn : ρ = (n : ℝ) / (m : ℝ) := by
    rw [hρdef]
    have h : (m : ℝ) * pn = (n : ℝ) * qn := by exact_mod_cast hrho
    field_simp
    linarith [h]
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ with hTdef
  set Nb : ℕ := (Finset.univ.sup fun r : Fin 4 => ⌈T r / ρ⌉₊) + 1 with hNbdef
  have hNb0 : 0 < Nb := by rw [hNbdef]; omega
  have hNbge : ∀ r : Fin 4, T r ≤ ρ * Nb := by
    intro r
    have hceil : ⌈T r / ρ⌉₊ ≤ Nb := by
      refine le_trans (Finset.le_sup (f := fun r : Fin 4 => ⌈T r / ρ⌉₊) (Finset.mem_univ r)) ?_
      rw [hNbdef]; omega
    calc T r ≤ ρ * (⌈T r / ρ⌉₊ : ℝ) := le_mul_ceil hρpos
      _ ≤ ρ * (Nb : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hρpos.le
          exact_mod_cast hceil
  -- the four right sides sum to what (9) needs
  have hT : ∑ r, T r = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hkR : (0 : ℝ) < (k : ℝ) := by linarith
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  -- the count, with the box cutting the triangles in `a`
  have hMc : (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) / 2 ≤ α * (k : ℝ) := by
    have h1 : ((ℓ : ℝ) - 12) * ρ ≤ (k : ℝ) := by linarith [hkρ]
    nlinarith
  have hgt : k * ℓ < (cutMons α ρ T k Nb).card := by
    refine kl_lt_card_cutMons_clip (p := (pn : ℝ)) (q := (qn : ℝ)) hpR hqR hkR hρdef hαdef
      hk3 hl12 ?_ h9 hT hTpos hkpos ?_ hNbge
    · linarith [hkρ]
    · exact_mod_cast hMc
  -- and the two bookkeeping hypotheses
  exact excluded_of_cut_count_gen (s₀ := 1) hm hn hcA hcB hAg hBg hkpos hNb0 le_rfl hgt
    (by omega)
    (fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho (by omega) E r)
    (hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)) hexcl

/-- **§3.1 under hypothesis (1), for `s₀ = 1`.**  `ρ = n/m = p/q` in lowest terms,
`108 ≤ ℓ ≤ k`, the manuscript's slope window `(k-1)/ℓ ≤ ρ < k/(ℓ-1)`, and `k ≤ p`.
Every hypothesis of `excluded_of_108` is discharged inside. -/
theorem excluded_of_cond1_narrow_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    -- the manuscript's (1), with `A = k - 1` and `B = ℓ - 1`
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    -- `s₀ = 1`
    (hkp : k ≤ pn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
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
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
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
  refine excluded_of_108_gen (s₀ := 1) (Na := k) (Nb := ℓ) hm hn hcA hcB hAg hBg
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    (by omega) ?_ ?_ hexcl
  · exact fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho hkp E r
  · exact hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl)



/-! ### The general-`s₀` route: shrink the cut instead of the box

With `T r ≤ D_r/m - 3rρ - 3(s₀-1)` the uniform `hcut` of `excluded_of_cut_count` becomes
provable for **every** `s₀`: the tallest admissible tower over a column of row `r` reaches
`3(s₀-1)m + 3rn`, and that is exactly the margin the shrunk cut leaves.  The price is paid in
the count, which now has to clear `k·ℓ` with `∑ T r` smaller by `12(s₀-1)`. -/

/-- **§3.1 under hypothesis (1), for a general `s₀`.**  Same slope window as
`excluded_of_cond1_narrow`, but with no restriction on the lowest-terms numerator: the cut is
shrunk by `3(s₀-1)` (which makes the uniform `hcut` true for `s₀ = ⌊(k-1)/p⌋ + 1`) and the
count is asked to clear `k·ℓ` with that smaller cut.  `hbig` is exactly that count condition;
an exact-arithmetic scan says it holds for every admissible `(k, ℓ, p, q)` with `16 ≤ p`
(and fails for some with `p ≤ 15`). -/
theorem excluded_of_cond1_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    {ρ α : ℝ} (hρdef : ρ = (pn : ℝ) / (qn : ℝ)) (hαdef : α = 1 + 3 / (2 * (pn : ℝ)))
    (hSpos : 12 * (((k - 1) / pn : ℕ) : ℝ) < 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ))
    (hbig : 8 * α * ρ * ((k : ℝ) * (ℓ : ℝ))
      ≤ (2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (((k - 1) / pn : ℕ) : ℝ)) ^ 2)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpZ : (0 : ℤ) < (pn : ℤ) := by exact_mod_cast hppos
  have hqZ : (qn : ℤ) < (pn : ℤ) := by exact_mod_cast hqp
  have hmn : m < n := by
    have h2 : (m : ℤ) * pn < (n : ℤ) * pn := by
      rw [hrho]; nlinarith [hnZ, hqZ]
    have : (m : ℤ) < n := by nlinarith [h2, hpZ]
    exact_mod_cast this
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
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
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρmn, le_div_iff₀ hmR]
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hmn
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  have hU : ρ * ((ℓ : ℝ) - 1) < (k : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hqR]
    have : (pn : ℝ) * ((ℓ : ℝ) - 1) < (k : ℝ) * (qn : ℝ) := by exact_mod_cast hB
    linarith
  have hkρ : ρ * ((ℓ : ℝ) - 12) ≤ (k : ℝ) := by nlinarith [hρpos, hU]
  have hTb := T_bounds (k := k) (ℓ := ℓ) (m := m) (n := n) (ρ := ρ) (by omega) hρmn hρpos hL hU
  -- the shrunk cut
  set s₁ : ℕ := (k - 1) / pn with hs1def
  have hs1nn : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg _
  set T : Fin 4 → ℝ :=
    fun r => ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ - 3 * (s₁ : ℝ)
    with hTdef
  have hTsum : ∑ r, T r
      = 2 * (((k : ℝ) - 3) + ((ℓ : ℝ) - 12) * ρ) - 12 * (s₁ : ℝ) := by
    have hmR0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
    rw [Fin.sum_univ_four]
    simp only [hTdef, DmR]
    norm_num
    rw [hρmn]
    field_simp
    ring
  have hTpos : 0 < ∑ r : Fin 4, T r := by rw [hTsum]; linarith
  have hTl : ∀ r, T r ≤ ρ * (ℓ : ℝ) := by
    intro r
    have h := (hTb r).2
    rw [hTdef]
    simp only
    linarith
  -- the count
  have hMc : (∑ r : Fin 4, T r) / 4 ≤ α * k := by
    rw [hTsum]
    have : (k : ℝ) ≤ α * k := by nlinarith [hkR, hα1]
    linarith
  have harea : (k : ℝ) * (ℓ : ℝ) ≤ ((∑ r : Fin 4, T r) / 2) ^ 2 / (2 * α * ρ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α * ρ), hTsum]
    linarith only [hbig]
  have hgt : k * ℓ < (cutMons α ρ T k ℓ).card := by
    refine Shift.kl_lt_card_cutMons_area (k' := k) (ℓ' := ℓ) hρpos hαpos hTpos hkpos hMc
      (fun r => by push_cast; linarith [hTl r]) ?_
    push_cast
    exact harea
  have hslice : ∀ E r : ℕ, ((range k ×ˢ (range ℓ ×ˢ range (3 + 1))).filter
      (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ s₁ + 1 := by
    intro E r
    have := slice_card_le (k := k) (ℓ := ℓ) (m := m) (n := n) (A₀ := k) (B₀ := ℓ)
      (P := pn) (Q := qn) hm hn hppos hcop hrho E r
    rw [hs1def]
    exact this
  have hcut : ∀ pt ∈ cutMons α ρ T k ℓ, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + (s₁ + 1) →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
    refine Shift.hcut_of_cutMons_shift (s₀ := s₁ + 1) (by omega) (le_of_lt hmn) hα1 hρ1 hρmn ?_
    intro r
    rw [hTdef]
    push_cast
    linarith
  exact excluded_of_cut_count_gen (s₀ := s₁ + 1) hm hn hcA hcB hAg hBg hkpos
    (by omega) le_rfl hgt (by omega) hslice hcut hexcl

/-- **§3.1 under hypothesis (1), with nothing left to supply, for every `16 ≤ p`.**
`ρ = n/m = p/q` in lowest terms, `108 ≤ ℓ ≤ k`, the manuscript's window
`(k-1)/ℓ ≤ ρ < k/(ℓ-1)`, and `16 ≤ p`.  Every hypothesis of `excluded_of_cut_count` is
discharged inside, for the full `s₀ = ⌊(k-1)/p⌋ + 1`. -/
theorem excluded_of_cond1_p16_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hp16 : 16 ≤ pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hppos : 0 < pn := by omega
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  set ρ : ℝ := (pn : ℝ) / (qn : ℝ) with hρdef
  have hρ1 : (1 : ℝ) ≤ ρ := by
    rw [hρdef, le_div_iff₀ hqR]
    have : (qn : ℝ) ≤ (pn : ℝ) := by exact_mod_cast le_of_lt hqp
    linarith
  have hL : (k : ℝ) - 1 ≤ ρ * (ℓ : ℝ) := by
    rw [hρdef, div_mul_eq_mul_div, le_div_iff₀ hqR]
    have : ((k : ℝ) - 1) * (qn : ℝ) ≤ (pn : ℝ) * (ℓ : ℝ) := by exact_mod_cast hA
    linarith
  obtain ⟨hSpos, hbig⟩ :=
    big_of_p16 (k := k) (ℓ := ℓ) (pn := pn) (ρ := ρ) (α := 1 + 3 / (2 * (pn : ℝ)))
      hl108 hkN hp16 hρ1 rfl hL
  exact excluded_of_cond1_gen hm hn hcA hcB hAg hBg (by omega) hq1 hqp hcop hl108 hlk hrho
    hA hB hρdef rfl (by linarith [hSpos]) hbig hexcl


/-! ## The weighted-cut chain, with the pole orders abstract -/
section Weighted
open JSP773.DPar

/-- **`DPar.exclusion_wt` with the pole orders abstract.** -/
theorem exclusion_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v P Q : ℕ} (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hmn : m ≠ n)
    {dom : ℕ × ℕ × ℕ → Prop} {R : ℕ → ℕ → 𝕜[X]}
    (hRdeg : ∀ a b, (R a b).natDegree ≤ 3)
    (hRne : ∃ a < A₀, ∃ b < B₀, R a b ≠ 0)
    (hT0 : Cond3 R cA cB k ℓ A₀ B₀ 3 1 1)
    (hsupp : ∀ a b r, (R a b).coeff r ≠ 0 →
      ∃ c ∈ Sset, a ≤ c.1 ∧ b ≤ c.2.1 ∧ r = c.2.2 ∧ dom c)
    (hcstar : ∃ c ∈ Sset, (R c.1 c.2.1).coeff c.2.2 ≠ 0 ∧
      ∀ q ∈ Sset, dom q → expo k ℓ m n 3 q
        ≤ expo k ℓ m n 3 c)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hRne⟩ := hRne
  obtain ⟨cs, hcsS, hcsne, hcsmax⟩ := hcstar
  -- the support of the relation sits inside the box
  have hbox' : ∀ a b r, (R a b).coeff r ≠ 0 → a < A₀ ∧ b < B₀ := by
    intro a b r hne
    obtain ⟨p, hpS, h1, h2, _, _⟩ := hsupp a b r hne
    obtain ⟨hp1, hp2⟩ := hbox p hpS
    exact ⟨by omega, by omega⟩
  have hmemq : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      (a, b, r) ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)) := by
    intro a b r hr hne
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ha,
      Finset.mem_product.2 ⟨Finset.mem_range.2 hb,
        Finset.mem_range.2 (show r < 3 + 1 by omega)⟩⟩
  have hlead : (R a₁ b₁).coeff (R a₁ b₁).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hex : ∃ p ∈ range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1)), (R p.1 p.2.1).coeff p.2.2 ≠ 0 :=
    ⟨(a₁, b₁, (R a₁ b₁).natDegree),
      hmemq _ _ _ (by have := hRdeg a₁ b₁; omega) hlead, hlead⟩
  obtain ⟨E₀, ⟨q₀, hq₀box, hq₀ne, hq₀E⟩, hmaxbox⟩ :=
    exists_max_expo (k := k) (ℓ := ℓ) (m := m) (n := n) (w := 3) R hex
  have hmax : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) ≤ E₀ := fun a b r hr hne =>
    hmaxbox (a, b, r) (hmemq a b r hr hne) hne
  -- the group: the monomials of the support with the largest exponent
  set G := (range A₀ ×ˢ (range B₀ ×ˢ range (3 + 1))).filter
      (fun p => (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀)
    with hGdef
  have hGiff : ∀ p : ℕ × ℕ × ℕ, p ∈ G ↔ (p.1 < A₀ ∧ p.2.1 < B₀ ∧ p.2.2 < 3 + 1) ∧
      ((R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧ expo k ℓ m n 3 p = E₀) := by
    intro p
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hx, hy⟩ := Finset.mem_product.1 h1
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
      exact ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1, Finset.mem_range.1 hy2⟩, h2⟩
    · rintro ⟨⟨hx, hy1, hy2⟩, h2⟩
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hx,
        Finset.mem_product.2 ⟨Finset.mem_range.2 hy1, Finset.mem_range.2 hy2⟩⟩, h2⟩
  have hGmem : ∀ p ∈ G, p.2.2 ≤ 3 ∧ (R p.1 p.2.1).coeff p.2.2 ≠ 0 ∧
      expo k ℓ m n 3 p = E₀ := by
    intro p hp
    obtain ⟨⟨_, _, h3⟩, h4, h5⟩ := (hGiff p).1 hp
    exact ⟨by omega, h4, h5⟩
  have hGA : ∀ p ∈ G, p.1 < A₀ := fun p hp => ((hGiff p).1 hp).1.1
  have hGB : ∀ p ∈ G, p.2.1 < B₀ := fun p hp => ((hGiff p).1 hp).1.2.1
  have hG : ∀ a b r, r ≤ 3 → (R a b).coeff r ≠ 0 →
      expo k ℓ m n 3 (a, b, r) = E₀ → (a, b, r) ∈ G := by
    intro a b r hr hne hE
    obtain ⟨ha, hb⟩ := hbox' a b r hne
    exact (hGiff _).2 ⟨⟨ha, hb, show r < 3 + 1 by omega⟩, hne, hE⟩
  have hq₀G : q₀ ∈ G := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq₀box
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.1 hy
    exact (hGiff q₀).2 ⟨⟨Finset.mem_range.1 hx, Finset.mem_range.1 hy1,
      Finset.mem_range.1 hy2⟩, hq₀ne, hq₀E⟩
  -- **the group lies inside `Sset`**: the largest `dom`-exponent survives the shift, so every
  -- monomial of the group is dominated by a `dom`-monomial of the same exponent, hence equals it
  have hcsE : expo k ℓ m n 3 cs ≤ E₀ := by
    exact hmax cs.1 cs.2.1 cs.2.2 (by have := hr3 cs hcsS; omega) hcsne
  have hGS : ∀ z ∈ G, z ∈ Sset := by
    rintro ⟨za, zb, zr⟩ hz
    obtain ⟨hzr, hzne, hzE⟩ := hGmem _ hz
    obtain ⟨c, hcS, h1, h2, h3, hdc⟩ := hsupp za zb zr hzne
    have hzc : expo k ℓ m n 3 (za, zb, zr)
        ≤ expo k ℓ m n 3 c := by
      have h := expo_mono k ℓ m n 3 (r := zr) h1 h2
      rwa [show (c.1, c.2.1, zr) = c by rw [h3]] at h
    have hce : expo k ℓ m n 3 c
        = expo k ℓ m n 3 (za, zb, zr) := by
      have h4 := hcsmax c hcS hdc
      omega
    obtain ⟨he1, he2⟩ := expo_eq_imp (k := k) (ℓ := ℓ) (w := 3) hm hn h1 h2
      (by rw [← hce]; rw [show (c.1, c.2.1, zr) = c by rw [h3]])
    have hzc2 : (za, zb, zr) = c := by rw [he1, he2, h3]
    rw [hzc2]; exact hcS
  -- the top row of the group, and inside it the monomial with the largest `a`
  obtain ⟨p₁, hp₁, hp₁max⟩ := Finset.exists_max_image G (fun p => p.2.2) ⟨q₀, hq₀G⟩
  set F := G.filter (fun p => p.2.2 = p₁.2.2) with hFdef
  have hFmem : ∀ z : ℕ × ℕ × ℕ, z ∈ F ↔ z ∈ G ∧ z.2.2 = p₁.2.2 := by
    intro z; rw [hFdef, Finset.mem_filter]
  have hFne : F.Nonempty := ⟨p₁, (hFmem p₁).2 ⟨hp₁, rfl⟩⟩
  obtain ⟨p₂, hp₂F, hp₂max⟩ := Finset.exists_max_image F (fun p => p.1) hFne
  have hp₂G : p₂ ∈ G := ((hFmem p₂).1 hp₂F).1
  have hp₂r : p₂.2.2 = p₁.2.2 := ((hFmem p₂).1 hp₂F).2
  -- the spacing bound at `p₂`
  have hspace : 2 * P * (F.card - 1) ≤ p₂.1 := by
    refine two_mul_le_max_of_row (k := k) (ℓ := ℓ) (E := E₀) (r := p₁.2.2) (B₀ := B₀)
      hm hn hPQ hPQρ ?_ ?_ ?_ hp₂F hp₂max
    · intro z hz
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      exact ⟨⟨hGB z hzG, (hGmem z hzG).1⟩, hzr, (hGmem z hzG).2.2⟩
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hu z (hGS z hzG)
      have e2 := hu z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
    · intro z hz z' hz'
      obtain ⟨hzG, hzr⟩ := (hFmem z).1 hz
      obtain ⟨hz'G, hz'r⟩ := (hFmem z').1 hz'
      have e1 := hv z (hGS z hzG)
      have e2 := hv z' (hGS z' hz'G)
      rw [hzr] at e1; rw [hz'r] at e2
      omega
  have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne
  -- condition (3) on the whole double tower
  have hBcol : ∀ p ∈ G, ∀ j : ℕ, p.2.1 + j * (3 + 1 - 1) < widths B₀ 3 1 j := by
    intro p hp j
    have h1 := hGB p hp
    simp only [widths]
    have h2 : j * (3 + 1) = j * 3 + j := by ring
    omega
  have hT := iterFamXY_cond3 (R := R) (cA := cA) hcB hAg hBg hRdeg
    (fun i => widths_step A₀ 3 1 i) (fun j => widths_step B₀ 3 1 j)
    hlast_three hlastY_three (by rw [widths_zero, widths_zero]; exact hT0)
  -- the cut, paid only at `p₂`
  have hcutq : ∀ i j : ℕ, j ≤ p₁.2.2 → i + j + 1 ≤ p₁.2.2 + F.card →
      ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p₂ := by
    intro i j hj hij
    have heq : ((i * (3 + 1 - 1) * m + j * (3 + 1 - 1) * n : ℕ) : ℤ)
        = ((i * 3 * m + j * 3 * n : ℕ) : ℤ) := by norm_num
    rw [heq]
    exact hwt p₂ (hGS p₂ hp₂G) (F.card - 1) hspace i j (by omega) (by omega)
  have hcard₀ : (G.filter (fun p => p.2.2 = p₁.2.2)).card ≤ F.card := by rw [hFdef]
  have hinjG := hinj_of_expo (𝕜 := 𝕜) hAg hm hn
    (fun p hp => lt_of_lt_of_le (hGA p hp) hAk) (fun p hp => (hGmem p hp).2.2)
    (fun p hp => (hGmem p hp).1)
  have hinj₀ : ∀ p ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      ∀ q ∈ G.filter (fun p => p.2.2 = p₁.2.2),
      (alphaV Ag p : 𝕜) = alphaV Ag q → p = q := fun p hp q hq h =>
    hinjG p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 h
  have hm0 : ((m : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hρne : (n : 𝕜) / (m : 𝕜) - 1 ≠ 0 := by
    intro h
    have h' : (n : 𝕜) / (m : 𝕜) = 1 := eq_of_sub_eq_zero h
    field_simp at h'
    exact hmn (Nat.cast_injective h').symm
  exact hexcl A₀ B₀ F.card R hRdeg hT E₀ G p₁.2.2 hmax hG hGmem
    (hAcol_widths hGA) hBcol p₂ hp₂G hcutq
    (((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜)) ((n : 𝕜) / (m : 𝕜)) hρne
    (hlin_of_level (𝕜 := 𝕜) (E₀ := E₀) hAg hBg hm hn
      (ρ := (n : 𝕜) / (m : 𝕜))
      (κ := ((E₀ : 𝕜) - 3 * ((n : 𝕜) - 1 + k * m)) / (m : 𝕜))
      (by field_simp) (by push_cast; field_simp)
      (fun p hp => (hGmem p hp).1) (fun p hp => (hGmem p hp).2.2))
    hp₁max hcard₀ hinj₀ p₂ hp₂G hp₂r

/-- **`DPar.no_relation_three_wt` with the pole orders abstract.** -/
theorem no_relation_three_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {A₀ B₀ u v P Q : ℕ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hAk : A₀ ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (Sset : Finset (ℕ × ℕ × ℕ))
    (hbox : ∀ p ∈ Sset, p.1 < A₀ ∧ p.2.1 < B₀) (hr3 : ∀ p ∈ Sset, p.2.2 < 4)
    (hu : ∀ p ∈ Sset, (p.1 + (k - 1) * p.2.2) % 2 = u % 2)
    (hv : ∀ p ∈ Sset, (p.2.1 + (ℓ - 1) * p.2.2) % 2 = v % 2)
    (hcard : Hn k u * Hn ℓ v < Sset.card)
    (hmn : m ≠ n)
    (hwt : ∀ p ∈ Sset, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 → i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨gc, ⟨pS, hpS, hgpS⟩, hRdeg, hRne, hT0⟩ :=
    cond3_of_class_overflow_fam cA cB hA₀ hB₀ Sset hbox hr3 hu hv hcard
  have hdomne : (Sset.filter (fun q => gc q ≠ 0)).Nonempty :=
    ⟨pS, Finset.mem_filter.2 ⟨hpS, hgpS⟩⟩
  obtain ⟨cs, hcsmem, hcsmax⟩ := Finset.exists_max_image (Sset.filter (fun q => gc q ≠ 0))
    (fun q => expo k ℓ m n 3 q) hdomne
  obtain ⟨hcsS, hcsg⟩ := Finset.mem_filter.1 hcsmem
  exact exclusion_wt_gen hm hn hcA hcB hAg hBg hAk hPQ hPQρ Sset hbox hr3 hu hv hmn
    (dom := fun c => gc c ≠ 0) hRdeg hRne hT0
    (fun a b r hne => supp_shift_famOf hne)
    ⟨cs, hcsS, coeff_shift_famOf_max hm hn _ _ hbox hcsS hcsg
      (fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)),
     fun q hq hgq => hcsmax q (Finset.mem_filter.2 ⟨hq, hgq⟩)⟩
    hwt hexcl

/-- **`DPar.excluded_of_cut_count_wt` with the pole orders abstract.** -/
theorem excluded_of_cut_count_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb P Q : ℕ} (hNa : 0 < Na) (hNb : 0 < Nb) (hAk : Na ≤ k)
    (hPQ : Nat.Coprime P Q)
    (hPQρ : (m : ℤ) * P = (n : ℤ) * Q)
    (hgt : k * ℓ < (cutMons α ρ T Na Nb).card)
    (hmn : m ≠ n)
    (hwt : ∀ p ∈ cutMons α ρ T Na Nb, ∀ s : ℕ, 2 * P * s ≤ p.1 → ∀ i j : ℕ, j ≤ p.2.2 →
      i + j ≤ p.2.2 + s →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ)
        < slack k ℓ m n 3 1 1 p)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  obtain ⟨u, hu2, v, hv2, hcard⟩ := exists_overflow_class (k' := k) (ℓ' := ℓ) hgt
  have hu' : u % 2 = u := Nat.mod_eq_of_lt (Finset.mem_range.1 hu2)
  have hv' : v % 2 = v := Nat.mod_eq_of_lt (Finset.mem_range.1 hv2)
  refine no_relation_three_wt_gen hm hn hcA hcB hAg hBg hNa hNb hAk hPQ hPQρ
    ((cutMons α ρ T Na Nb).filter fun p => clsX k p = u ∧ clsY ℓ p = v)
    ?_ ?_ ?_ ?_ hcard hmn ?_ hexcl
  · intro p hp
    have h := mem_cutMons (Finset.mem_filter.1 hp).1
    exact ⟨h.1, h.2.1⟩
  · intro p hp
    exact (mem_cutMons (Finset.mem_filter.1 hp).1).2.2
  · intro p hp
    rw [hu']
    exact (Finset.mem_filter.1 hp).2.1
  · intro p hp
    rw [hv']
    exact (Finset.mem_filter.1 hp).2.2
  · intro p hp
    exact hwt p (Finset.mem_filter.1 hp).1

/-- **`DPar.excluded_of_108_wt` with the pole orders abstract.** -/
theorem excluded_of_108_wt_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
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
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hpR : (0 : ℝ) < (pn : ℝ) := by exact_mod_cast hppos
  have hqR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hq1
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hk108 : (108 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
  have hk3 : 0 ≤ (k : ℝ) - 3 := by linarith
  have hl12 : 0 ≤ (ℓ : ℝ) - 12 := by linarith
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have h9 : 48 * (pn : ℝ) + 12 * (qn : ℝ) + 3 * (ℓ : ℝ) ≤ 2 * (pn : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast nine_of_108 hp2 hqp hl108
  have hTpos : 0 < ∑ r : Fin 4, T r := by
    rw [hT]
    have hmul : 0 ≤ ((ℓ : ℝ) - 12) * ρ := mul_nonneg hl12 hρpos.le
    linarith
  exact excluded_of_cut_count_wt_gen hm hn hcA hcB hAg hBg hNa0 hNb0 hAk hcop hPQρ
    (kl_lt_card_cutMons_of_pos hpR hqR hkR hρdef hαdef hk3 hl12 hkρ h9 hT hTpos hNa hNb)
    hmn hwt hexcl

/-- **`DPar.excluded_of_cond1_all` with the pole orders abstract.**  This is the statement the
Laurent entry should cite for §3.1: the manuscript's (1) with `A = k - 1`, `B = ℓ - 1`, and no
lower bound on `p`. -/
theorem excluded_of_cond1_all_gen
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    -- the manuscript's (1), with `A = k - 1` and `B = ℓ - 1`
    (hA : ((k : ℤ) - 1) * qn ≤ (pn : ℤ) * ℓ)
    (hB : (pn : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * qn)
    (hexcl : TowerExclAll cA cB k ℓ Ag Bg m n) :
    False := by
  classical
  have hkN : 108 ≤ k := le_trans hl108 hlk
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
  have hl108R : (108 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl108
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
  refine excluded_of_108_wt_gen (Na := k) (Nb := ℓ) hm hn hcA hcB hAg hBg
    hp2 hq1 hqp hl108 hlk hρdef hαdef hkρ hT hNa hNb hkpos (by omega) le_rfl
    hcop hrho (by omega) ?_ hexcl
  exact hwt_of_cutMons (by omega) (le_of_lt hmn) hppos hαdef hρmn (fun r => le_rfl)

end Weighted

end JSP773.DSec1
