import JSP773.DArith31
import JSP773.DClip31

/-!
# §3.1 on the band `(k-1)n < km`

`JSP773.DSec1.excluded_of_108` still asks the caller for three things: `hmn` (unequal lengths),
`hslice` (at most `s₀` monomials of the box share a level) and `hcut` (every column of (8) has
slack above the tower's exponents), and it asks for a box that **contains** all four triangles
(`hNa : ∀ r, ⌈T r / α⌉₊ ≤ Na` with `Na ≤ k`).

This file discharges all of it on the band where `(k - 1)n < km`.  There `ρ = p/q < k/(k - 1)`,
hence `p > k ≥ Na`, hence `s₀ = 1`: a level set of the box meets each row at most once.  With
`s₀ = 1` the tower is `i + j ≤ r` steps long, so the margin `hcut` needs is only `3rn`, which is
exactly the `3rρ` that the right side of (8) already subtracts.  The count then comes from
`JSP773.DClip.kl_lt_card_cutMons_clip`, which needs no containment in the `a` direction.

**Scope (corrected after review).**  `(k-1)n < km` is *not* a hypothesis of the manuscript's
§3.1.  Put beside the manuscript's own slope window (1) `(k-1)/ℓ ≤ ρ < k/(ℓ-1)` it forces
`(k-1)^2 < kℓ`, i.e. `k ≤ ℓ + 1`, so this file covers only that band.  Under (1) itself the
containment `hNa` is free (all four `T r` are `< k`), and §3.1 is closed for every `16 ≤ p` in
`DThm31.lean`.  The clipped count here is still what removes the containment demand in general.

Main results:
* `mem_cutMons_cut` — the cut inequality carried by membership in `cutMons`.
* `hcut_of_cutMons` — `hcut` for `s₀ = 1`, from membership alone.
* `hslice_of_narrow` — `hslice` with `s₀ = 1`, from `Na ≤ p`.
* `excluded_of_108_all_k` — §3.1 with every hypothesis discharged, on that band.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DFinal

open Finset Polynomial JSP773.DSec1 JSP773.DClip

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-! ### What membership in `cutMons` says -/

/-- A monomial of `cutMons` lies under the cut of its own row. -/
lemma mem_cutMons_cut {α ρ : ℝ} {T : Fin 4 → ℝ} {Na Nb : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ cutMons α ρ T Na Nb) :
    ∃ r : Fin 4, (r : ℕ) = p.2.2 ∧ α * p.1 + ρ * p.2.1 < T r := by
  classical
  rw [cutMons, Finset.mem_biUnion] at hp
  obtain ⟨r, -, hr⟩ := hp
  rw [Finset.mem_image] at hr
  obtain ⟨z, hz, hzp⟩ := hr
  rw [cutPts, Finset.mem_filter] at hz
  refine ⟨r, ?_, ?_⟩
  · subst hzp; rfl
  · subst hzp; exact hz.2

/-! ### `hcut` for `s₀ = 1` -/

/-- **`hcut`, from the cut itself.**  With `s₀ = 1` the tower above a column of row `r` has
`i + j ≤ r` steps, so the exponent it reaches is at most `3rn`; and `α ≥ 1`, `ρ = n/m` turn the
cut `αa + ρb < D_r - 3rρ` into `ma + nb + 3rn < D_r`, which is the slack. -/
theorem hcut_of_cutMons {k ℓ m n Na Nb : ℕ} {α ρ : ℝ} {T : Fin 4 → ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hα : 1 ≤ α) (hρdef : ρ = (n : ℝ) / m)
    (hTle : ∀ r : Fin 4, T r ≤ ((DmR k ℓ m n (r : ℕ) : ℤ) : ℝ) / m - 3 * ((r : ℕ) : ℝ) * ρ) :
    ∀ pt ∈ cutMons α ρ T Na Nb, ∀ i j : ℕ, j ≤ pt.2.2 → i + j + 1 ≤ pt.2.2 + 1 →
      ((i * 3 * m + j * 3 * n : ℕ) : ℤ) < slack k ℓ m n 3 1 1 pt := by
  intro pt hpt i j _ hij
  obtain ⟨r, hrval, hcut⟩ := mem_cutMons_cut hpt
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the tower's exponent is at most `3 r n`
  have hijr : i + j ≤ pt.2.2 := by omega
  have hexp : i * 3 * m + j * 3 * n ≤ pt.2.2 * 3 * n := by
    have h1 : i * 3 * m ≤ i * 3 * n := Nat.mul_le_mul_left _ hmn
    have h2 : i * 3 * n + j * 3 * n = (i + j) * 3 * n := by ring
    have h3 : (i + j) * 3 * n ≤ pt.2.2 * 3 * n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hijr)
    omega
  -- the cut, cleared of denominators
  have hcut' : α * pt.1 + ρ * pt.2.1
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ := by
    have := (hTle r)
    rw [hrval] at this
    linarith
  have ha0 : (0 : ℝ) ≤ (pt.1 : ℝ) := Nat.cast_nonneg _
  have hαa : (pt.1 : ℝ) ≤ α * pt.1 := by nlinarith
  have hmρ : (m : ℝ) * ρ = n := by rw [hρdef]; field_simp
  have hkey : (m : ℝ) * pt.1 + (n : ℝ) * pt.2.1 + 3 * (pt.2.2 : ℝ) * n
      < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by
    have h := mul_lt_mul_of_pos_left hcut' hmR
    have e1 : (m : ℝ) * (((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) / m - 3 * (pt.2.2 : ℝ) * ρ)
        = ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) - 3 * (pt.2.2 : ℝ) * ((m : ℝ) * ρ) := by
      field_simp
    rw [e1, hmρ] at h
    nlinarith [mul_le_mul_of_nonneg_left hαa hmR.le, hmρ]
  -- cast back to `ℤ`
  have hZ : ((m * pt.1 + n * pt.2.1 + pt.2.2 * 3 * n : ℕ) : ℤ) < DmR k ℓ m n pt.2.2 := by
    have : ((m * pt.1 + n * pt.2.1 + pt.2.2 * 3 * n : ℕ) : ℝ)
        < ((DmR k ℓ m n pt.2.2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpteta : pt = (pt.1, pt.2.1, pt.2.2) := rfl
  rw [hpteta, slack_three]
  have hexpZ : ((i * 3 * m + j * 3 * n : ℕ) : ℤ) ≤ ((pt.2.2 * 3 * n : ℕ) : ℤ) := by
    exact_mod_cast hexp
  push_cast at hZ hexpZ ⊢
  linarith

/-! ### `hslice` for `s₀ = 1` -/

/-- **`hslice` with `s₀ = 1`.**  Two monomials of one row at the same level have `a`'s that differ
by a multiple of `p`; a box of width `Na ≤ p` holds only one of them. -/
theorem hslice_of_narrow {k ℓ m n Na Nb P Q : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hP : 0 < P)
    (hPQ : Nat.Coprime P Q) (hρ : (m : ℤ) * P = (n : ℤ) * Q) (hNaP : Na ≤ P) (E r : ℕ) :
    ((range Na ×ˢ (range Nb ×ˢ range (3 + 1))).filter
        (fun pt => pt.2.2 = r ∧ expo k ℓ m n 3 pt = E)).card ≤ 1 := by
  have h := slice_card_le (k := k) (ℓ := ℓ) (A₀ := Na) (B₀ := Nb) hm hn hP hPQ hρ E r
  have hz : (Na - 1) / P = 0 := Nat.div_eq_of_lt (by omega)
  rw [hz] at h
  exact h

/-! ### §3.1, with every hypothesis discharged -/

private lemma narrow_arith {k ℓ m n pn qn : ℕ}
    (hn : 1 ≤ n) (hqp : qn < pn) (hlk : ℓ ≤ k)
    (hkpos : 0 < k) (hppos : 0 < pn)
    (hrho : (m : ℤ) * pn = (n : ℤ) * qn)
    (hlong : (k - 1) * n < k * m) :
    m < n ∧ k < pn ∧ (pn : ℤ) * ((ℓ : ℤ) - 12) ≤ (k : ℤ) * qn := by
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
  exact ⟨hmn, hkp, hkρZ⟩

/-- **§3.1 on the narrow band `(k-1)n < km`.**  `w = 3`, `x = y = 1`, `ρ = n/m = p/q > 1` in
lowest terms, `108 ≤ ℓ ≤ k`, and the extra condition `(k - 1)n < km`: no such `f, g` exist.
Every hypothesis of `excluded_of_cut_count` is discharged here -- `hslice` and `hcut` with
`s₀ = 1`, and the count by the clipped bound, which needs no containment hypothesis.

**Scope.**  `(k-1)n < km` is *not* a hypothesis of the manuscript's §3.1; together with the
manuscript's own slope window (1) `(k-1)/ℓ ≤ ρ < k/(ℓ-1)` it forces `(k-1)^2 < kℓ`, i.e.
`k ≤ ℓ + 1`.  So this theorem closes only that band.  §3.1 under (1) itself is
`DThm31.lean`; see `JSP773.DThm.excluded_of_cond1_p16`. -/
theorem excluded_of_108_all_k [IsAlgClosed 𝕜] [DecidableEq 𝕜]
    {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {cA cB : 𝕜} (hcA : cA ≠ 0) (hcB : cB ≠ 0) {k ℓ Ag Bg : ℕ}
    (hAg : Ag + 1 = k) (hBg : Bg + 1 = ℓ) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧
        τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) → τ = tstar)
    {pn qn : ℕ} (hp2 : 2 ≤ pn) (hq1 : 1 ≤ qn) (hqp : qn < pn) (hcop : Nat.Coprime pn qn)
    (hl108 : 108 ≤ ℓ) (hlk : ℓ ≤ k)
    (hrho : (f.natDegree : ℤ) * pn = (g.natDegree : ℤ) * qn)
    (hlong : (k - 1) * g.natDegree < k * f.natDegree) :
    False := by
  classical
  set m := f.natDegree with hmdef
  set n := g.natDegree with hndef
  have hm : 1 ≤ m := hf
  have hn : 1 ≤ n := hg
  have hkN : 108 ≤ k := le_trans hl108 hlk
  have hkpos : 0 < k := by omega
  have hppos : 0 < pn := by omega
  obtain ⟨hmn, hkp, hkρZ⟩ := narrow_arith hn hqp hlk hkpos hppos hrho hlong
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
  exact excluded_of_cut_count (s₀ := 1) hf hg hcA hcB hAg hBg hlone hkpos hNb0 le_rfl hgt
    (by omega)
    (fun E r => hslice_of_narrow (P := pn) (Q := qn) hm hn hppos hcop hrho (by omega) E r)
    (hcut_of_cutMons (by omega) (le_of_lt hmn) hα1 hρmn (fun r => le_rfl))

end JSP773.DFinal
