import JSP773.EqBCol

/-!
# Appendix B §3: from representative levels to all levels (reflection)

**Leaf of this file.** `colRel_of_colRelRep` : a relation valid at the representative level pairs
extends to all level pairs, because reflection `i ↦ A - i` multiplies every entry of a parity class
by the same sign, and an entry of odd parity vanishes at the central level.

Plan: plan_B §1.3 ("宇称分解"), §2.4.  Paper: B §3, first paragraph.

Argument — reuse the cloud layer instead of redoing the reflection:
* `DSec1.rowsOK Cols c 3 1 1 W X Z Y 0 0` at `(W, X) = (Wg (k-1) t, pg (k-1) t)` and
  `(Z, Y) = (Wg (k-1) s, pg (k-1) s)` is, for `w = 3`, `x = y = 1`, `i = j = 0`, equivalent to the
  single equation `∑ c x · C_x(t, s) = 0`: in the first disjunct the constraint
  `hh < 3 - ((1+0) * e + (1+0) * d)` forces `e = d = 1` and `hh = 0`, and
  `DSec1.consK 3 0 1 1 r = 1`.
* So: build `rowsOK` at the representative levels from `R.hvanish` (`Or.inl`, then `omega` to see
  `e = d = 1`, `hh = 0`, then `colRel_cast_vanish`), feed it to `DSec1.rowsOK_all` (which contains
  exactly the reflection and central-level argument, via `DSec1.sum_reflX`, `sum_reflY`,
  `entryG_centralX`, `entryG_centralY`), and read the column equation back off the result.
* Reading back: in the `Or.inl` case apply it at `e = d = 1`, `hh = 0`.  In the `Or.inr` case
  (identity rows) sum the `w + 1 = 4` equations over `r`: `∑_{r<4} DSec1.capK r = 1` on
  `{0, 1, 2, 3}` and every column has `x.1 ≤ 3`, so the sum is the column equation.
* Finally invert the cast `ℚ → 𝕜` with `𝕜 = ℚ` (take `𝕜 := ℚ`, where `colCQ_entryG` is an
  identity after `Rat.cast_id`), so no injectivity argument is needed.

Hints.
* `DSec1.rowsOK_all` needs `t ≤ K`, `s ≤ L` with `K = L = k - 1`, i.e. `t < k`, `s < k`.
* The representative bound in `rowsOK_all` is `t < (K + 2 - (u + i) % 2) / 2` with `i = 0`; for
  `u < 2` this is `(k + 1 - u) / 2 = nrep k u`.
* Estimated 200 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

section Rows

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The `entryG` of a column splits as (level data) * `κ r`; the first factor does not see `κ`. -/
private lemma entryG_factor (W X Z Y : 𝕜) (x : Col) (κ : ℕ → 𝕜) :
    DSec1.entryG W X Z Y 3 0 0 κ x =
      (W ^ x.1 * X ^ (x.2.1 - 0) * (x.2.1.choose 0 : 𝕜) *
        (Z ^ (3 - x.1) * Y ^ (x.2.2 - 0) * (x.2.2.choose 0 : 𝕜))) * κ x.1 := rfl

/-- Summing the four identity rows reproduces the single derivative row `consK 3 0 1 1`. -/
private lemma sum_capK_eq_consK (W X Z Y : 𝕜) {x : Col} (hx : x.1 ≤ 3) :
    ∑ r ∈ Finset.range 4, DSec1.entryG W X Z Y 3 0 0 (DSec1.capK r) x =
      DSec1.entryG W X Z Y 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x := by
  simp only [entryG_factor]
  rw [← Finset.mul_sum]
  congr 1
  have h4 : x.1 < 4 := by omega
  simp only [DSec1.capK, DSec1.consK, Finset.sum_ite_eq, Finset.mem_range, h4, ↓reduceIte,
    Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]

/-- **The `w = 3` degeneration.**  For `w = 3`, `x = y = 1` and Taylor order `(0, 0)`, Peilin's
`rowsOK` is a single scalar equation: the column relation at that pair of levels. -/
private lemma rowsOK_iff_col {Cols : Finset Col} {c : Col → 𝕜} (hr : ∀ x ∈ Cols, x.1 ≤ 3)
    (W X Z Y : 𝕜) :
    DSec1.rowsOK Cols c 3 1 1 W X Z Y 0 0 ↔
      ∑ x ∈ Cols, c x * DSec1.entryG W X Z Y 3 0 0 (DSec1.consK 3 0 (1 : 𝕜) 1) x = 0 := by
  constructor
  · rintro (h | h)
    · -- the derivative rows: only `e = d = 1`, `hh = 0` survives the bound `hh < 3 - (e + d)`
      have h1 := h 1 1 le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
      rwa [Nat.cast_one] at h1
    · -- the identity rows: sum the four of them
      have hsum : ∑ r ∈ Finset.range 4,
          ∑ x ∈ Cols, c x * DSec1.entryG W X Z Y 3 0 0 (DSec1.capK r) x = 0 :=
        Finset.sum_eq_zero fun r hr' => h r (by simpa using Finset.mem_range.1 hr')
      rw [Finset.sum_comm] at hsum
      refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) hsum
      rw [← Finset.mul_sum, sum_capK_eq_consK W X Z Y (hr x hx)]
  · intro h
    refine Or.inl fun e d he hd hew hdw _ hh hhh => ?_
    obtain ⟨rfl, rfl, rfl⟩ : e = 1 ∧ d = 1 ∧ hh = 0 := by omega
    rwa [Nat.cast_one]

end Rows

/-- **Leaf (medium).** Reflection: a column relation at the representative levels holds at every
level pair. -/
theorem colRel_of_colRelRep {k q p : ℕ} (hk : 1 ≤ k) (R : ColRelRep k q p) :
    Nonempty (ColRel k q p) := by
  -- the column value *is* the cloud's matrix entry at `(i, j) = (0, 0)`, over `ℚ`
  have hbridge : ∀ i < k, ∀ j < k,
      (∑ x ∈ R.Cols, R.c x * colCQ k x i j) =
        ∑ x ∈ R.Cols, R.c x * DSec1.entryG (DSec1.Wg (k - 1) i) (DSec1.pg (k - 1) i)
          (DSec1.Wg (k - 1) j) (DSec1.pg (k - 1) j) 3 0 0 (DSec1.consK 3 0 (1 : ℚ) 1) x := by
    intro i hi j hj
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := colCQ_entryG (𝕜 := ℚ) (k := k) (i := i) (j := j) (x := x) hk hi hj
    rw [Rat.cast_id] at hx
    rw [hx]
  -- the rows Peilin imposes, at the representative levels
  have hrep : ∀ t ≤ k - 1, t < (k - 1 + 2 - (R.u + 0) % 2) / 2 → ∀ s ≤ k - 1,
      s < (k - 1 + 2 - (R.v + 0) % 2) / 2 →
      DSec1.rowsOK R.Cols R.c 3 1 1 (DSec1.Wg (k - 1) t) (DSec1.pg (k - 1) t)
        (DSec1.Wg (k - 1) s) (DSec1.pg (k - 1) s) 0 0 := by
    intro t ht hrt s hs hrs
    have ht' : t < k := by omega
    have hs' : s < k := by omega
    have htu : t < nrep k R.u := by simp only [nrep]; have := R.hu; omega
    have hsv : s < nrep k R.v := by simp only [nrep]; have := R.hv; omega
    rw [rowsOK_iff_col R.hr, ← hbridge t ht' s hs']
    exact R.hvanish t htu s hsv
  -- reflection: the same rows at *every* pair of levels
  have hvanall : ∀ i < k, ∀ j < k, ∑ x ∈ R.Cols, R.c x * colCQ k x i j = 0 := by
    intro i hi j hj
    rw [hbridge i hi j hj]
    exact (rowsOK_iff_col R.hr _ _ _ _).1
      (DSec1.rowsOK_all (𝕜 := ℚ) R.hparX R.hparY hrep (show i ≤ k - 1 by omega)
        (show j ≤ k - 1 by omega))
  exact ⟨{ Cols := R.Cols
           c := R.c
           u := R.u
           v := R.v
           hu := R.hu
           hv := R.hv
           hr := R.hr
           ha := R.ha
           hb := R.hb
           hparX := R.hparX
           hparY := R.hparY
           hvanish := hvanall
           x₀ := R.x₀
           hx₀ := R.hx₀
           hc₀ := R.hc₀
           hpos := R.hpos
           huniq := R.huniq }⟩

end JSP773.EqB
