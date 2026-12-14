import JSP773.DTwoPole
import JSP773.DBridge

/-!
# Appendix D, two-pole (Laurent) case: Peilin's rows give condition (3) everywhere

`DBridge.hT_of_rows` does not mention `f` and `g` at all — it only produces condition (3) for the
shifted coefficient tables — so it is reused verbatim here. The only change from
`no_relation_peilin` is that the lone-mark hypothesis `hlone` is replaced by the matching
hypothesis `hmatch` of the Laurent case, and `no_unique_least_slack` by
`no_unique_least_slack_two`.

Note that in the Laurent case the slack `D = I + ρJ` is taken with `ρ = n/m` the ratio of the
*pole orders*, so `slackT K L m n` here receives `m`, `n` and not `deg F = 2m`, `deg G = 2n`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Appendix D §1 + reflection count, two-pole case, on Peilin's grids.** A coefficient table in
one parity class whose rows (6) vanish at the representative levels, with all slacks positive and
a unique least-slack column, cannot exist for a Laurent configuration either. -/
theorem no_relation_peilin_two {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((gridL (pg K) F m (K + 1)).eval τ = 0 ↔ (gridL (pg L) G n (L + 1)).eval τ = 0))
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    (hpos : ∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L m n w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ Cols) (hc₀ : c p₀ ≠ 0)
    (huniq : ∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L m n w x y p₀ < slackT K L m n w x y p) :
    False := by
  have hT := hT_of_rows (𝕜 := 𝕜) hx hy hw hA hB hparX hparY hrep
  obtain ⟨r₀, a₀, b₀⟩ := p₀
  have hmem : ∀ q ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
      (Rof Cols c q.1 q.2.1).coeff q.2.2 ≠ 0 →
        (q.2.2, q.1, q.2.1) ∈ Cols ∧ c (q.2.2, q.1, q.2.1) ≠ 0 := by
    intro q _ hq
    rw [Rof_coeff_eq] at hq
    split_ifs at hq with hm'
    · exact ⟨hm', hq⟩
    · exact absurd rfl hq
  refine no_unique_least_slack_two (xs := pg K) (ys := pg L) (k := K + 1) (ℓ := L + 1) hm hn
    (by omega) (by omega) hF hG hF0 hG0 (pg_injOn K _) (pg_injOn L _) (cW_ne_zero K)
    (cW_ne_zero L) (R := Rof Cols c) (A := A) (B := B) (Rof_natDegree hw) hxw hyw hmatch hT ?_
    (p₀ := (a₀, b₀, r₀)) ?_ ?_ ?_
  · intro q hq hc
    obtain ⟨hm', hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT]; exact hpos _ hm' hc'
  · simp only [mem_product, mem_range]
    exact ⟨hA _ hp₀, hB _ hp₀, by have := hw _ hp₀; simp only at this; omega⟩
  · rw [Rof_coeff_eq, if_pos hp₀]; exact hc₀
  · intro q hq hne hc
    obtain ⟨hm', hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT, slack_eq_slackT]
    refine huniq _ hm' ?_ hc'
    intro he; apply hne; simp only [Prod.mk.injEq] at he ⊢; omega

end JSP773.DSec1
