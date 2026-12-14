import JSP773.DPeilin

/-!
# Appendix D: Peilin's rows at representative levels give condition (3) everywhere

On the grids `X_t = 2t - K`, `Y_s = 2s - L` with `c_A = (-2)^K K!`, `c_B = (-2)^L L!`, a relation
from a coefficient table in one parity class whose rows (6) vanish at the representative levels
satisfies condition (3) (`hT` of `no_unique_least_slack`) at every pair of levels.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem hT_of_rows {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j) :
    ∀ i < K + 1, ∀ j < L + 1, ∀ e d : ℕ, 1 ≤ e → 1 ≤ d → ∀ a' < A, ∀ b' < B,
      (X - C (cW K * e * dPg (pg (𝕜 := 𝕜) L) (L + 1) j / (cW L * d * dPg (pg (𝕜 := 𝕜) K) (K + 1) i))) ^
          (w - (e * (x + a') + d * (y + b'))) ∣
        shift (Rof Cols c) (pg K i) (pg L j) A B a' b' := by
  intro i hi j hj
  apply taylor_of_coprime
  intro e d he hd hcop a' ha' b' hb'
  obtain ⟨N, hN⟩ : ∃ N, N = w - (e * (x + a') + d * (y + b')) := ⟨_, rfl⟩
  rw [← hN]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, pow_zero]; exact one_dvd _
  have h1 : x + a' ≤ e * (x + a') := Nat.le_mul_of_pos_left _ he
  have h2 : y + b' ≤ d * (y + b') := Nat.le_mul_of_pos_left _ hd
  have h3 : e ≤ e * (x + a') := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : d ≤ d * (y + b') := Nat.le_mul_of_pos_right _ (by omega)
  have hab : a' + b' < w - x - y := by omega
  have hrow := rowsOK_all (𝕜 := 𝕜) (x := x) (y := y) hparX hparY (hrep a' b' hab)
    (t := i) (s := j) (by omega) (by omega)
  have hR : ∀ a b, (Rof Cols c a b).natDegree ≤ w := Rof_natDegree hw
  have hSdeg := shift_natDegree_le hR (pg K i) (pg L j) A B a' b'
  have hW : Wg (𝕜 := 𝕜) K i ≠ 0 := W_ne_zero (by omega)
  have hZ : Wg (𝕜 := 𝕜) L j ≠ 0 := W_ne_zero (by omega)
  rcases hrow with h | h
  · have hd' : (d : 𝕜) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have he' : (e : 𝕜) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
    have hDk : dPg (pg (𝕜 := 𝕜) K) (K + 1) i ≠ 0 := by
      intro h0; apply hW; rw [Wg, h0, div_zero]
    have hDl : dPg (pg (𝕜 := 𝕜) L) (L + 1) j ≠ 0 := by
      intro h0; apply hZ; rw [Wg, h0, div_zero]
    have hcK : cW (𝕜 := 𝕜) K ≠ 0 := by
      intro h0; apply hW; rw [Wg, h0, zero_div]
    have hcL : cW (𝕜 := 𝕜) L ≠ 0 := by
      intro h0; apply hZ; rw [Wg, h0, zero_div]
    have hlam : cW K * e * dPg (pg (𝕜 := 𝕜) L) (L + 1) j / (cW L * d * dPg (pg (𝕜 := 𝕜) K) (K + 1) i)
        = (e : 𝕜) * Wg K i / (d * Wg L j) := by
      simp only [Wg]; field_simp
    rw [hlam]
    refine dvd_of_rowval hSdeg (div_ne_zero (mul_ne_zero he' hW) (mul_ne_zero hd' hZ)) fun hh hhN => ?_
    have hE := rowval_entry (c := c) hw hA hB (W := Wg K i) (X := pg K i) (Z := Wg L j) (Y := pg L j)
      (e := (e : 𝕜)) hd' hZ a' b' hh
    have hNeq : w - ((x + a') * e + (y + b') * d) = N := by
      rw [hN, Nat.mul_comm (x + a'), Nat.mul_comm (y + b')]
    rw [h e d he hd (by omega) (by omega) hcop hh (by omega)] at hE
    exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ (mul_ne_zero hd' hZ))
  · have hS0 : shift (Rof Cols c) (pg K i) (pg L j) A B a' b' = 0 := by
      refine eq_zero_of_coeffs hSdeg fun r hr => ?_
      have hE := coeff_entry (c := c) (w := w) hA hB (Wg K i) (pg K i) (Wg L j) (pg L j) a' b' r
      rw [h r hr] at hE
      exact (mul_eq_zero.mp hE).resolve_left (mul_ne_zero (pow_ne_zero _ hW) (pow_ne_zero _ hZ))
    rw [hS0]; exact dvd_zero _

lemma Rof_coeff_eq (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b r : ℕ) :
    (Rof Cols c a b).coeff r = if (r, a, b) ∈ Cols then c (r, a, b) else 0 := by
  rw [Rof_coeff]
  simp_rw [show ∀ p : ℕ × ℕ × ℕ, (if p = (r, a, b) then c p else 0) =
      if (r, a, b) = p then c (r, a, b) else 0 from fun p => by
    by_cases h : p = (r, a, b)
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]]
  rw [sum_ite_eq]

/-- Peilin's slack (4), times `m`, for the table column `(r, a, b)` (grid sizes `K + 1`, `L + 1`). -/
def slackT (K L m n w x y : ℕ) (p : ℕ × ℕ × ℕ) : ℤ :=
  m * (((p.1 : ℤ) - x) * K - x - p.2.1) + n * (((w : ℤ) - p.1 - y) * L - y - p.2.2)

lemma slack_eq_slackT (K L m n w x y a b r : ℕ) :
    slack (K + 1) (L + 1) m n w x y (a, b, r) = slackT K L m n w x y (r, a, b) := by
  simp only [slack, slackT]; push_cast; ring

lemma cW_ne_zero (K : ℕ) : cW (𝕜 := 𝕜) K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast K.factorial_ne_zero)

/-- **Appendix D §1 + reflection count, one-pole case, on Peilin's grids.** A coefficient table in
one parity class whose rows (6) vanish at the representative levels, with all slacks positive and
a unique least-slack column, cannot exist. -/
theorem no_relation_peilin {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {K L u v w x y A B : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxw : x ≤ w) (hyw : y ≤ w) {tstar : 𝕜}
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K + 1) ∧ τ ∉ marksP (pg L) g (L + 1)) ∨
      (τ ∈ marksP (pg L) g (L + 1) ∧ τ ∉ marksP (pg K) f (K + 1)) → τ = tstar)
    (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (hrep : ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 →
      ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    (hpos : ∀ p ∈ Cols, c p ≠ 0 → 0 < slackT K L f.natDegree g.natDegree w x y p)
    {p₀ : ℕ × ℕ × ℕ} (hp₀ : p₀ ∈ Cols) (hc₀ : c p₀ ≠ 0)
    (huniq : ∀ p ∈ Cols, p ≠ p₀ → c p ≠ 0 →
      slackT K L f.natDegree g.natDegree w x y p₀ < slackT K L f.natDegree g.natDegree w x y p) :
    False := by
  have hT := hT_of_rows (𝕜 := 𝕜) hx hy hw hA hB hparX hparY hrep
  obtain ⟨r₀, a₀, b₀⟩ := p₀
  have hmem : ∀ q ∈ range A ×ˢ (range B ×ˢ range (w + 1)),
      (Rof Cols c q.1 q.2.1).coeff q.2.2 ≠ 0 → (q.2.2, q.1, q.2.1) ∈ Cols ∧ c (q.2.2, q.1, q.2.1) ≠ 0 := by
    intro q _ hq
    rw [Rof_coeff_eq] at hq
    split_ifs at hq with hm
    · exact ⟨hm, hq⟩
    · exact absurd rfl hq
  refine no_unique_least_slack (xs := pg K) (ys := pg L) (k := K + 1) (ℓ := L + 1) hf hg
    (pg_injOn K _) (pg_injOn L _) (cW_ne_zero K) (cW_ne_zero L) (R := Rof Cols c) (A := A) (B := B)
    (Rof_natDegree hw) hx hy hxw hyw hlone hT ?_ (p₀ := (a₀, b₀, r₀)) ?_ ?_ ?_
  · intro q hq hc
    obtain ⟨hm, hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT]; exact hpos _ hm hc'
  · simp only [mem_product, mem_range]
    exact ⟨hA _ hp₀, hB _ hp₀, by have := hw _ hp₀; simp only at this; omega⟩
  · rw [Rof_coeff_eq, if_pos hp₀]; exact hc₀
  · intro q hq hne hc
    obtain ⟨hm, hc'⟩ := hmem q hq hc
    obtain ⟨a, b, r⟩ := q
    rw [slack_eq_slackT, slack_eq_slackT]
    refine huniq _ hm ?_ hc'
    intro he; apply hne; simp only [Prod.mk.injEq] at he ⊢; omega

end JSP773.DSec1
