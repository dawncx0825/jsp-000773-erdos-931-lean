import JSP773.DCoef

/-!
# Peilin's grid `X_i = 2i - K` and its residues

For the grid `X_t = 2t - K` (`0 ≤ t ≤ K`), `P'(X_t) = 2^K (-1)^{K-t} t! (K-t)!`, so with
`c = (-2)^K K!` the residue is `W_t = c / P'(X_t) = (-1)^t binom(K, t)`. Reflection `t ↦ K - t`
negates the level and multiplies `W_t` by `(-1)^K`.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Strict

set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Peilin's levels `X_t = 2t - K`. -/
def pg (K : ℕ) (t : ℕ) : 𝕜 := 2 * (t : 𝕜) - K

/-- Peilin's constant `(-2)^K K!`. -/
def cW (K : ℕ) : 𝕜 := (-2) ^ K * (K.factorial : 𝕜)

lemma pg_injOn (K k : ℕ) : Set.InjOn (pg (𝕜 := 𝕜) K) (range k : Set ℕ) := by
  intro a _ b _ h
  simp only [pg] at h
  have : (a : 𝕜) = b := by linear_combination h / 2
  exact_mod_cast this

lemma pg_refl {K t : ℕ} (ht : t ≤ K) : pg (𝕜 := 𝕜) K (K - t) = -pg K t := by
  simp only [pg]; rw [Nat.cast_sub ht]; ring

lemma dP_signed_aux (i d : ℕ) : (dP (i + 1 + d) i : ℚ) = i.factorial * ((-1) ^ d * d.factorial) := by
  induction d with
  | zero => simp [dP_self]
  | succ d ih =>
    rw [← add_assoc, dP_succ (by omega), ih, Nat.factorial_succ]
    push_cast; ring

lemma dP_signed {K t : ℕ} (ht : t ≤ K) :
    (dP (K + 1) t : 𝕜) = t.factorial * ((-1) ^ (K - t) * (K - t).factorial) := by
  obtain ⟨d, rfl⟩ : ∃ d, K = t + d := ⟨K - t, by omega⟩
  rw [← dP_cast, show t + d + 1 = t + 1 + d by omega, dP_signed_aux, show t + d - t = d by omega]
  push_cast; ring

lemma dPg_pg {K t : ℕ} (ht : t ≤ K) :
    dPg (pg (𝕜 := 𝕜) K) (K + 1) t = 2 ^ K * (t.factorial * ((-1) ^ (K - t) * (K - t).factorial)) := by
  rw [← dP_signed ht, dPg, dP]
  have : ∀ t' ∈ (range (K + 1)).erase t, pg (𝕜 := 𝕜) K t - pg K t' = 2 * ((t : 𝕜) - t') :=
    fun t' _ => by simp only [pg]; ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_erase_of_mem (mem_range.2 (by omega)),
    card_range, Nat.add_sub_cancel]

/-- The residue `W_t = (-2)^K K! / P'(X_t) = (-1)^t binom(K, t)`. -/
theorem W_pg {K t : ℕ} (ht : t ≤ K) :
    cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t = (-1) ^ t * (K.choose t : 𝕜) := by
  rw [dPg_pg ht, cW]
  have h1 : (t.factorial : 𝕜) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  have h2 : ((K - t).factorial : 𝕜) ≠ 0 := by exact_mod_cast (K - t).factorial_ne_zero
  have hc : (K.choose t : 𝕜) * t.factorial * (K - t).factorial = K.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
  have hs : ((-1 : 𝕜) ^ (K - t)) * (-1) ^ (K - t) = 1 := by
    rw [← mul_pow]; simp
  have hK : (-1 : 𝕜) ^ K = (-1) ^ t * (-1) ^ (K - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [div_eq_iff (by simp [h1, h2]), neg_pow, hK, ← hc]
  ring

lemma W_refl {K t : ℕ} (ht : t ≤ K) :
    cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) (K - t) = (-1) ^ K * (cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t) := by
  rw [W_pg (Nat.sub_le K t), W_pg ht, Nat.choose_symm ht]
  have hK : (-1 : 𝕜) ^ K = (-1) ^ t * (-1) ^ (K - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  have ht2 : ((-1 : 𝕜) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; simp
  rw [hK]; linear_combination -((-1 : 𝕜) ^ (K - t) * ↑(K.choose t)) * ht2

lemma W_ne_zero {K t : ℕ} (ht : t ≤ K) : cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t ≠ 0 := by
  rw [W_pg ht]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.choose_pos ht).ne')

/-- Every level is a representative, the reflection of one, or the central level of the wrong
parity (`pp = 1`). Representatives are `t < (K + 2 - pp) / 2`. -/
lemma level_cover {K t pp : ℕ} (ht : t ≤ K) (hpp : pp ≤ 1) :
    t < (K + 2 - pp) / 2 ∨ (K - t < (K + 2 - pp) / 2 ∧ t ≤ K) ∨ (2 * t = K ∧ pp = 1) := by
  omega

/-- `W_t = (-2)^K K! / P'(X_t)` on Peilin's grid. -/
def Wg (K t : ℕ) : 𝕜 := cW K / dPg (pg (𝕜 := 𝕜) K) (K + 1) t

/-- The rows Peilin imposes at one pair of levels and one Taylor order `(i, j)`: either all
derivative rows for coprime `(e, d)` with `e, d < w`, or all identity rows (the capped case). -/
def rowsOK (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (w x y : ℕ) (W X Z Y : 𝕜) (i j : ℕ) :
    Prop :=
  (∀ e d : ℕ, 1 ≤ e → 1 ≤ d → e < w → d < w → Nat.Coprime e d →
      ∀ hh < w - ((x + i) * e + (y + j) * d),
        ∑ p ∈ Cols, c p * entryG W X Z Y w i j (consK w hh (e : 𝕜) (d : 𝕜)) p = 0) ∨
    (∀ r < w + 1, ∑ p ∈ Cols, c p * entryG W X Z Y w i j (capK r) p = 0)

section rows

variable {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {w x y : ℕ}

lemma sum_reflX {K u : ℕ} (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (W X Z Y : 𝕜) (i j : ℕ) (κ : ℕ → 𝕜) :
    ∑ p ∈ Cols, c p * entryG ((-1) ^ K * W) (-X) Z Y w i j κ p =
      (-1) ^ (u + i) * ∑ p ∈ Cols, c p * entryG W X Z Y w i j κ p := by
  rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
  rw [entryG_reflX W X Z Y w i j κ p (hpar p hp)]; ring

lemma sum_reflY {L v : ℕ} (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    (W X Z Y : 𝕜) (i j : ℕ) (κ : ℕ → 𝕜) :
    ∑ p ∈ Cols, c p * entryG W X ((-1) ^ L * Z) (-Y) w i j κ p =
      (-1) ^ (v + j) * ∑ p ∈ Cols, c p * entryG W X Z Y w i j κ p := by
  rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
  rw [entryG_reflY W X Z Y w i j κ p (hpar p hp)]; ring

lemma rowsOK_reflX {K u : ℕ} (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    {W X Z Y : 𝕜} {i j : ℕ} (h : rowsOK Cols c w x y W X Z Y i j) :
    rowsOK Cols c w x y ((-1) ^ K * W) (-X) Z Y i j := by
  rcases h with h | h
  · exact Or.inl fun e d he hd hew hdw hc hh hhh => by
      rw [sum_reflX hpar, h e d he hd hew hdw hc hh hhh, mul_zero]
  · exact Or.inr fun r hr => by rw [sum_reflX hpar, h r hr, mul_zero]

lemma rowsOK_reflY {L v : ℕ} (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    {W X Z Y : 𝕜} {i j : ℕ} (h : rowsOK Cols c w x y W X Z Y i j) :
    rowsOK Cols c w x y W X ((-1) ^ L * Z) (-Y) i j := by
  rcases h with h | h
  · exact Or.inl fun e d he hd hew hdw hc hh hhh => by
      rw [sum_reflY hpar, h e d he hd hew hdw hc hh hhh, mul_zero]
  · exact Or.inr fun r hr => by rw [sum_reflY hpar, h r hr, mul_zero]

lemma rowsOK_centralX {K u : ℕ} (hK : K % 2 = 0) (hpar : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    {i : ℕ} (hu : (u + i) % 2 = 1) (W Z Y : 𝕜) (j : ℕ) : rowsOK Cols c w x y W 0 Z Y i j :=
  Or.inr fun r _ => sum_eq_zero fun p hp => by
    rw [entryG_centralX hK W Z Y w i j _ p (hpar p hp) hu, mul_zero]

lemma rowsOK_centralY {L v : ℕ} (hL : L % 2 = 0)
    (hpar : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2)
    {j : ℕ} (hv : (v + j) % 2 = 1) (W X Z : 𝕜) (i : ℕ) : rowsOK Cols c w x y W X Z 0 i j :=
  Or.inr fun r _ => sum_eq_zero fun p hp => by
    rw [entryG_centralY hL W X Z w i j _ p (hpar p hp) hv, mul_zero]

/-- Rows at representative levels give rows at every level. -/
theorem rowsOK_all {K L u v : ℕ} (hparX : ∀ p ∈ Cols, (p.2.1 + K * p.1) % 2 = u % 2)
    (hparY : ∀ p ∈ Cols, (p.2.2 + L * (w - p.1)) % 2 = v % 2) {i j : ℕ}
    (hrep : ∀ t ≤ K, t < (K + 2 - (u + i) % 2) / 2 → ∀ s ≤ L, s < (L + 2 - (v + j) % 2) / 2 →
      rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j)
    {t s : ℕ} (ht : t ≤ K) (hs : s ≤ L) :
    rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j := by
  -- first the `Y` side at a representative `X` level
  have hY : ∀ t' ≤ K, t' < (K + 2 - (u + i) % 2) / 2 →
      rowsOK Cols c w x y (Wg K t') (pg K t') (Wg L s) (pg L s) i j := by
    intro t' ht' hrt
    rcases level_cover hs (pp := (v + j) % 2) (by omega) with h | ⟨h, -⟩ | ⟨h, hp⟩
    · exact hrep t' ht' hrt s hs h
    · have := rowsOK_reflY (L := L) hparY (hrep t' ht' hrt (L - s) (Nat.sub_le _ _) h)
      have e1 : (-1) ^ L * Wg (𝕜 := 𝕜) L (L - s) = Wg L s := by
        rw [Wg, W_refl hs, ← mul_assoc, ← mul_pow]; simp [Wg]
      rwa [e1, pg_refl hs, neg_neg] at this
    · have h0 : pg (𝕜 := 𝕜) L s = 0 := by
        simp only [pg]; have : (2 * s : 𝕜) = L := by exact_mod_cast h
        rw [← this]; ring
      rw [h0]; exact rowsOK_centralY (by omega) hparY hp _ _ _ _
  rcases level_cover ht (pp := (u + i) % 2) (by omega) with h | ⟨h, -⟩ | ⟨h, hp⟩
  · exact hY t ht h
  · have := rowsOK_reflX (K := K) hparX (hY (K - t) (Nat.sub_le _ _) h)
    have e1 : (-1) ^ K * Wg (𝕜 := 𝕜) K (K - t) = Wg K t := by
      rw [Wg, W_refl ht, ← mul_assoc, ← mul_pow]; simp [Wg]
    rwa [e1, pg_refl ht, neg_neg] at this
  · have h0 : pg (𝕜 := 𝕜) K t = 0 := by
      simp only [pg]; have : (2 * t : 𝕜) = K := by exact_mod_cast h
      rw [← this]; ring
    rw [h0]; exact rowsOK_centralX (by omega) hparX hp _ _ _ _

end rows

end JSP773.DSec1
