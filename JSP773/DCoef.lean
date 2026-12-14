import JSP773.DRows

/-!
# Appendix D §1: relations given by coefficient tables, Peilin's matrix entries (6), reflection

A relation `R(X, Y, T) = ∑ c(r, a, b) T^r X^a Y^b` is given by a finite table `Cols` of exponents
`(r, a, b)` and coefficients `c`. The Euler-normalised derivative rows of the Taylor coefficient
`R_{ij}` at a pair of levels become `∑ c(p) · entry(p)` with Peilin's entries (6), and reflecting a
level multiplies every entry of a parity class by the same sign.
-/

noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

/-- The relation with coefficient `c (r, a, b)` at `T^r X^a Y^b`, supported on `Cols`;
`Rof Cols c a b` is the coefficient of `X^a Y^b`, a polynomial in `T`. -/
def Rof (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b : ℕ) : 𝕜[X] :=
  ∑ p ∈ Cols, if p.2.1 = a ∧ p.2.2 = b then monomial p.1 (c p) else 0

lemma Rof_natDegree {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {w : ℕ}
    (h : ∀ p ∈ Cols, p.1 ≤ w) (a b : ℕ) : (Rof Cols c a b).natDegree ≤ w := by
  refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
  split_ifs
  · exact (natDegree_monomial_le _).trans (h p hp)
  · simp

lemma Rof_coeff (Cols : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → 𝕜) (a b r : ℕ) :
    (Rof Cols c a b).coeff r = ∑ p ∈ Cols, if p = (r, a, b) then c p else 0 := by
  rw [Rof, finsetSum_coeff]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨p1, p2, p3⟩ := p
  by_cases h : p2 = a ∧ p3 = b
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, coeff_monomial, Prod.mk.injEq, and_true]
  · rw [if_neg h, coeff_zero, if_neg]
    intro he; simp only [Prod.mk.injEq] at he; exact h ⟨he.2.1, he.2.2⟩

/-- The Taylor coefficient of `R` at `(t₁, t₂)`, read off the table. -/
lemma shift_Rof_coeff {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {A B : ℕ}
    (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B) (t₁ t₂ : 𝕜) (i j r : ℕ) :
    (shift (Rof Cols c) t₁ t₂ A B i j).coeff r =
      ∑ p ∈ Cols, if p.1 = r then
        (p.2.1.choose i : 𝕜) * t₁ ^ (p.2.1 - i) * ((p.2.2.choose j : 𝕜) * t₂ ^ (p.2.2 - j)) * c p
        else 0 := by
  simp only [shift, finsetSum_coeff, coeff_C_mul, Rof_coeff, mul_sum, mul_ite, mul_zero]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨p1, p2, p3⟩ := p
  have h2 := hA _ hp; have h3 := hB _ hp
  simp only at h2 h3 ⊢
  by_cases h1 : p1 = r
  · subst h1
    simp only [Prod.mk.injEq, true_and, ite_and, if_true]
    rw [sum_eq_single_of_mem p2 (mem_range.2 h2), sum_eq_single_of_mem p3 (mem_range.2 h3)]
    · simp
    · intro b _ hb; rw [if_pos rfl, if_neg (Ne.symm hb)]
    · intro a _ ha; exact sum_eq_zero fun b _ => if_neg (Ne.symm ha)
  · rw [if_neg h1]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    rw [if_neg]; intro he; simp only [Prod.mk.injEq] at he; exact h1 he.1

/-- Peilin's matrix entry (6) for the column `p = (r, a, b)`: level data `W, X` (first grid) and
`Z, Y` (second grid), Taylor order `(i, j)`, last factor `κ r` (derivative row or identity row). -/
def entryG (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  W ^ p.1 * X ^ (p.2.1 - i) * (p.2.1.choose i : 𝕜) *
    (Z ^ (w - p.1) * Y ^ (p.2.2 - j) * (p.2.2.choose j : 𝕜)) * κ p.1

/-- The derivative-row factor `binom(r, s) e^r d^{w-r}`. -/
def consK (w s : ℕ) (e d : 𝕜) (r : ℕ) : 𝕜 := (r.choose s : 𝕜) * e ^ r * d ^ (w - r)

/-- The identity-row factor `[r = r₀]`. -/
def capK (r₀ r : ℕ) : 𝕜 := if r = r₀ then 1 else 0

section table

variable {Cols : Finset (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ → 𝕜} {A B w : ℕ}

/-- A derivative row of condition (3) at `λ = eW/(dZ)`, cleared by `(dZ)^w`, is a row of (6). -/
theorem rowval_entry (hw : ∀ p ∈ Cols, p.1 ≤ w) (hA : ∀ p ∈ Cols, p.2.1 < A)
    (hB : ∀ p ∈ Cols, p.2.2 < B) {W X Z Y e d : 𝕜} (hd : d ≠ 0) (hZ : Z ≠ 0) (i j s : ℕ) :
    (d * Z) ^ w * rowval w (shift (Rof Cols c) X Y A B i j) (e * W / (d * Z)) s =
      ∑ p ∈ Cols, c p * entryG W X Z Y w i j (consK w s e d) p := by
  have hdZ : d * Z ≠ 0 := mul_ne_zero hd hZ
  simp only [rowval, shift_Rof_coeff hA hB, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_eq_single_of_mem p.1 (mem_range.2 (by have := hw p hp; omega))]
  · rw [if_pos rfl, entryG, consK]
    have hr := hw p hp
    obtain ⟨m, hm⟩ : ∃ m, w = p.1 + m := ⟨w - p.1, by omega⟩
    rw [show w - p.1 = m by omega, hm, div_pow, pow_add]
    field_simp
    ring
  · intro r _ hr; rw [if_neg (Ne.symm hr)]; simp

/-- An identity row, cleared by `W^r Z^{w-r}`. -/
theorem coeff_entry (hA : ∀ p ∈ Cols, p.2.1 < A) (hB : ∀ p ∈ Cols, p.2.2 < B)
    (W X Z Y : 𝕜) (i j r : ℕ) :
    W ^ r * Z ^ (w - r) * (shift (Rof Cols c) X Y A B i j).coeff r =
      ∑ p ∈ Cols, c p * entryG W X Z Y w i j (capK r) p := by
  rw [shift_Rof_coeff hA hB, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1 = r
  · rw [if_pos h, entryG, capK, if_pos h, h]; ring
  · rw [if_neg h, entryG, capK, if_neg h]; ring

end table

/-- Reflection in the first grid (`W ↦ (-1)^K W`, `X ↦ -X`) multiplies each entry of the parity
class `a + K r ≡ u` by `(-1)^(u+i)`. -/
lemma entryG_reflX {K u : ℕ} (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ)
    (hp : (p.2.1 + K * p.1) % 2 = u % 2) :
    entryG ((-1) ^ K * W) (-X) Z Y w i j κ p = (-1) ^ (u + i) * entryG W X Z Y w i j κ p := by
  rcases lt_or_ge p.2.1 i with hi | hi
  · simp [entryG, Nat.choose_eq_zero_of_lt hi]
  · have hs : ((-1 : 𝕜) ^ K) ^ p.1 * (-1) ^ (p.2.1 - i) = (-1) ^ (u + i) := by
      rw [← pow_mul, ← pow_add, neg_one_pow_eq_pow_mod_two (n := K * p.1 + _),
        neg_one_pow_eq_pow_mod_two (n := u + i)]
      congr 1
      generalize K * p.1 = m at hp ⊢
      omega
    rw [entryG, entryG, mul_pow, neg_pow X, ← hs]; ring

/-- Reflection in the second grid (`Z ↦ (-1)^L Z`, `Y ↦ -Y`), parity class `b + L (w - r) ≡ v`. -/
lemma entryG_reflY {L v : ℕ} (W X Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜) (p : ℕ × ℕ × ℕ)
    (hp : (p.2.2 + L * (w - p.1)) % 2 = v % 2) :
    entryG W X ((-1) ^ L * Z) (-Y) w i j κ p = (-1) ^ (v + j) * entryG W X Z Y w i j κ p := by
  rcases lt_or_ge p.2.2 j with hj | hj
  · simp [entryG, Nat.choose_eq_zero_of_lt hj]
  · have hs : ((-1 : 𝕜) ^ L) ^ (w - p.1) * (-1) ^ (p.2.2 - j) = (-1) ^ (v + j) := by
      rw [← pow_mul, ← pow_add, neg_one_pow_eq_pow_mod_two (n := L * (w - p.1) + _),
        neg_one_pow_eq_pow_mod_two (n := v + j)]
      congr 1
      generalize L * (w - p.1) = m at hp ⊢
      omega
    rw [entryG, entryG, mul_pow, neg_pow Y, ← hs]; ring

/-- At the central level `X = 0` of a grid with `K` even, a Taylor order of the wrong parity gives
a zero entry. -/
lemma entryG_centralX {K u : ℕ} (hK : K % 2 = 0) (W Z Y : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜)
    (p : ℕ × ℕ × ℕ) (hp : (p.2.1 + K * p.1) % 2 = u % 2) (hu : (u + i) % 2 = 1) :
    entryG W 0 Z Y w i j κ p = 0 := by
  have hK' : (K * p.1) % 2 = 0 := by rw [Nat.mul_mod, hK, zero_mul, Nat.zero_mod]
  rcases lt_trichotomy p.2.1 i with h | h | h
  · simp [entryG, Nat.choose_eq_zero_of_lt h]
  · exfalso; omega
  · simp [entryG, zero_pow (show p.2.1 - i ≠ 0 by omega)]

lemma entryG_centralY {L v : ℕ} (hL : L % 2 = 0) (W X Z : 𝕜) (w i j : ℕ) (κ : ℕ → 𝕜)
    (p : ℕ × ℕ × ℕ) (hp : (p.2.2 + L * (w - p.1)) % 2 = v % 2) (hv : (v + j) % 2 = 1) :
    entryG W X Z 0 w i j κ p = 0 := by
  have hL' : (L * (w - p.1)) % 2 = 0 := by rw [Nat.mul_mod, hL, zero_mul, Nat.zero_mod]
  rcases lt_trichotomy p.2.2 j with h | h | h
  · simp [entryG, Nat.choose_eq_zero_of_lt h]
  · exfalso; omega
  · simp [entryG, zero_pow (show p.2.2 - j ≠ 0 by omega)]

end JSP773.DSec1
