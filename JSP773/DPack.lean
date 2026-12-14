import Mathlib
import JSP773.Comp

/-!
# Packed modular certificates: soundness of the digit-packed check

A row check `∑_k M_k · np_k = 2^{S i} + P · q` with every `np_k` and `q` packed in base `2^S`
proves the entrywise congruences `(M N)_{ij} ≡ δ_{ij} (mod P)` only if the digits are small. The
digit bounds are checked with one `&&&` against a mask (fast in the kernel).
-/

namespace JSP773.DPack

open Finset JSP773.Comp

lemma testBit_slotMask (S T b : ℕ) : (slotMask S T).testBit b = decide (T ≤ b ∧ b < S) := by
  rw [slotMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : T ≤ b <;> simp [h] <;> omega

lemma testBit_mask {S T : ℕ} (r b : ℕ) :
    (mask S T r).testBit b = true ↔ ∃ j < r, S * j + T ≤ b ∧ b < S * j + S := by
  induction r with
  | zero => simp [mask]
  | succ r ih =>
    rw [mask, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, testBit_slotMask]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨r, by omega, by omega, by omega⟩
    · rintro ⟨j, hj, h⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · exact Or.inl ⟨j, hj', h⟩
      · right; simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]; omega

lemma dig_lt {S T r n : ℕ} (h : n &&& mask S T r = 0) {j : ℕ} (hj : j < r) : dig S n j < 2 ^ T := by
  refine Nat.lt_pow_two_of_testBit _ fun b hb => ?_
  rw [dig, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hbS : b < S
  · have hm : (mask S T r).testBit (S * j + b) = true := (testBit_mask r _).2 ⟨j, hj, by omega, by omega⟩
    have h0 := congrArg (fun z => z.testBit (S * j + b)) h
    simp only [Nat.testBit_land, hm, Bool.and_true, Nat.zero_testBit] at h0
    simp [h0]
  · simp [hbS]

lemma dig_zero (S n : ℕ) : dig S n 0 = n % 2 ^ S := by simp [dig]

lemma dig_succ (S n j : ℕ) : dig S n (j + 1) = dig S (n / 2 ^ S) j := by
  simp only [dig, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

lemma eq_sum_dig {S : ℕ} (r : ℕ) {n : ℕ} (h : n >>> (S * r) = 0) :
    n = ∑ j ∈ range r, dig S n j * 2 ^ (S * j) := by
  induction r generalizing n with
  | zero => simpa using h
  | succ r ih =>
    have h' : (n / 2 ^ S) >>> (S * r) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.shiftRight_eq_div_pow]
      rw [show S + S * r = S * (r + 1) by ring]; exact h
    rw [sum_range_succ', dig_zero, mul_zero, pow_zero, mul_one]
    simp_rw [dig_succ, show ∀ j, S * (j + 1) = S + S * j from fun j => by ring, pow_add, ← mul_assoc,
      mul_comm _ (2 ^ S), mul_assoc, ← mul_sum, ← ih h']
    exact (Nat.mod_add_div n (2 ^ S)).symm.trans (add_comm _ _)

lemma digits_unique {S : ℕ} (r : ℕ) {a b : ℕ → ℕ} (ha : ∀ j < r, a j < 2 ^ S) (hb : ∀ j < r, b j < 2 ^ S)
    (h : ∑ j ∈ range r, a j * 2 ^ (S * j) = ∑ j ∈ range r, b j * 2 ^ (S * j)) :
    ∀ j < r, a j = b j := by
  induction r generalizing a b with
  | zero => intro j hj; omega
  | succ r ih =>
    have split : ∀ f : ℕ → ℕ, ∑ j ∈ range (r + 1), f j * 2 ^ (S * j) =
        f 0 + 2 ^ S * ∑ j ∈ range r, f (j + 1) * 2 ^ (S * j) := fun f => by
      rw [sum_range_succ', mul_sum, add_comm]; congr 1
      · simp
      · refine sum_congr rfl fun j _ => ?_; rw [show S * (j + 1) = S + S * j by ring, pow_add]; ring
    rw [split, split] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % 2 ^ S) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 (by omega)),
        Nat.mod_eq_of_lt (hb 0 (by omega))] using this
    have hpos : 0 < 2 ^ S := by positivity
    have hrest := ih (a := fun j => a (j + 1)) (b := fun j => b (j + 1))
      (fun j hj => ha _ (by omega)) (fun j hj => hb _ (by omega))
      (by rw [h0] at h; exact Nat.eq_of_mul_eq_mul_left hpos (by omega))
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact hrest j (by omega)

/-- **Soundness of one packed row.** With `M_k < 2^A`, the packed columns `np_k` having `r` digits
`< 2^T`, `q` having `r` digits `< 2^U`, `c · 2^{A+T} ≤ 2^S` and `P · 2^U < 2^S`, the packed equation
`∑_k M_k np_k = 2^{S i} + P q` gives, for every `j < r`,
`∑_k M_k · dig(np_k, j) = δ_{ij} + P · dig(q, j)`. -/
theorem packed_row {S A T U r c P : ℕ} {M np : ℕ → ℕ} {q i : ℕ} (hi : i < r)
    (hM : ∀ k < c, M k < 2 ^ A) (hnp : ∀ k < c, digOk S T r (np k) = true)
    (hq : digOk S U r q = true) (hP1 : 1 ≤ P) (hc : c * 2 ^ (A + T) ≤ 2 ^ S) (hP : P * 2 ^ U < 2 ^ S)
    (h : ∑ k ∈ range c, M k * np k = 2 ^ (S * i) + P * q) :
    ∀ j < r, ∑ k ∈ range c, M k * dig S (np k) j = (if j = i then 1 else 0) + P * dig S q j := by
  simp only [digOk, Bool.and_eq_true, beq_iff_eq] at hnp hq
  have hexp : ∀ k < c, np k = ∑ j ∈ range r, dig S (np k) j * 2 ^ (S * j) :=
    fun k hk => eq_sum_dig r (hnp k hk).1
  have hq' := eq_sum_dig (S := S) r hq.1
  refine digits_unique (S := S) r (a := fun j => ∑ k ∈ range c, M k * dig S (np k) j)
    (b := fun j => (if j = i then 1 else 0) + P * dig S q j) ?_ ?_ ?_
  · intro j hj
    calc ∑ k ∈ range c, M k * dig S (np k) j ≤ ∑ k ∈ range c, (2 ^ A - 1) * (2 ^ T - 1) := by
          refine sum_le_sum fun k hk => Nat.mul_le_mul ?_ ?_
          · have := hM k (mem_range.1 hk); omega
          · have := dig_lt (hnp k (mem_range.1 hk)).2 hj; omega
      _ < 2 ^ S := by
          rw [sum_const, card_range, smul_eq_mul]
          have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
          have : (2 ^ A - 1) * (2 ^ T - 1) < 2 ^ (A + T) := by
            rw [pow_add]
            calc (2 ^ A - 1) * (2 ^ T - 1) ≤ (2 ^ A - 1) * 2 ^ T := Nat.mul_le_mul_left _ (by omega)
              _ < 2 ^ A * 2 ^ T := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          rcases Nat.eq_zero_or_pos c with hc0 | hc0
          · subst hc0; simp
          · calc c * ((2 ^ A - 1) * (2 ^ T - 1)) < c * 2 ^ (A + T) := Nat.mul_lt_mul_of_pos_left this hc0
              _ ≤ 2 ^ S := hc
  · intro j hj
    have hd := dig_lt hq.2 hj
    have : P * dig S q j + 1 ≤ P * 2 ^ U := by
      have : P * dig S q j < P * 2 ^ U := Nat.mul_lt_mul_of_pos_left hd hP1
      omega
    split_ifs <;> omega
  · have L : ∑ j ∈ range r, (∑ k ∈ range c, M k * dig S (np k) j) * 2 ^ (S * j) =
        ∑ k ∈ range c, M k * np k := by
      simp_rw [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun k hk => ?_
      conv_rhs => rw [hexp k (mem_range.1 hk)]
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    have R : ∑ j ∈ range r, ((if j = i then 1 else 0) + P * dig S q j) * 2 ^ (S * j) =
        2 ^ (S * i) + P * q := by
      simp_rw [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range,
        if_pos hi]
      conv_rhs => rw [hq']
      rw [mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_; ring
    exact L.trans (h.trans R.symm)

end JSP773.DPack
