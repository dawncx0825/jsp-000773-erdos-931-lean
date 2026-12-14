/-
Appendix D §4.2, shifted branch: the closed form of the layer index.

`shIdx` is defined by filtering the whole layer table of a parity class, which costs
`O(#layers^2)` kernel work.  This file replaces it by a sum of `w + 1` ceilings, which is what
makes a per-slope `decide` affordable.
-/
import JSP773.DShiftData

namespace JSP773.DSec1

open Finset

/-! ### Counting a residue class in an initial segment -/

/-- The number of `a < N` with `a % d = c`. -/
def modCountN (N c d : ℕ) : ℕ := if N ≤ c then 0 else (N - 1 - c) / d + 1

lemma filter_mod_eq_image (N c d : ℕ) (hd : 0 < d) (hc : c < d) :
    ((range N).filter fun a => a % d = c)
      = (range (modCountN N c d)).image (fun t => c + d * t) := by
  classical
  ext a
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨haN, hac⟩
    have hca : c ≤ a := hac ▸ Nat.mod_le a d
    have hdvd : d ∣ a - c := by
      have hmod : Nat.ModEq d c a := by
        show c % d = a % d
        rw [hac, Nat.mod_eq_of_lt hc]
      exact (Nat.modEq_iff_dvd' hca).mp hmod
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_, by omega⟩
    have h1 : d * t ≤ N - 1 - c := by omega
    have h1' : t * d ≤ N - 1 - c := by rw [Nat.mul_comm]; exact h1
    unfold modCountN
    have h2 : t ≤ (N - 1 - c) / d := (Nat.le_div_iff_mul_le hd).mpr h1'
    split_ifs with h
    · omega
    · omega
  · rintro ⟨t, ht, rfl⟩
    unfold modCountN at ht
    split_ifs at ht with h
    · omega
    · have h1 : t ≤ (N - 1 - c) / d := by omega
      have h2' : t * d ≤ N - 1 - c := (Nat.le_div_iff_mul_le hd).mp h1
      have h2 : d * t ≤ N - 1 - c := by rw [Nat.mul_comm] at h2'; exact h2'
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc

lemma card_filter_mod (N c d : ℕ) (hd : 0 < d) (hc : c < d) :
    ((range N).filter fun a => a % d = c).card = modCountN N c d := by
  classical
  rw [filter_mod_eq_image N c d hd hc,     card_image_of_injective _ (fun s t h => Nat.eq_of_mul_eq_mul_left hd (by omega)),
    card_range]

/-! ### The closed form of the layer index -/

/-- `shJ` at the top of row `s`. -/
def shJ0 (L w y s : ℕ) : ℤ := shJ L w y s 0

/-- `shV` at the top of row `s`. -/
def shV0 (K L m n w x y s : ℕ) : ℤ := shV K L m n w x y s 0

/-- The modulus of the tiebreak key. -/
def shKey (L w : ℕ) : ℤ := ((w : ℤ) + 1) * L + 1

lemma shJ_eq_sub (L w y s b : ℕ) : shJ L w y s b = shJ0 L w y s - b := by
  simp only [shJ, shJ0]; push_cast; ring

lemma shV_eq_sub (K L m n w x y s b : ℕ) :
    shV K L m n w x y s b = shV0 K L m n w x y s - n * b := by
  simp only [shV, shV0, shJ_eq_sub]; ring

lemma shW_eq (K L m n w x y s b : ℕ) :
    shW K L m n w x y (s, b)
      = shV0 K L m n w x y s * shKey L w - s * L - b * ((n : ℤ) * shKey L w + 1) := by
  simp only [shW, shV_eq_sub, shKey]; push_cast; ring

lemma shKey_pos (L w : ℕ) : 0 < shKey L w := by
  simp only [shKey]; positivity

/-- The first `b` of row `s` lying in the tie bin of `z`. -/
def shB0 (L w y q : ℕ) (s : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ)).toNat

/-- The strict cap on `b` in row `s` coming from the order condition. -/
def shBcap (K L m n w x y : ℕ) (s : ℕ) (z : ℕ × ℕ) : ℕ :=
  ((shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1)
      / ((n : ℤ) * shKey L w + 1) + 1).toNat

/-- **The layer index without a sort.**  A sum of `w + 1` residue-class counts. -/
def shIdxF (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℕ :=
  ∑ s ∈ range (w + 1),
    modCountN (min (shBcap K L m n w x y s z) L) (shB0 L w y q s z) (2 * q)

/-- The order condition on a layer of row `s`, as a bound on `b`. -/
lemma order_iff {K L m n w x y s b : ℕ} {z : ℕ × ℕ} (hn : 0 < n) :
    shW K L m n w x y z < shW K L m n w x y (s, b) ↔ b < shBcap K L m n w x y s z := by
  have hk := shKey_pos L w
  have hd : (0 : ℤ) < (n : ℤ) * shKey L w + 1 := by
    have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    nlinarith
  rw [shW_eq K L m n w x y s b]
  rw [shBcap, Int.lt_toNat]
  constructor
  · intro h
    have h0 := Int.add_one_le_of_lt h
    have h1 : (b : ℤ) * ((n : ℤ) * shKey L w + 1)
        ≤ shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1 := by linarith
    have := (Int.le_ediv_iff_mul_le hd).mpr h1
    linarith
  · intro h
    have h1 : (b : ℤ)
        ≤ (shV0 K L m n w x y s * shKey L w - s * L - shW K L m n w x y z - 1)
            / ((n : ℤ) * shKey L w + 1) := by linarith
    have := (Int.le_ediv_iff_mul_le hd).mp h1
    linarith

/-- Shifting a residue class. -/
lemma emod_sub_iff (M a b c : ℤ) : (a - b) % M = c % M ↔ b % M = (a - c) % M := by
  constructor <;> intro h
  · have h1 : M ∣ c - (a - b) := Int.modEq_iff_dvd.mp h
    refine Int.modEq_iff_dvd.mpr ?_
    have : (a - c) - b = -(c - (a - b)) := by ring
    rw [this]
    exact dvd_neg.mpr h1
  · have h1 : M ∣ (a - c) - b := Int.modEq_iff_dvd.mp h
    refine Int.modEq_iff_dvd.mpr ?_
    have : c - (a - b) = -((a - c) - b) := by ring
    rw [this]
    exact dvd_neg.mpr h1

lemma shB0_lt {L w y q : ℕ} (hq : 0 < q) (s : ℕ) (z : ℕ × ℕ) : shB0 L w y q s z < 2 * q := by
  have hM : (0 : ℤ) < ((2 * q : ℕ) : ℤ) := by positivity
  have := Int.emod_lt_of_pos (shJ0 L w y s - shBin L w y q z) hM
  rw [shB0]
  omega

/-- `shBin` of a layer of row `s`. -/
lemma shBin_row (L w y q s b : ℕ) :
    shBin L w y q (s, b) = (shJ0 L w y s - (b : ℤ)) % ((2 * q : ℕ) : ℤ) := by
  simp only [shBin, shMod, shJ_eq_sub]

/-- The bin condition on a layer of row `s`, as a residue condition on `b`. -/
lemma bin_iff {L w y q s b : ℕ} {z : ℕ × ℕ} (hq : 0 < q) :
    shBin L w y q (s, b) = shBin L w y q z ↔ b % (2 * q) = shB0 L w y q s z := by
  have hMpos : (0 : ℤ) < ((2 * q : ℕ) : ℤ) := by
    have : 0 < 2 * q := by omega
    exact_mod_cast this
  have hbin : shBin L w y q z % ((2 * q : ℕ) : ℤ) = shBin L w y q z := by
    simp only [shBin, shMod]
    exact Int.emod_emod_of_dvd _ dvd_rfl
  have hB0 : ((shB0 L w y q s z : ℕ) : ℤ)
      = (shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ) := by
    rw [shB0, Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hMpos))]
  rw [shBin_row]
  constructor
  · intro h
    have h1 : (shJ0 L w y s - (b : ℤ)) % ((2 * q : ℕ) : ℤ)
        = shBin L w y q z % ((2 * q : ℕ) : ℤ) := by rw [hbin, h]
    have h2 := (emod_sub_iff _ _ _ _).mp h1
    have h3 : ((b % (2 * q) : ℕ) : ℤ) = ((shB0 L w y q s z : ℕ) : ℤ) := by
      rw [Int.natCast_mod, h2, hB0]
    exact_mod_cast h3
  · intro h
    have h3 : (b : ℤ) % ((2 * q : ℕ) : ℤ)
        = (shJ0 L w y s - shBin L w y q z) % ((2 * q : ℕ) : ℤ) := by
      have hc : ((b % (2 * q) : ℕ) : ℤ) = ((shB0 L w y q s z : ℕ) : ℤ) := by exact_mod_cast h
      rw [Int.natCast_mod] at hc
      rw [hc, hB0]
    have h1 := (emod_sub_iff ((2 * q : ℕ) : ℤ) (shJ0 L w y s) (b : ℤ)
      (shBin L w y q z)).mpr h3
    rw [h1, hbin]

/-! ### The parity filter is redundant inside a bin -/

lemma parity_of_bin {L v w y q s b : ℕ} {z : ℕ × ℕ} (hq : 0 < q) (hz : z ∈ shLay L v w)
    (hs : s ≤ w) (h : shBin L w y q (s, b) = shBin L w y q z) :
    (b + L * (w - s)) % 2 = v % 2 := by
  have hzr : z.1 ≤ w := shLay_r_le hz
  have hzp : (z.2 + L * (w - z.1)) % 2 = v % 2 := by
    have h' := hz
    rw [shLay, mem_filter] at h'
    exact h'.2
  have hdvd : (2 : ℤ) ∣ ((2 * q : ℕ) : ℤ) := ⟨(q : ℤ), by push_cast; ring⟩
  have h1 : shJ L w y s b % ((2 * q : ℕ) : ℤ) = shJ L w y z.1 z.2 % ((2 * q : ℕ) : ℤ) := by
    simpa only [shBin, shMod] using h
  have h2 : shJ L w y s b % 2 = shJ L w y z.1 z.2 % 2 := by
    calc shJ L w y s b % 2 = shJ L w y s b % ((2 * q : ℕ) : ℤ) % 2 :=
          (Int.emod_emod_of_dvd _ hdvd).symm
      _ = shJ L w y z.1 z.2 % ((2 * q : ℕ) : ℤ) % 2 := by rw [h1]
      _ = shJ L w y z.1 z.2 % 2 := Int.emod_emod_of_dvd _ hdvd
  rw [shJ_expand, shJ_expand] at h2
  have hc1 : ((L * (w - s) : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) - (s : ℤ) * (L : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hs]; ring
  have hc2 : ((L * (w - z.1) : ℕ) : ℤ) = (w : ℤ) * (L : ℤ) - (z.1 : ℤ) * (L : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hzr]; ring
  omega

/-! ### Splitting a filtered product -/

lemma card_filter_product {α β : Type*} (A : Finset α) (B : Finset β)
    (Q : α × β → Prop) [DecidablePred Q] :
    ((A ×ˢ B).filter Q).card = ∑ a ∈ A, (B.filter fun b => Q (a, b)).card := by
  classical
  rw [card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => (card_filter _ _).symm

/-! ### The closed form -/

/-- **The layer index has a closed form.**  The sort is replaced by `w + 1` residue counts. -/
theorem shIdx_eq_shIdxF {K L m n w x y v q : ℕ} {z : ℕ × ℕ} (hn : 0 < n) (hq : 0 < q)
    (hz : z ∈ shLay L v w) :
    shIdx K L m n w x y v q z = shIdxF K L m n w x y v q z := by
  classical
  rw [shIdx, shLay, Finset.filter_filter, card_filter_product, shIdxF]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [mem_range] at hs
  have hsw : s ≤ w := by omega
  have hset : ((range L).filter fun b => (((s, b) : ℕ × ℕ).2 + L * (w - ((s, b) : ℕ × ℕ).1)) % 2
        = v % 2 ∧ (shBin L w y q (s, b) = shBin L w y q z ∧
          shW K L m n w x y z < shW K L m n w x y (s, b)))
      = (range (min (shBcap K L m n w x y s z) L)).filter
          (fun b => b % (2 * q) = shB0 L w y q s z) := by
    ext b
    simp only [mem_filter, mem_range, lt_min_iff]
    constructor
    · rintro ⟨hbL, -, hbin, hord⟩
      exact ⟨⟨(order_iff hn).mp hord, hbL⟩, (bin_iff hq).mp hbin⟩
    · rintro ⟨⟨hcap, hbL⟩, hmod⟩
      have hbin := (bin_iff (L := L) (w := w) (y := y) (q := q) (s := s) (b := b) (z := z) hq).mpr
        hmod
      exact ⟨hbL, parity_of_bin (v := v) hq hz hsw hbin, hbin, (order_iff hn).mpr hcap⟩
  rw [hset, card_filter_mod _ _ _ (by omega) (shB0_lt hq s z)]

/-! ### The column count without a sort -/

/-- `shTz` with the closed-form index. -/
def shTzF (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  shV K L m n w x y z.1 z.2 - (shC w x y : ℤ) * (shIdxF K L m n w x y v q z) * m

/-- `scount` with the closed-form index: this is what a per-slope `decide` evaluates. -/
def scountF (K L m n w x y u v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w,
    if 0 < shTzF K L m n w x y v q z then
      parCount (shAmax m (shTzF K L m n w x y v q z)) ((u + K * z.1) % 2) else 0

lemma shTz_eq_shTzF {K L m n w x y v q : ℕ} {z : ℕ × ℕ} (hn : 0 < n) (hq : 0 < q)
    (hz : z ∈ shLay L v w) :
    shTz K L m n w x y v q z = shTzF K L m n w x y v q z := by
  simp only [shTz, shTzF, shIdx_eq_shIdxF hn hq hz]

lemma scount_eq_scountF {K L m n w x y u v q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    scount K L m n w x y u v q = scountF K L m n w x y u v q := by
  classical
  rw [scount, scountF]
  refine Finset.sum_congr rfl ?_
  intro z hz
  rw [shTz_eq_shTzF hn hq hz]

/-- **The number of selected columns, sort-free.** -/
theorem card_shCols_fast (K L m n w x y u v q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (shCols K L m n w x y u v q).card = scountF K L m n w x y u v q := by
  rw [card_shCols, scount_eq_scountF hn hq]

end JSP773.DSec1
