import JSP773.DShiftFast

/-!
# Appendix D §4.2: the uniform lower bound for large denominators

The shifted branch needs, for each slope, one inequality `Erows < scount`.  Checking it slope by
slope is hopeless for the whole window, but it holds *uniformly* once the denominator `q` is at
least `10`: this file builds that bound.

The engine is `sum_topRk_ge`, a finite-set inequality: if the weight `f` grows with the key and
every element pays `c` per element above it, then the total positive part is at least the weight
of *any* subset of the same size, minus `c * (a.choose 2)`.  Peilin's §4.2 applies it with the
subset "the first `m` columns of each of the four rows", which has a closed-form weight sum.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.DSec1

open Finset

variable {α : Type*} [DecidableEq α]

/-- The number of elements of `X` whose key is above `x`'s: the index of `x` counted from the top. -/
def topRk (X : Finset α) (key : α → ℤ) (x : α) : ℕ := (X.filter fun z => key x < key z).card

lemma topRk_lt_card {X : Finset α} {key : α → ℤ} {x : α} (hx : x ∈ X) :
    topRk X key x < X.card := by
  have hsub : (X.filter fun z => key x < key z) ⊆ X.erase x := by
    intro z hz
    rw [mem_filter] at hz
    exact mem_erase.2 ⟨by rintro rfl; exact absurd hz.2 (lt_irrefl _), hz.1⟩
  calc topRk X key x ≤ (X.erase x).card := card_le_card hsub
    _ < X.card := by rw [card_erase_of_mem hx]; exact Nat.sub_lt (card_pos.2 ⟨x, hx⟩) one_pos

lemma topRk_lt_of_key_lt {X : Finset α} {key : α → ℤ} {x z : α} (hz : z ∈ X)
    (h : key x < key z) : topRk X key z < topRk X key x := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, h.trans hy.2⟩
  · intro hsub
    have : z ∈ X.filter fun y => key z < key y := hsub (mem_filter.2 ⟨hz, h⟩)
    exact absurd (mem_filter.1 this).2 (lt_irrefl _)

/-- The rank from the top is injective on `X` when the key is. -/
lemma topRk_injOn {X : Finset α} {key : α → ℤ}
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) :
    ∀ x ∈ X, ∀ z ∈ X, topRk X key x = topRk X key z → x = z := by
  intro x hx z hz h
  rcases lt_trichotomy (key x) (key z) with hk | hk | hk
  · exact absurd h (Nat.ne_of_gt (topRk_lt_of_key_lt hz hk))
  · exact hinj x hx z hz hk
  · exact absurd h (Ne.symm (Nat.ne_of_gt (topRk_lt_of_key_lt (x := z) (z := x) hx hk)))

/-- Every rank below `X.card` is attained. -/
lemma topRk_surj {X : Finset α} {key : α → ℤ}
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) {j : ℕ} (hj : j < X.card) :
    ∃ x ∈ X, topRk X key x = j := by
  have hmaps : ∀ x ∈ X, topRk X key x ∈ range X.card := fun x hx =>
    mem_range.2 (topRk_lt_card hx)
  have := surj_on_of_inj_on_of_card_le (s := X) (t := range X.card)
    (fun x hx => topRk X key x) hmaps
    (fun a₁ a₂ h₁ h₂ h => topRk_injOn hinj a₁ h₁ a₂ h₂ h) (by simp)
  obtain ⟨x, hx, hxj⟩ := this j (mem_range.2 hj)
  exact ⟨x, hx, hxj.symm⟩

/-- The ranks of `X` sum to `X.card.choose 2`. -/
lemma sum_topRk (X : Finset α) (key : α → ℤ)
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z) :
    ∑ x ∈ X, topRk X key x = X.card.choose 2 := by
  have himg : X.image (topRk X key) = range X.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (topRk_lt_card hx)
    · rw [card_range, card_image_of_injOn (fun x hx z hz h => topRk_injOn hinj x hx z hz h)]
  have : ∑ x ∈ X, topRk X key x = ∑ j ∈ X.image (topRk X key), j := by
    rw [sum_image (fun x hx z hz h => topRk_injOn hinj x hx z hz h)]
  rw [this, himg]
  have h2 := Finset.sum_range_id_mul_two X.card
  rw [Nat.choose_two_right]
  omega

/-- **Lemma 3, the subset bound.**  If `f` is monotone in the key and every element pays `c` for
each element of strictly larger key, then the total positive part is at least the weight of *any*
subset `Y ⊆ X`, less `c * C(|Y|, 2)`.  `Y` need not be an initial segment of the order: that is
what lets §4.2 choose "the first `m` columns of each of the four rows", whose weight sum has a
closed form.

The charge `c` need not be nonnegative here: each selected element is paid for by one element of
`X` of the *same* rank, so the remaining terms are discarded through `max 0` alone. -/
theorem sum_topRk_ge {X Y : Finset α} (key f : α → ℤ) (c : ℤ)
    (hinj : ∀ x ∈ X, ∀ z ∈ X, key x = key z → x = z)
    (hmono : ∀ x ∈ X, ∀ z ∈ X, key x ≤ key z → f x ≤ f z)
    (hY : Y ⊆ X) :
    (∑ y ∈ Y, f y) - c * (Y.card.choose 2 : ℤ)
      ≤ ∑ x ∈ X, max 0 (f x - c * (topRk X key x : ℤ)) := by
  classical
  have hYinj : ∀ x ∈ Y, ∀ z ∈ Y, key x = key z → x = z := fun x hx z hz h =>
    hinj x (hY hx) z (hY hz) h
  have hrk : ∀ y ∈ Y, topRk Y key y ≤ topRk X key y := fun _ _ =>
    card_le_card (filter_subset_filter _ hY)
  have hex : ∀ y ∈ Y, ∃ x ∈ X, topRk X key x = topRk Y key y := fun y hy =>
    topRk_surj hinj (lt_of_lt_of_le (topRk_lt_card hy) (card_le_card hY))
  choose φ hφ hφr using hex
  have hkey : ∀ y (hy : y ∈ Y), key y ≤ key (φ y hy) := by
    intro y hy
    by_contra hlt
    push_neg at hlt
    have h1 : topRk X key y < topRk X key (φ y hy) := topRk_lt_of_key_lt (hY hy) hlt
    rw [hφr y hy] at h1
    exact absurd (hrk y hy) (not_le.2 h1)
  have hφinj : ∀ y ∈ Y.attach, ∀ z ∈ Y.attach, φ y.1 y.2 = φ z.1 z.2 → y = z := by
    intro y _ z _ h
    have hr : topRk Y key y.1 = topRk Y key z.1 := by
      rw [← hφr y.1 y.2, ← hφr z.1 z.2, h]
    exact Subtype.ext (topRk_injOn hYinj y.1 y.2 z.1 z.2 hr)
  have hstep : ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ))
      ≤ ∑ x ∈ X, max 0 (f x - c * (topRk X key x : ℤ)) := by
    have himg : ∑ x ∈ Y.attach.image (fun y => φ y.1 y.2),
          max 0 (f x - c * (topRk X key x : ℤ))
        = ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) :=
      Finset.sum_image hφinj
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => le_max_left _ _)
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    exact hφ y.1 y.2
  have hterm : ∀ y ∈ Y.attach, f y.1 - c * (topRk Y key y.1 : ℤ)
      ≤ max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) := by
    intro y _
    refine le_trans ?_ (le_max_right _ _)
    rw [hφr y.1 y.2]
    have := hmono y.1 (hY y.2) (φ y.1 y.2) (hφ y.1 y.2) (hkey y.1 y.2)
    linarith
  have hsum : ∑ y ∈ Y, ((topRk Y key y : ℤ)) = (Y.card.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, sum_topRk Y key hYinj]
  calc (∑ y ∈ Y, f y) - c * (Y.card.choose 2 : ℤ)
      = ∑ y ∈ Y, (f y - c * (topRk Y key y : ℤ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    _ = ∑ y ∈ Y.attach, (f y.1 - c * (topRk Y key y.1 : ℤ)) := (Finset.sum_attach _ _).symm
    _ ≤ ∑ y ∈ Y.attach, max 0 (f (φ y.1 y.2) - c * (topRk X key (φ y.1 y.2) : ℤ)) :=
        Finset.sum_le_sum hterm
    _ ≤ _ := hstep

/-! ### From the four parity classes down to one

Peilin's count satisfies `∑_{u,v} E_uv = k ℓ` exactly, so a *total* column count above `k ℓ`
already forces one class to overflow.  §4.2 proves the stronger `> (k+1)(ℓ+1)`, which implies
this one. -/

lemma Nraw_311 : Nraw 3 1 1 0 0 = 1 := by decide

lemma ijSet_311 : ijSet 3 1 1 = {((0 : ℕ), (0 : ℕ))} := by decide

lemma Erows_311 (K L u v : ℕ) : Erows K L u v 3 1 1 = Hc K u * Hc L v := by
  rw [Erows, ijSet_311, Finset.sum_singleton, Nraw_311]
  simp

/-- The two parities of one axis split `k = K + 1`. -/
lemma Hc_sum_parity (K : ℕ) : Hc K 0 + Hc K 1 = K + 1 := by unfold Hc; omega

/-- **Pigeonhole over the four parity classes.**  `∑ E_uv = k ℓ`, so any count whose total beats
`k ℓ` beats `E_uv` in at least one class. -/
theorem exists_row_overflow {K L : ℕ} (C : ℕ → ℕ → ℕ)
    (h : (K + 1) * (L + 1) < C 0 0 + C 0 1 + C 1 0 + C 1 1) :
    ∃ u v, Erows K L u v 3 1 1 < C u v := by
  by_contra hcon
  push_neg at hcon
  have h00 := hcon 0 0
  have h01 := hcon 0 1
  have h10 := hcon 1 0
  have h11 := hcon 1 1
  rw [Erows_311] at h00 h01 h10 h11
  have hb : C 0 0 + C 0 1 + C 1 0 + C 1 1
      ≤ Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h00 h01) h10) h11
  have he : Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1
      = (K + 1) * (L + 1) := by
    rw [show Hc K 0 * Hc L 0 + Hc K 0 * Hc L 1 + Hc K 1 * Hc L 0 + Hc K 1 * Hc L 1
        = (Hc K 0 + Hc K 1) * (Hc L 0 + Hc L 1) from by ring, Hc_sum_parity, Hc_sum_parity]
  omega

/-! ### The two first parities of a layer

Summing a layer's count over `u` drops the `a`-parity: what is left is the whole admissible range
of `a`, which is the `L_m` of the layer's threshold.  This is the step that turns the four class
counts into one sum over layers, GPT's remark that "each layer meets exactly one `v`, and the two
`u` hit the residues `0` and `1` once each". -/

lemma parCount_add (M : ℕ) : parCount M 0 + parCount M 1 = M + 1 := by
  unfold parCount
  split_ifs <;> omega

lemma parCount_pair (M t : ℕ) :
    parCount M ((0 + t) % 2) + parCount M ((1 + t) % 2) = M + 1 := by
  have h : ((0 + t) % 2 = 0 ∧ (1 + t) % 2 = 1) ∨ ((0 + t) % 2 = 1 ∧ (1 + t) % 2 = 0) := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact parCount_add M
  · rw [h1, h2, Nat.add_comm]; exact parCount_add M

/-- The whole admissible range of `a` on the layers of one second parity class. -/
def layTot (K L m n w x y v q : ℕ) : ℕ :=
  ∑ z ∈ shLay L v w,
    if 0 < shTz K L m n w x y v q z then shAmax m (shTz K L m n w x y v q z) + 1 else 0

lemma scount_pair (K L m n w x y v q : ℕ) :
    scount K L m n w x y 0 v q + scount K L m n w x y 1 v q = layTot K L m n w x y v q := by
  rw [scount, scount, layTot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, if_pos h, if_pos h]
    exact parCount_pair _ _
  · simp [h]

/-- **The shape of the uniform bound.**  Beating `k ℓ` with the two layer sums gives one parity
class with more columns than equations. -/
theorem exists_row_overflow_of_layTot {K L m n w x y q : ℕ}
    (h : (K + 1) * (L + 1) < layTot K L m n w x y 0 q + layTot K L m n w x y 1 q) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n w x y u v q := by
  refine exists_row_overflow (fun u v => scount K L m n w x y u v q) ?_
  have h0 := scount_pair K L m n w x y 0 q
  have h1 := scount_pair K L m n w x y 1 q
  omega

/-! ### One layer's count against its threshold

`m * (layer count) ≥ max 0 (threshold)`: the count is `⌈T/m⌉` and loses at most `m - 1`.  This is
the only place the floor division appears; everything above it is exact. -/

lemma shAmax_ge {m : ℕ} (hm : 0 < m) {T : ℤ} (hT : 0 < T) :
    T ≤ (m : ℤ) * ((shAmax m T : ℤ) + 1) := by
  have h1 : (0:ℤ) < m := by exact_mod_cast hm
  have h2 : (0:ℤ) ≤ T - 1 := by omega
  have h3 : ((shAmax m T : ℕ) : ℤ) = (T - 1) / m := by
    rw [shAmax]; exact Int.toNat_of_nonneg (Int.ediv_nonneg h2 h1.le)
  rw [h3, mul_add, mul_one]
  have h4 := Int.emod_def (T - 1) (m : ℤ)
  have h5 := Int.emod_lt_of_pos (T - 1) h1
  omega

/-- One layer's contribution to `layTot`, as an integer. -/
def layA (K L m n w x y v q : ℕ) (z : ℕ × ℕ) : ℤ :=
  if 0 < shTz K L m n w x y v q z then (shAmax m (shTz K L m n w x y v q z) : ℤ) + 1 else 0

lemma layTot_cast (K L m n w x y v q : ℕ) :
    ((layTot K L m n w x y v q : ℕ) : ℤ) = ∑ z ∈ shLay L v w, layA K L m n w x y v q z := by
  rw [layTot, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [layA]
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, if_pos h, Nat.cast_add, Nat.cast_one]
  · rw [if_neg h, if_neg h, Nat.cast_zero]

lemma mul_layA_ge {K L m n w x y v q : ℕ} (hm : 0 < m) (z : ℕ × ℕ) :
    max 0 (shTz K L m n w x y v q z) ≤ (m : ℤ) * layA K L m n w x y v q z := by
  rw [layA]
  by_cases h : 0 < shTz K L m n w x y v q z
  · rw [if_pos h, max_eq_right h.le]
    exact shAmax_ge hm h
  · rw [if_neg h, mul_zero, max_eq_left (by omega)]

/-! ### The layer index is a rank -/

/-- The layers of one tie bin inside a parity class. -/
def shFib (L w y q v : ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (shLay L v w).filter fun z' => shBin L w y q z' = c

lemma shIdx_eq_topRk (K L m n w x y v q : ℕ) (z : ℕ × ℕ) :
    shIdx K L m n w x y v q z
      = topRk (shFib L w y q v (shBin L w y q z)) (shW K L m n w x y) z := by
  rw [shIdx, topRk, shFib, Finset.filter_filter]

/-- **The weight is monotone in the order key.**  `shW` is `shV` scaled past the tie-break range,
so a larger key cannot carry a smaller weight. -/
lemma shV_mono_of_shW_le {K L m n w x y v : ℕ} {z z' : ℕ × ℕ} (hz : z ∈ shLay L v w)
    (hz' : z' ∈ shLay L v w)
    (h : shW K L m n w x y z ≤ shW K L m n w x y z') :
    shV K L m n w x y z.1 z.2 ≤ shV K L m n w x y z'.1 z'.2 := by
  by_contra hcon
  push_neg at hcon
  simp only [shLay, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz hz'
  simp only [shW] at h
  have hr : (z.1 : ℤ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp hz.1.1
  have hb : (z.2 : ℤ) < L := by exact_mod_cast hz.1.2
  have hrnn : (0:ℤ) ≤ (z.1 : ℤ) := Int.natCast_nonneg _
  have hLnn : (0:ℤ) ≤ (L : ℤ) := Int.natCast_nonneg _
  have hS : (0:ℤ) < ((w : ℤ) + 1) * L + 1 := by nlinarith
  have hk : (z.1 : ℤ) * L + z.2 < ((w : ℤ) + 1) * L + 1 := by nlinarith
  have hk' : (0:ℤ) ≤ (z'.1 : ℤ) * L + z'.2 := by positivity
  have hd : (1:ℤ) ≤ shV K L m n w x y z.1 z.2 - shV K L m n w x y z'.1 z'.2 := by omega
  have key : (shV K L m n w x y z.1 z.2 - shV K L m n w x y z'.1 z'.2) * (((w:ℤ) + 1) * L + 1)
      ≤ ((z.1 : ℤ) * L + z.2) - ((z'.1 : ℤ) * L + z'.2) := by
    rw [sub_mul]; linarith
  have hmul := le_mul_of_one_le_left hS.le hd
  linarith

/-! ### The bound on one tie bin, and the sum over bins -/

/-- **One tie bin.**  Any subset of a bin pays `c m` per pair, and no more. -/
theorem bin_bound {K L m n w x y v q : ℕ} {c : ℤ} {Y : Finset (ℕ × ℕ)}
    (hY : Y ⊆ shFib L w y q v c) :
    (∑ z ∈ Y, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * (Y.card.choose 2 : ℤ)
      ≤ ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z) := by
  have hsub : shFib L w y q v c ⊆ shLay L v w := Finset.filter_subset _ _
  have hinj : ∀ z ∈ shFib L w y q v c, ∀ z' ∈ shFib L w y q v c,
      shW K L m n w x y z = shW K L m n w x y z' → z = z' :=
    fun z hz z' hz' h => shW_inj (hsub hz) (hsub hz') h
  have hmono : ∀ z ∈ shFib L w y q v c, ∀ z' ∈ shFib L w y q v c,
      shW K L m n w x y z ≤ shW K L m n w x y z' →
      shV K L m n w x y z.1 z.2 ≤ shV K L m n w x y z'.1 z'.2 :=
    fun z hz z' hz' h => shV_mono_of_shW_le (hsub hz) (hsub hz') h
  have hstep := sum_topRk_ge (X := shFib L w y q v c) (Y := Y) (shW K L m n w x y)
    (fun z => shV K L m n w x y z.1 z.2) ((shC w x y : ℤ) * m) hinj hmono hY
  refine hstep.trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_))
  have hc : shBin L w y q z = c := (Finset.mem_filter.1 hz).2
  rw [shTz, shIdx_eq_topRk, hc]
  ring_nf

/-- **The whole parity class.**  Summing the bin bounds against `m * layTot`. -/
theorem layTot_ge {K L m n w x y v q : ℕ} (hm : 0 < m) {Bins : Finset ℤ}
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) (Y : ℤ → Finset (ℕ × ℕ))
    (hY : ∀ c ∈ Bins, Y c ⊆ shFib L w y q v c) :
    (∑ c ∈ Bins, ((∑ z ∈ Y c, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * ((Y c).card.choose 2 : ℤ)))
      ≤ (m : ℤ) * (layTot K L m n w x y v q : ℕ) := by
  have h1 : (∑ c ∈ Bins, ((∑ z ∈ Y c, shV K L m n w x y z.1 z.2)
        - ((shC w x y : ℤ) * m) * ((Y c).card.choose 2 : ℤ)))
      ≤ ∑ c ∈ Bins, ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z) :=
    Finset.sum_le_sum fun c hc => bin_bound (hY c hc)
  have h2 : ∑ c ∈ Bins, ∑ z ∈ shFib L w y q v c, max 0 (shTz K L m n w x y v q z)
      = ∑ z ∈ shLay L v w, max 0 (shTz K L m n w x y v q z) :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  have h3 : ∑ z ∈ shLay L v w, max 0 (shTz K L m n w x y v q z)
      ≤ ∑ z ∈ shLay L v w, (m : ℤ) * layA K L m n w x y v q z :=
    Finset.sum_le_sum fun z _ => mul_layA_ge hm z
  have h4 : ∑ z ∈ shLay L v w, (m : ℤ) * layA K L m n w x y v q z
      = (m : ℤ) * (layTot K L m n w x y v q : ℕ) := by
    rw [← Finset.mul_sum, layTot_cast]
  omega

/-- Gauss' sum, cast to `ℤ` with the division cleared. -/
lemma two_mul_sum_range_cast (M : ℕ) :
    2 * (∑ b ∈ range M, (b : ℤ)) = (M : ℤ) * ((M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    push_cast
    push_cast at ih
    linarith

/-- The weight of one row `{r} × {b < M}` of the rectangle.  The `b`-dependence of `shV` is the
single term `- n * b`, so the row sum is `M` copies of the top column minus `n` times Gauss' sum. -/
lemma sum_row_rect (K L m n M r : ℕ) :
    (∑ b ∈ range M, shV K L m n 3 1 1 r b)
      = (M : ℤ) * ((m : ℤ) * (((r : ℤ) - 1) * (K : ℤ) - 1)
          + (n : ℤ) * ((2 - (r : ℤ)) * (L : ℤ) - 1))
        - (n : ℤ) * (∑ b ∈ range M, (b : ℤ)) := by
  have hterm : ∀ b ∈ range M, shV K L m n 3 1 1 r b
      = ((m : ℤ) * (((r : ℤ) - 1) * (K : ℤ) - 1)
          + (n : ℤ) * ((2 - (r : ℤ)) * (L : ℤ) - 1)) - (n : ℤ) * (b : ℤ) := by
    intro b _
    simp only [shV, shJ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]

/-- **Lemma 4 of the §4.2 write-up.**  The closed form for the weight of the four-row rectangle:
in our coordinates (`K = k - 1`, `L = ℓ - 1`, `m = d q`, `n = d p`)

`∑_{r<4} ∑_{b<M} S_{r,b} = 2 M (m (K - 2) + n (L - 1 - M))`,

i.e. `2 M (q (k-3) + p (ℓ-2-M))` after dividing by `d`.  No hypothesis on `M`: the identity is
the formal sum, and `M ≤ L` only matters when the rectangle is read back inside `shLay`. -/
theorem sum_rect (K L m n M : ℕ) :
    (∑ r ∈ range 4, ∑ b ∈ range M, shV K L m n 3 1 1 r b)
      = 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ))) := by
  have hb := two_mul_sum_range_cast M
  simp only [sum_row_rect]
  rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_range_succ,
    show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ,
    show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ,
    show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  linear_combination (-2 * (n : ℤ)) * hb

/-- The subset of one tie bin used by the uniform bound: its first `M` columns. -/
def rectY (L w y q v M : ℕ) (c : ℤ) : Finset (ℕ × ℕ) :=
  (shFib L w y q v c).filter fun z => z.2 < M

lemma rectY_subset (L w y q v M : ℕ) (c : ℤ) : rectY L w y q v M c ⊆ shFib L w y q v c :=
  Finset.filter_subset _ _

/-- Summing the chosen subsets over all bins recovers the rectangle inside one parity class. -/
lemma sum_fiber_rect {L w y q v M : ℕ} {Bins : Finset ℤ} (f : ℕ × ℕ → ℤ)
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) :
    ∑ c ∈ Bins, ∑ z ∈ rectY L w y q v M c, f z
      = ∑ z ∈ (shLay L v w).filter (fun z => z.2 < M), f z := by
  have e : ∀ c : ℤ, rectY L w y q v M c
      = ((shLay L v w).filter (fun z => z.2 < M)).filter
          (fun z => shBin L w y q z = c) := by
    intro c
    ext z
    simp only [rectY, shFib, Finset.mem_filter]
    tauto
  simp only [e]
  exact Finset.sum_fiberwise_of_maps_to (fun z hz => hmaps z (Finset.mem_of_mem_filter z hz)) f

/-- The two parity classes together are the full layer rectangle, filter by filter. -/
lemma shLay_filter_pair {β : Type*} [AddCommMonoid β] (f : ℕ × ℕ → β) (L w : ℕ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (∑ z ∈ (shLay L 0 w).filter P, f z) + (∑ z ∈ (shLay L 1 w).filter P, f z)
      = ∑ z ∈ ((range (w + 1)) ×ˢ range L).filter P, f z := by
  have e0 : (shLay L 0 w).filter P
      = (((range (w + 1)) ×ˢ range L).filter P).filter
          (fun z => (z.2 + L * (w - z.1)) % 2 = 0 % 2) := by
    ext z
    simp only [shLay, Finset.mem_filter]
    tauto
  have e1 : (shLay L 1 w).filter P
      = (((range (w + 1)) ×ˢ range L).filter P).filter
          (fun z => ¬ ((z.2 + L * (w - z.1)) % 2 = 0 % 2)) := by
    ext z
    simp only [shLay, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [e0, e1, Finset.sum_filter_add_sum_filter_not]

lemma filter_snd_lt {L w M : ℕ} (hM : M ≤ L) :
    ((range (w + 1)) ×ˢ range L).filter (fun z => z.2 < M) = (range (w + 1)) ×ˢ range M := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The weight of the rectangle `{r < 4} × {b < M}`, read inside the two parity classes of
`shLay`: this is the left-hand side that `layTot_ge` delivers, in closed form. -/
theorem rect_weight (K L m n M : ℕ) (hM : M ≤ L) :
    (∑ z ∈ (shLay L 0 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
      + (∑ z ∈ (shLay L 1 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
      = 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ))) := by
  rw [shLay_filter_pair, filter_snd_lt hM, Finset.sum_product]
  exact sum_rect K L m n M

lemma mem_rectY {L w y q v M : ℕ} {c : ℤ} {z : ℕ × ℕ} :
    z ∈ rectY L w y q v M c ↔ z ∈ shLay L v w ∧ shBin L w y q z = c ∧ z.2 < M := by
  simp only [rectY, shFib, Finset.mem_filter]
  tauto

lemma mem_shLay' {L v w : ℕ} {z : ℕ × ℕ} :
    z ∈ shLay L v w ↔ (z.1 < w + 1 ∧ z.2 < L) ∧ (z.2 + L * (w - z.1)) % 2 = v % 2 := by
  simp only [shLay, Finset.mem_filter, Finset.mem_product, Finset.mem_range]

lemma rectY_eq_filter (L w y q v M : ℕ) (c : ℤ) :
    rectY L w y q v M c
      = ((shLay L v w).filter (fun z => z.2 < M)).filter (fun z => shBin L w y q z = c) := by
  ext z
  simp only [rectY, shFib, Finset.mem_filter]
  tauto

/-- Two layers of one row in the same tie bin have `b` congruent modulo `2 q`. -/
lemma shBin_eq_dvd {L w y q r b b' : ℕ}
    (h : shBin L w y q (r, b) = shBin L w y q (r, b')) :
    ((2 * q : ℕ) : ℤ) ∣ ((b : ℤ) - (b' : ℤ)) := by
  have h' : Int.ModEq ((shMod q : ℕ) : ℤ) (shJ L w y r b) (shJ L w y r b') := h
  have hd := h'.dvd
  have e : shJ L w y r b' - shJ L w y r b = (b : ℤ) - (b' : ℤ) := by
    simp only [shJ]; ring
  rw [e] at hd
  simpa [shMod] using hd

/-- **Lemma 6 of the §4.2 write-up.**  Inside one row the layers of a single tie bin are `2 q`
apart, so among `b < M` at most `⌈M / 2q⌉` of them survive; with `M ≤ 20 t` and `q ≥ 10` that is
at most `t` per row, hence at most `4 t` over the four rows `r < 4`. -/
theorem rectY_card_le {L q v M t : ℕ} (hq : 10 ≤ q) (hM : M ≤ 20 * t) (c : ℤ) :
    (rectY L 3 1 q v M c).card ≤ 4 * t := by
  have h2q : 0 < 2 * q := by omega
  have hmaps : ∀ z ∈ rectY L 3 1 q v M c, (z.1, z.2 / (2 * q)) ∈ (range 4) ×ˢ (range t) := by
    intro z hz
    rw [mem_rectY, mem_shLay'] at hz
    obtain ⟨⟨⟨hr4, _⟩, _⟩, _, hbM⟩ := hz
    have h20 : t * 20 ≤ t * (2 * q) := Nat.mul_le_mul_left t (by omega)
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.div_lt_iff_lt_mul h2q]
    omega
  have hinj : Set.InjOn (fun z : ℕ × ℕ => (z.1, z.2 / (2 * q)))
      (rectY L 3 1 q v M c : Set (ℕ × ℕ)) := by
    intro z hz z' hz' he
    rw [Finset.mem_coe, mem_rectY] at hz hz'
    obtain ⟨_, hc1, _⟩ := hz
    obtain ⟨_, hc2, _⟩ := hz'
    simp only [Prod.mk.injEq] at he
    obtain ⟨hr, hdiv⟩ := he
    have hbin : shBin L 3 1 q (z.1, z.2) = shBin L 3 1 q (z.1, z'.2) := by
      rw [show (z.1, z.2) = z from rfl, hc1, hr, show (z'.1, z'.2) = z' from rfl, hc2]
    have hdvd := shBin_eq_dvd hbin
    have hmod : (z.2 : ℤ) % ((2 * q : ℕ) : ℤ) = (z'.2 : ℤ) % ((2 * q : ℕ) : ℤ) :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    have hmodn : z.2 % (2 * q) = z'.2 % (2 * q) := by
      have h1 : ((z.2 % (2 * q) : ℕ) : ℤ) = ((z'.2 % (2 * q) : ℕ) : ℤ) := by
        push_cast
        push_cast at hmod
        exact hmod
      exact_mod_cast h1
    have hsnd : z.2 = z'.2 := by
      calc z.2 = 2 * q * (z.2 / (2 * q)) + z.2 % (2 * q) := (Nat.div_add_mod _ _).symm
      _ = 2 * q * (z'.2 / (2 * q)) + z'.2 % (2 * q) := by rw [hdiv, hmodn]
      _ = z'.2 := Nat.div_add_mod _ _
    exact Prod.ext hr hsnd
  calc (rectY L 3 1 q v M c).card
      ≤ ((range 4) ×ˢ (range t)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 4 * t := by simp

/-- The counts of the chosen subsets add up to the size of the rectangle slice. -/
lemma sum_rectY_card {L w y q v M : ℕ} {Bins : Finset ℤ}
    (hmaps : ∀ z ∈ shLay L v w, shBin L w y q z ∈ Bins) :
    ∑ c ∈ Bins, (rectY L w y q v M c).card
      = ((shLay L v w).filter (fun z => z.2 < M)).card := by
  simp only [rectY_eq_filter]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun z hz => hmaps z (Finset.mem_of_mem_filter z hz))).symm

lemma shLay_filter_card_pair (L w : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((shLay L 0 w).filter P).card + ((shLay L 1 w).filter P).card
      = (((range (w + 1)) ×ˢ range L).filter P).card := by
  simpa only [Finset.card_eq_sum_ones] using shLay_filter_pair (fun _ => (1 : ℕ)) L w P

/-- The rectangle slice has `(w+1) * M` layers, split between the two parity classes. -/
lemma rect_card (L w M : ℕ) (hM : M ≤ L) :
    ((shLay L 0 w).filter (fun z => z.2 < M)).card
      + ((shLay L 1 w).filter (fun z => z.2 < M)).card = (w + 1) * M := by
  rw [shLay_filter_card_pair, filter_snd_lt hM]
  simp

lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    rw [Nat.add_sub_cancel, mul_comm]
    exact (Nat.even_mul_succ_self k).two_dvd

lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.div_mul_cancel (two_dvd_mul_pred n)]

/-- With every fibre of size at most `B`, the total number of ordered-pair collisions is at most
`(B - 1)` times the number of elements. -/
lemma sum_choose_two_le {ι : Type*} {Bins : Finset ι} (N : ι → ℕ) (B : ℕ)
    (hB : ∀ c ∈ Bins, N c ≤ B) :
    (∑ c ∈ Bins, (N c).choose 2) * 2 ≤ (B - 1) * (∑ c ∈ Bins, N c) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [choose_two_mul_two]
  calc N c * (N c - 1) = (N c - 1) * N c := by ring
  _ ≤ (B - 1) * N c := Nat.mul_le_mul_right _ (by have := hB c hc; omega)

/-- One parity class: the rectangle's weight, minus the pair cost of the tie bins, bounds the
layer total.  Everything is doubled so that the `/2` of `choose 2` never appears. -/
theorem layTot_rect_bound {K L m n q M t v : ℕ} (hm : 0 < m) (hq : 10 ≤ q) (hM : M ≤ 20 * t) :
    2 * (∑ z ∈ (shLay L v 3).filter (fun z => z.2 < M), shV K L m n 3 1 1 z.1 z.2)
        - 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
            * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      ≤ 2 * (m : ℤ) * ((layTot K L m n 3 1 1 v q : ℕ) : ℤ) := by
  have hmaps : ∀ z ∈ shLay L v 3, shBin L 3 1 q z ∈ (shLay L v 3).image (shBin L 3 1 q) :=
    fun z hz => Finset.mem_image_of_mem _ hz
  have h1 := layTot_ge (K := K) (L := L) (m := m) (n := n) (w := 3) (x := 1) (y := 1)
    (v := v) (q := q) hm hmaps (rectY L 3 1 q v M) (fun c _ => rectY_subset L 3 1 q v M c)
  rw [Finset.sum_sub_distrib, sum_fiber_rect _ hmaps, ← Finset.mul_sum] at h1
  have hP : (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
      (rectY L 3 1 q v M c).card.choose 2) * 2
      ≤ (4 * t - 1) * (((shLay L v 3).filter (fun z => z.2 < M)).card) := by
    have h := sum_choose_two_le (Bins := (shLay L v 3).image (shBin L 3 1 q))
      (fun c => (rectY L 3 1 q v M c).card) (4 * t) (fun c _ => rectY_card_le hq hM c)
    rwa [sum_rectY_card hmaps] at h
  have hPz : 2 * (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
      ((rectY L 3 1 q v M c).card.choose 2 : ℤ))
      ≤ ((4 * t - 1 : ℕ) : ℤ) * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) := by
    calc 2 * (∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
            ((rectY L 3 1 q v M c).card.choose 2 : ℤ))
        = (((∑ c ∈ (shLay L v 3).image (shBin L 3 1 q),
            (rectY L 3 1 q v M c).card.choose 2) * 2 : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((4 * t - 1) * (((shLay L v 3).filter (fun z => z.2 < M)).card) : ℕ) : ℤ) := by
          exact_mod_cast hP
      _ = ((4 * t - 1 : ℕ) : ℤ)
            * ((((shLay L v 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) := Nat.cast_mul _ _
  have hc3 : (shC 3 1 1 : ℤ) = 3 := by norm_num [shC]
  rw [hc3] at h1
  have hm0 : (0 : ℤ) ≤ 3 * (m : ℤ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hPz hm0
  linarith

/-- Both parity classes together: Peilin's uniform estimate for the four-row rectangle. -/
theorem rect_layTot_bound {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q) (hM : M ≤ 20 * t)
    (hML : M ≤ L) :
    4 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
        - 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ)
      ≤ 2 * (m : ℤ) * (((layTot K L m n 3 1 1 0 q : ℕ) : ℤ)
          + ((layTot K L m n 3 1 1 1 q : ℕ) : ℤ)) := by
  have h0 := layTot_rect_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) (v := 0) hm hq hM
  have h1 := layTot_rect_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) (v := 1) hm hq hM
  have hw := rect_weight K L m n M hML
  have hcard : ((((shLay L 0 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      + ((((shLay L 1 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ) = 4 * (M : ℤ) := by
    have h : (((shLay L 0 3).filter (fun z => z.2 < M)).card)
        + (((shLay L 1 3).filter (fun z => z.2 < M)).card) = 4 * M := by
      simpa using rect_card L 3 M hML
    exact_mod_cast h
  have hA : 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
        * ((((shLay L 0 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      + 3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)
        * ((((shLay L 1 3).filter (fun z => z.2 < M)).card : ℕ) : ℤ)
      = 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ) := by
    linear_combination (3 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ)) * hcard
  linarith

/-- **The uniform row overflow.**  One arithmetic inequality in `K, L, m, n, M, t` forces some
class `(u, v)` to overflow, which is exactly the hypothesis the shifted branch of §4.2 needs.
Reading `m = d q`, `n = d p`, `K = k - 1`, `L = ℓ - 1`, dividing by `d` and taking `M = 20 t`,
this is Peilin's `V(k) > 0`. -/
theorem exists_row_overflow_uniform {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (hM : M ≤ 20 * t) (hML : M ≤ L)
    (hkey : 2 * (m : ℤ) * (((K + 1) * (L + 1) : ℕ) : ℤ)
      < 4 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
          - 12 * (m : ℤ) * ((4 * t - 1 : ℕ) : ℤ) * (M : ℤ)) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  refine exists_row_overflow_of_layTot ?_
  have hb := rect_layTot_bound (K := K) (L := L) (m := m) (n := n) (q := q) (M := M)
    (t := t) hm hq hM hML
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h2m : (0 : ℤ) < 2 * (m : ℤ) := by linarith
  have hlt : 2 * (m : ℤ) * (((K + 1) * (L + 1) : ℕ) : ℤ)
      < 2 * (m : ℤ) * (((layTot K L m n 3 1 1 0 q : ℕ) : ℤ)
          + ((layTot K L m n 3 1 1 1 q : ℕ) : ℤ)) := by linarith
  have hfin := lt_of_mul_lt_mul_left hlt (le_of_lt h2m)
  exact_mod_cast hfin

/-- Peilin's `D_*(ℓ) = 2 m (2ℓ - 2 - m) - ℓ(ℓ+1)`, the coefficient of `k`, in our `L = ℓ - 1`
coordinate and with `M` for the block size. -/
def Dstar (L M : ℕ) : ℤ := 2 * (M : ℤ) * (2 * (L : ℤ) - (M : ℤ)) - ((L : ℤ) + 1) * ((L : ℤ) + 2)

/-- Peilin's `F(ℓ) = 2 m (2ℓ - 4 - m) - 6 m (4t-1) - (ℓ+2)(ℓ+1)`, same coordinates. -/
def Fstar (L M t : ℕ) : ℤ :=
  2 * (M : ℤ) * (2 * (L : ℤ) - 2 - (M : ℤ)) - 6 * (M : ℤ) * (4 * (t : ℤ) - 1)
    - ((L : ℤ) + 3) * ((L : ℤ) + 2)

/-- **The window form of the uniform bound.**  Using the admissibility constraint
`(k-1) q ≤ ℓ p` (here `K m ≤ (L+1) n`) and `M ≤ ℓ - 2`, the single cubic-shape inequality
`ℓ F(ℓ) + (k - ℓ - 1) D_*(ℓ) > 0` already forces a class to overflow.  Both `D_*` and `F` are
concave quadratics in `ℓ`, so positivity on an interval follows from its two endpoints. -/
theorem exists_row_overflow_window {K L m n q M t : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (ht : 1 ≤ t) (hM : M ≤ 20 * t) (hML : M ≤ L) (hMl : (M : ℤ) ≤ (L : ℤ) - 1)
    (hpq : (K : ℤ) * (m : ℤ) ≤ ((L : ℤ) + 1) * (n : ℤ))
    (hDF : 0 < ((L : ℤ) + 1) * Fstar L M t + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  refine exists_row_overflow_uniform hm hq hM hML ?_
  have hc : ((4 * t - 1 : ℕ) : ℤ) = 4 * (t : ℤ) - 1 := by omega
  have hcast : (((K + 1) * (L + 1) : ℕ) : ℤ) = ((K : ℤ) + 1) * ((L : ℤ) + 1) := by
    push_cast; ring
  rw [hc, hcast]
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hEpos : (0 : ℤ)
      < 2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
        - 6 * (m : ℤ) * (4 * (t : ℤ) - 1) * (M : ℤ)
        - (m : ℤ) * (((K : ℤ) + 1) * ((L : ℤ) + 1)) := by
    have hdiff : ((L : ℤ) + 1)
        * (2 * (M : ℤ) * ((m : ℤ) * ((K : ℤ) - 2) + (n : ℤ) * ((L : ℤ) - 1 - (M : ℤ)))
            - 6 * (m : ℤ) * (4 * (t : ℤ) - 1) * (M : ℤ)
            - (m : ℤ) * (((K : ℤ) + 1) * ((L : ℤ) + 1)))
        - (m : ℤ) * (((L : ℤ) + 1) * Fstar L M t + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M)
        = 2 * (M : ℤ) * ((L : ℤ) - 1 - (M : ℤ)) * (((L : ℤ) + 1) * (n : ℤ) - (K : ℤ) * (m : ℤ))
          + (m : ℤ) * ((L : ℤ) + 1) * ((K : ℤ) + (L : ℤ) + 3) := by
      simp only [Dstar, Fstar]; ring
    have h1 : (0 : ℤ)
        ≤ 2 * (M : ℤ) * ((L : ℤ) - 1 - (M : ℤ))
            * (((L : ℤ) + 1) * (n : ℤ) - (K : ℤ) * (m : ℤ)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have h2 : (0 : ℤ) ≤ (m : ℤ) * ((L : ℤ) + 1) * ((K : ℤ) + (L : ℤ) + 3) := by positivity
    have h3 : (0 : ℤ) < (m : ℤ) * (((L : ℤ) + 1) * Fstar L M t
        + ((K : ℤ) - (L : ℤ) - 1) * Dstar L M) := mul_pos hmz hDF
    by_contra hcon
    push_neg at hcon
    nlinarith [hdiff, h1, h2, h3, hcon, (by positivity : (0 : ℤ) ≤ (L : ℤ) + 1)]
  linarith

/-- The two-endpoint interpolation identity for a concave quadratic: if `G(a) > 0` and `G(b) > 0`
then `G(L) > 0` for every `a ≤ L ≤ b`, because the correction term is a product of three
nonnegative factors. -/
lemma concave_interp (a b Lx α β : ℤ) :
    (b - a) * (-(Lx ^ 2) + α * Lx + β)
      = (b - Lx) * (-(a ^ 2) + α * a + β) + (Lx - a) * (-(b ^ 2) + α * b + β)
        + (b - a) * (Lx - a) * (b - Lx) := by
  ring

lemma pos_of_endpoints {a b Lx α β : ℤ} (hab : a < b) (ha : a ≤ Lx) (hb : Lx ≤ b)
    (hGa : 0 < -(a ^ 2) + α * a + β) (hGb : 0 < -(b ^ 2) + α * b + β) :
    0 < -(Lx ^ 2) + α * Lx + β := by
  have h := concave_interp a b Lx α β
  have h1 : (0 : ℤ) ≤ (b - Lx) * (-(a ^ 2) + α * a + β) :=
    mul_nonneg (by linarith) (le_of_lt hGa)
  have h2 : (0 : ℤ) ≤ (Lx - a) * (-(b ^ 2) + α * b + β) :=
    mul_nonneg (by linarith) (le_of_lt hGb)
  have h3 : (0 : ℤ) ≤ (b - a) * (Lx - a) * (b - Lx) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rcases eq_or_lt_of_le ha with he | hlt
  · rw [← he]; exact hGa
  · have h4 : (0 : ℤ) < (b - Lx) * (-(a ^ 2) + α * a + β)
        + (Lx - a) * (-(b ^ 2) + α * b + β) := by
      have : (0 : ℤ) < (Lx - a) * (-(b ^ 2) + α * b + β) :=
        mul_pos (by linarith) hGb
      linarith
    nlinarith [h, h4, h3, hab]

lemma dstar_eq (L M : ℕ) :
    Dstar L M = -((L : ℤ) ^ 2) + (4 * (M : ℤ) - 3) * (L : ℤ) + (-(2 * (M : ℤ) ^ 2) - 2) := by
  simp only [Dstar]; ring

lemma fstar_eq (L M t : ℕ) :
    Fstar L M t = -((L : ℤ) ^ 2) + (4 * (M : ℤ) - 5) * (L : ℤ)
      + (2 * (M : ℤ) - 2 * (M : ℤ) ^ 2 - 24 * (M : ℤ) * (t : ℤ) - 6) := by
  simp only [Fstar]; ring

lemma dstar_pos_of_endpoints {L M a b : ℕ} (hab : a < b) (ha : a ≤ L) (hb : L ≤ b)
    (hGa : 0 < Dstar a M) (hGb : 0 < Dstar b M) : 0 < Dstar L M := by
  rw [dstar_eq L M]
  rw [dstar_eq a M] at hGa
  rw [dstar_eq b M] at hGb
  exact pos_of_endpoints (by exact_mod_cast hab) (by exact_mod_cast ha)
    (by exact_mod_cast hb) hGa hGb

lemma fstar_pos_of_endpoints {L M t a b : ℕ} (hab : a < b) (ha : a ≤ L) (hb : L ≤ b)
    (hGa : 0 < Fstar a M t) (hGb : 0 < Fstar b M t) : 0 < Fstar L M t := by
  rw [fstar_eq L M t]
  rw [fstar_eq a M t] at hGa
  rw [fstar_eq b M t] at hGb
  exact pos_of_endpoints (by exact_mod_cast hab) (by exact_mod_cast ha)
    (by exact_mod_cast hb) hGa hGb

/-- **Lemma 7 of the §4.2 write-up, in Lean.**  For every admissible slope with `q ≥ 10` and
`26 ≤ ℓ ≤ 232 < k` (here `25 ≤ L ≤ 231 < K`) some class overflows.  The four blocks of `ℓ` use
`M = 20, 40, 60, 100` (so `t = 1, 2, 3, 5`); on each block `D_*` and `F` are positive because
they are concave quadratics positive at both endpoints.  Unlike the write-up there is no upper
bound on `k`: `D_* > 0` means larger `k` only helps. -/
theorem exists_row_overflow_large {K L m n q : ℕ} (hm : 0 < m) (hq : 10 ≤ q)
    (hL : 25 ≤ L) (hL' : L ≤ 231) (hK : L < K)
    (hpq : (K : ℤ) * (m : ℤ) ≤ ((L : ℤ) + 1) * (n : ℤ)) :
    ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
  have hKL : (0 : ℤ) ≤ (K : ℤ) - (L : ℤ) - 1 := by
    have : (L : ℤ) < (K : ℤ) := by exact_mod_cast hK
    linarith
  have hL1 : (0 : ℤ) < (L : ℤ) + 1 := by positivity
  have main : ∀ M t a b : ℕ, 1 ≤ t → M ≤ 20 * t → a < b → a ≤ L → L ≤ b →
      (M : ℤ) ≤ (a : ℤ) - 1 → 0 < Dstar a M → 0 < Dstar b M → 0 < Fstar a M t →
      0 < Fstar b M t → ∃ u v, Erows K L u v 3 1 1 < scount K L m n 3 1 1 u v q := by
    intro M t a b ht hM hab ha hb hMa hDa hDb hFa hFb
    have hD : 0 < Dstar L M := dstar_pos_of_endpoints hab ha hb hDa hDb
    have hF : 0 < Fstar L M t := fstar_pos_of_endpoints hab ha hb hFa hFb
    have haL : (a : ℤ) ≤ (L : ℤ) := by exact_mod_cast ha
    have hMl : (M : ℤ) ≤ (L : ℤ) - 1 := by linarith
    have hML : M ≤ L := by
      have : (M : ℤ) ≤ (L : ℤ) := by linarith
      exact_mod_cast this
    refine exists_row_overflow_window hm hq ht hM hML hMl hpq ?_
    have h1 : 0 < ((L : ℤ) + 1) * Fstar L M t := mul_pos hL1 hF
    have h2 : (0 : ℤ) ≤ ((K : ℤ) - (L : ℤ) - 1) * Dstar L M := mul_nonneg hKL (le_of_lt hD)
    linarith
  rcases Nat.lt_or_ge L 49 with h1 | h1
  · exact main 20 1 25 48 (by norm_num) (by norm_num) (by norm_num) hL (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  rcases Nat.lt_or_ge L 100 with h2 | h2
  · exact main 40 2 49 99 (by norm_num) (by norm_num) (by norm_num) h1 (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  rcases Nat.lt_or_ge L 150 with h3 | h3
  · exact main 60 3 100 149 (by norm_num) (by norm_num) (by norm_num) h2 (by omega)
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])
  · exact main 100 5 150 231 (by norm_num) (by norm_num) (by norm_num) h3 hL'
      (by norm_num) (by norm_num [Dstar]) (by norm_num [Dstar]) (by norm_num [Fstar])
      (by norm_num [Fstar])

end JSP773.DSec1
