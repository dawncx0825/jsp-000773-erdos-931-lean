import JSP773.DistinctBound

/-!
# Counting marked preimages in the two-pole (Laurent) situation

For `f = F / X ^ m` with `F.natDegree = 2 * m`, `F 0 ≠ 0` and `m ≥ 1`, the map `f : ℙ¹ → ℙ¹` has
degree `2 m` and two poles, at `0` and at `∞`, each of local degree `m`.  This file is the
`Strict`/`Fibre` counting of §2's `lem:count`, carried over from one pole to two.

Three things replace their one-pole counterparts.

* The level set `f = -c` is cut out by `levL F m c = F + c X ^ m`, a polynomial of degree `2 m`
  whose value at `0` is `F 0 ≠ 0`, so `0` is never a marked point.
* The critical points away from the two poles are the zeros of the *Wronskian numerator*
  `wronL F m = X F' - m F`, which has degree `2 m` as well.  It does not depend on the level `c`:
  that is the content of `X · (levL F m c)' = wronL F m + m · levL F m c`, so all the ramification
  of every level lives in one polynomial, exactly as `f'` carries it in the one-pole case.
* Riemann--Hurwitz therefore allows `2 m` of ramification away from the poles, not `2 m - 1`:
  a pole of order `m` eats `m - 1`, and there are two of them.

The outcome, `lower_boundL`, is `(k - 1) * (2 * m) ≤ ℓ * (2 * n) + 1`, hence `(k-1) m ≤ ℓ n`
once both sides are halved -- the type `(L)` half of `lem:count`'s lower bound.
-/

noncomputable section


namespace JSP773.LCount

open Polynomial Finset JSP773.Fibre

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- The numerator of the level set `F / X ^ m = -c`. -/
def levL (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : 𝕜[X] := F + C c * X ^ m

/-- The Wronskian numerator of `F / X ^ m`: its zeros are the critical points in `𝕜ˣ`. -/
def wronL (F : 𝕜[X]) (m : ℕ) : 𝕜[X] := X * derivative F - C (m : 𝕜) * F

/-- **All levels ramify in the same polynomial.**  This is what makes the one-pole count work
again: the level `c` enters only through a multiple of `levL F m c` itself. -/
lemma wronL_identity (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    X * derivative (levL F m c) = wronL F m + C (m : 𝕜) * levL F m c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hX : (X : 𝕜[X]) * X ^ m' = X ^ (m' + 1) := by rw [← pow_succ']
  simp only [levL, wronL, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
    zero_mul, zero_add, Nat.add_sub_cancel, mul_add]
  rw [show (X : 𝕜[X]) * (C c * (C ((m' + 1 : ℕ) : 𝕜) * X ^ m')) =
      C ((m' + 1 : ℕ) : 𝕜) * (C c * (X * X ^ m')) by ring, hX]
  ring

lemma levL_eval_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (c : 𝕜) :
    (levL F m c).eval 0 = F.eval 0 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [levL]

lemma levL_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    (levL F m c).natDegree = 2 * m := by
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hF; omega
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [levL, C_0, zero_mul, add_zero]
    exact hF
  · simp only [levL]
    rw [natDegree_add_eq_left_of_natDegree_lt, hF]
    rw [hF, natDegree_C_mul_X_pow m c hc]
    omega

lemma levL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (c : 𝕜) :
    levL F m c ≠ 0 := by
  intro h
  have := levL_natDegree hm hF c
  rw [h, natDegree_zero] at this
  omega

/-- The Wronskian numerator has degree `2 m` too: its leading coefficient is `m · lc F`. -/
lemma wronL_natDegree {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    (wronL F m).natDegree = 2 * m := by
  have hF0 : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hF; omega
  have hlc : F.coeff (2 * m) ≠ 0 := by
    rw [← hF]; exact leadingCoeff_ne_zero.mpr hF0
  have hcoe : (wronL F m).coeff (2 * m) = (m : 𝕜) * F.coeff (2 * m) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [wronL, coeff_sub, coeff_C_mul]
    rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by ring, coeff_X_mul, coeff_derivative]
    push_cast
    ring
  have hne : (wronL F m).coeff (2 * m) ≠ 0 := by
    rw [hcoe]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlc
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_X]
    have := natDegree_derivative_le F
    omega
  · refine (natDegree_C_mul_le _ _).trans ?_
    omega

lemma wronL_ne_zero {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) :
    wronL F m ≠ 0 := by
  intro h
  have := wronL_natDegree hm hF
  rw [h, natDegree_zero] at this
  omega

/-- Distinct marked points over the level `-c`. -/
def ptsL (F : 𝕜[X]) (m : ℕ) (c : 𝕜) : Finset 𝕜 := (levL F m c).roots.toFinset

lemma mem_ptsL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {c t : 𝕜} :
    t ∈ ptsL F m c ↔ (levL F m c).eval t = 0 := by
  simp [ptsL, Multiset.mem_toFinset, mem_roots (levL_ne_zero hm hF c), IsRoot]

lemma ne_zero_of_mem_ptsL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {c t : 𝕜} (ht : t ∈ ptsL F m c) : t ≠ 0 := by
  rintro rfl
  rw [mem_ptsL hm hF, levL_eval_zero hm] at ht
  exact hF0 ht

lemma isCoprime_X_sub_C_X {t : 𝕜} (ht : t ≠ 0) : IsCoprime (X - C t) (X : 𝕜[X]) := by
  refine ⟨- C t⁻¹, C t⁻¹, ?_⟩
  have h : (C t⁻¹ * C t : 𝕜[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ ht, C_1]
  linear_combination h

/-- **The multiplicity transfer.**  A marked point of local degree `e` is a zero of the Wronskian
numerator of order exactly `e - 1`, just as in the one-pole case it is a zero of `f'`. -/
lemma wronL_rootMultiplicity {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {c t : 𝕜} (ht : t ∈ ptsL F m c) :
    (wronL F m).rootMultiplicity t + 1 = (levL F m c).rootMultiplicity t := by
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 ht
  have hPne : levL F m c ≠ 0 := levL_ne_zero hm hF c
  have hroot : (levL F m c).IsRoot t := (mem_ptsL hm hF).1 ht
  have he1 : 1 ≤ (levL F m c).rootMultiplicity t := (rootMultiplicity_pos hPne).mpr hroot
  have hder : (derivative (levL F m c)).rootMultiplicity t =
      (levL F m c).rootMultiplicity t - 1 := derivative_rootMultiplicity_of_root hroot
  have hdne : derivative (levL F m c) ≠ 0 := by
    intro h
    have h0 := natDegree_eq_zero_of_derivative_eq_zero h
    rw [levL_natDegree hm hF] at h0
    omega
  have hWne : wronL F m ≠ 0 := wronL_ne_zero hm hF
  have hid : (X : 𝕜[X]) * derivative (levL F m c) = wronL F m + C (m : 𝕜) * levL F m c :=
    wronL_identity F hm c
  have hW : wronL F m = X * derivative (levL F m c) - C (m : 𝕜) * levL F m c := by
    rw [hid]; ring
  -- `(X - t) ^ (e - 1)` divides the Wronskian numerator
  have hlow : (levL F m c).rootMultiplicity t - 1 ≤ (wronL F m).rootMultiplicity t := by
    rw [le_rootMultiplicity_iff hWne, hW]
    refine dvd_sub ?_ ?_
    · refine dvd_mul_of_dvd_right ?_ _
      rw [← hder]
      exact pow_rootMultiplicity_dvd _ _
    · refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) (pow_rootMultiplicity_dvd _ _)
  -- but `(X - t) ^ e` does not
  have hhigh : ¬ (levL F m c).rootMultiplicity t ≤ (wronL F m).rootMultiplicity t := by
    rw [le_rootMultiplicity_iff hWne]
    intro hdvd
    have h1 : (X - C t) ^ (levL F m c).rootMultiplicity t ∣
        (X : 𝕜[X]) * derivative (levL F m c) := by
      rw [hid]
      exact dvd_add hdvd (dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd _ _) _)
    have h2 : (X - C t) ^ (levL F m c).rootMultiplicity t ∣ derivative (levL F m c) :=
      ((isCoprime_X_sub_C_X ht0).pow_left).dvd_of_dvd_mul_left h1
    rw [← le_rootMultiplicity_iff hdne, hder] at h2
    omega
  omega

/-- The level count: `2 m` points over each level, counted with ramification. -/
lemma level_countL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (c : 𝕜) :
    2 * m = (ptsL F m c).card + ∑ t ∈ ptsL F m c, (wronL F m).rootMultiplicity t := by
  have hPne : levL F m c ≠ 0 := levL_ne_zero hm hF c
  have hcard : Multiset.card (levL F m c).roots = 2 * m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, levL_natDegree hm hF]
  rw [← hcard, ptsL, ← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t htm => ?_
  have ht : t ∈ ptsL F m c := by simpa [ptsL] using htm
  rw [count_roots, add_comm 1 _, wronL_rootMultiplicity hm hF hF0 ht]

/-- Different levels are hit at different points. -/
lemma ptsL_disjoint (F : 𝕜[X]) {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (S : Finset 𝕜) :
    (S : Set 𝕜).PairwiseDisjoint (ptsL F m) := by
  intro v _ w _ hvw
  refine Finset.disjoint_left.mpr fun t h1 h2 => hvw ?_
  have ht0 : t ≠ 0 := ne_zero_of_mem_ptsL hm hF hF0 h1
  rw [mem_ptsL hm hF] at h1 h2
  have e1 : F.eval t + v * t ^ m = 0 := by simpa [levL] using h1
  have e2 : F.eval t + w * t ^ m = 0 := by simpa [levL] using h2
  have hvw' : v * t ^ m = w * t ^ m := by linear_combination e1 - e2
  exact mul_right_cancel₀ (pow_ne_zero m ht0) hvw'

/-! ### Marked points and the lower degree bound -/

/-- The levels `1, …, k` of the grid, as a finset of the field.  The two-pole grid is indexed by
`Finset.Icc 1 k`, matching `TwoPoleData.matching`, not by `range k`. -/
def levsL (k : ℕ) : Finset 𝕜 := (Icc 1 k).image fun i : ℕ => (i : 𝕜)

lemma levsL_card (k : ℕ) : (levsL (𝕜 := 𝕜) k).card = k := by
  rw [levsL, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega

/-- The marked points of `F / X ^ m` for the grid `1, …, k`. -/
def marksL (F : 𝕜[X]) (m k : ℕ) : Finset 𝕜 := (levsL k).biUnion (ptsL F m)

lemma mem_marksL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∃ i ∈ Icc 1 k, F.eval t + (i : 𝕜) * t ^ m = 0 := by
  simp only [marksL, mem_biUnion, levsL, mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩
    rw [mem_ptsL hm hF] at ht
    exact ⟨i, hi, by simpa [levL] using ht⟩
  · rintro ⟨i, hi, ht⟩
    refine ⟨(i : 𝕜), ⟨i, hi, rfl⟩, (mem_ptsL hm hF).2 ?_⟩
    simpa [levL] using ht

/-- Membership in the marked set, in the product form used by `TwoPoleData.matching`. -/
lemma mem_marksL_prod {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) {k : ℕ} {t : 𝕜} :
    t ∈ marksL F m k ↔ ∏ i ∈ Icc 1 k, (F.eval t + (i : 𝕜) * t ^ m) = 0 := by
  rw [mem_marksL hm hF, prod_eq_zero_iff]

lemma ne_zero_of_mem_marksL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) {k : ℕ} {t : 𝕜} (ht : t ∈ marksL F m k) : t ≠ 0 := by
  obtain ⟨_, _, ht'⟩ := mem_biUnion.1 ht
  exact ne_zero_of_mem_ptsL hm hF hF0 ht'

/-- **The counting identity** `k · 2m = #marks + Σ_{marks} ord (X F' - m F)`.  This is `lem:count`'s
left-hand side for type `(L)`; the one-pole statement is `Strict.marks_count`. -/
theorem marksL_count {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m)
    (hF0 : F.eval 0 ≠ 0) (k : ℕ) :
    k * (2 * m) =
      (marksL F m k).card + ∑ t ∈ marksL F m k, (wronL F m).rootMultiplicity t := by
  have hd := ptsL_disjoint F hm hF hF0 (levsL k)
  rw [marksL, card_biUnion hd, sum_biUnion hd, ← sum_add_distrib]
  calc k * (2 * m) = (levsL (𝕜 := 𝕜) k).card * (2 * m) := by rw [levsL_card]
    _ = ∑ _v ∈ levsL (𝕜 := 𝕜) k, 2 * m := by rw [card_eq_sum_ones, sum_mul, one_mul]
    _ = _ := sum_congr rfl fun v _ => level_countL hm hF hF0 v

/-- **The ramification bound** `Σ_T ord (X F' - m F) ≤ 2m`.  Two poles of order `m` eat
`2 (m - 1)` of the `4m - 2` ramification Riemann--Hurwitz allows, leaving `2m`; in the one-pole
case (`Strict.sum_ord_le`) the single pole leaves only `deg f - 1`. -/
lemma sum_ord_leL {F : 𝕜[X]} {m : ℕ} (hm : 1 ≤ m) (hF : F.natDegree = 2 * m) (T : Finset 𝕜) :
    ∑ t ∈ T, (wronL F m).rootMultiplicity t ≤ 2 * m := by
  calc _ = ∑ t ∈ T, (wronL F m).roots.count t :=
        sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card (wronL F m).roots := sum_count_le _ _
    _ ≤ (wronL F m).natDegree := card_roots' _
    _ = 2 * m := wronL_natDegree hm hF

/-- **The lower degree bound for type `(L)`**: `(k - 1) m ≤ ℓ n`, the Laurent half of the
`Am ≤ ℓn` that `lem:count` leaves unformalized.  The hypothesis is the one-pole one: the two
marked sets differ in at most one point. -/
theorem lower_boundL {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hsym : ((marksL F m k \ marksL G n ℓ) ∪ (marksL G n ℓ \ marksL F m k)).card ≤ 1) :
    (k - 1) * m ≤ ℓ * n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSf := sum_ord_leL hm hF (marksL F m k)
  -- `|A| ≤ |B| + 1`
  have hAB : (marksL F m k \ marksL G n ℓ).card + (marksL F m k ∩ marksL G n ℓ).card =
      (marksL F m k).card := card_sdiff_add_card_inter _ _
  have hd1 : (marksL F m k \ marksL G n ℓ).card ≤ 1 := by
    refine le_trans (card_le_card ?_) hsym
    exact subset_union_left
  have hle : (marksL F m k ∩ marksL G n ℓ).card ≤ (marksL G n ℓ).card :=
    card_le_card inter_subset_right
  -- `k · 2m = |A| + S ≤ |A| + 2m`, so `(k-1) · 2m ≤ |A| ≤ |B| + 1 ≤ ℓ · 2n + 1`
  have hmul : (k - 1) * (2 * m) + 2 * m = k * (2 * m) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Nat.succ_mul]
  have hhalf : 2 * ((k - 1) * m) ≤ 2 * (ℓ * n) + 1 := by
    have e1 : (k - 1) * (2 * m) = 2 * ((k - 1) * m) := by ring
    have e2 : ℓ * (2 * n) = 2 * (ℓ * n) := by ring
    rw [e1] at hmul
    rw [e2] at hg1
    omega
  omega

/-- The same bound in the shape `A m ≤ ℓ n` with `A + 1 = k`, matching `DGen31`'s conventions. -/
theorem lower_boundL' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Ag : ℕ} (hAg : Ag + 1 = k)
    (hsym : ((marksL F m k \ marksL G n ℓ) ∪ (marksL G n ℓ \ marksL F m k)).card ≤ 1) :
    Ag * m ≤ ℓ * n := by
  have := lower_boundL hm hn hF hG hF0 hG0 hsym
  rwa [show k - 1 = Ag by omega] at this

/-! ### The hypothesis as `TwoPoleData` states it -/

/-- Exact matching of the marked preimages in `𝕜 ^×` — `TwoPoleData.matching` — identifies the two
marked sets outright.  Note that `0` lies in neither, because `F 0 ≠ 0` and `G 0 ≠ 0`. -/
theorem marksL_eq_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    marksL F m k = marksL G n ℓ := by
  ext t
  constructor
  · intro ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_marksL hm hF hF0 ht
    exact (mem_marksL_prod hn hG).2
      ((hmatch t ht0).1 ((mem_marksL_prod hm hF).1 ht))
  · intro ht
    have ht0 : t ≠ 0 := ne_zero_of_mem_marksL hn hG hG0 ht
    exact (mem_marksL_prod hm hF).2
      ((hmatch t ht0).2 ((mem_marksL_prod hn hG).1 ht))

/-- **`lem:count`'s lower bound for type `(L)`, from the hypothesis as `TwoPoleData` states it.**
`(k - 1) m ≤ ℓ n`; with `A + 1 = k` this is the manuscript's `A m ≤ ℓ n`. -/
theorem lower_bound_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (k - 1) * m ≤ ℓ * n := by
  refine lower_boundL hm hn hF hG hF0 hG0 ?_
  rw [marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch]
  simp

/-- The same, in the `A + 1 = k` shape. -/
theorem lower_bound_of_matching' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Ag : ℕ} (hAg : Ag + 1 = k)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    Ag * m ≤ ℓ * n := by
  have := lower_bound_of_matching hm hn hF hG hF0 hG0 hmatch
  rwa [show k - 1 = Ag by omega] at this

/-! ### The non-strict upper bound

The same two counting facts give the other inequality.  With `A = B` (exact matching),

* `|A| = k·2m - S_f ≤ k·2m`, since `S_f ≥ 0`;
* `|B| = ℓ·2n - S_g ≥ (ℓ-1)·2n`, since `S_g ≤ 2n` (`sum_ord_leL`),

so `(ℓ-1)·2n ≤ k·2m`.  This is `lem:upper`'s non-strict half, `Bn ≤ km` with `B + 1 = ℓ`; the
strict form `Bn < km` needs the extremal configuration to be ruled out as well.  -/

/-- **The non-strict upper degree bound for type `(L)`**: `(ℓ - 1) n ≤ k m`. -/
theorem upper_boundL {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (heq : marksL F m k = marksL G n ℓ) :
    (ℓ - 1) * n ≤ k * m := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hl
  · simp
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSg := sum_ord_leL hn hG (marksL G n ℓ)
  rw [heq] at hf1
  have hmul : (ℓ - 1) * (2 * n) + 2 * n = ℓ * (2 * n) := by
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    simp [Nat.succ_mul]
  have e1 : (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
  have e2 : k * (2 * m) = 2 * (k * m) := by ring
  rw [e1] at hmul
  rw [e2] at hf1
  omega

/-- The non-strict upper bound from the hypothesis as `TwoPoleData` states it. -/
theorem upper_bound_of_matching {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ}
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    (ℓ - 1) * n ≤ k * m :=
  upper_boundL hm hn hF hG hF0 hG0 (marksL_eq_of_matching hm hn hF hG hF0 hG0 hmatch)

/-- The same, in the `B + 1 = ℓ` shape: `B n ≤ k m`. -/
theorem upper_bound_of_matching' {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ Bg : ℕ} (hBg : Bg + 1 = ℓ)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 →
      ((∏ i ∈ Icc 1 k, (F.eval τ + (i : 𝕜) * τ ^ m)) = 0 ↔
        (∏ j ∈ Icc 1 ℓ, (G.eval τ + (j : 𝕜) * τ ^ n)) = 0)) :
    Bg * n ≤ k * m := by
  have := upper_bound_of_matching hm hn hF hG hF0 hG0 hmatch
  rwa [show ℓ - 1 = Bg by omega] at this

/-- **The equality case is extremal.**  If `(ℓ - 1) n = k m`, then `F` has no ramification at all
at its marked points, every off-pole critical point of `G` is marked, and the marked set has
exactly `k · 2m` points.  Ruling this configuration out is what turns `Bn ≤ km` into `Bn < km`.
(Everything is stated over `marksL F m k`; `heq` moves it to `marksL G n ℓ`.) -/
theorem extremalL_of_eq {F G : 𝕜[X]} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2 * m) (hG : G.natDegree = 2 * n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0) {k ℓ : ℕ} (hl : 1 ≤ ℓ)
    (heq : marksL F m k = marksL G n ℓ) (hdeg : (ℓ - 1) * n = k * m) :
    (∀ t ∈ marksL F m k, (wronL F m).rootMultiplicity t = 0) ∧
      (∑ t ∈ marksL F m k, (wronL G n).rootMultiplicity t) = 2 * n ∧
      (marksL F m k).card = k * (2 * m) := by
  have hf1 := marksL_count hm hF hF0 k
  have hg1 := marksL_count hn hG hG0 ℓ
  have hSg := sum_ord_leL hn hG (marksL G n ℓ)
  rw [← heq] at hg1 hSg
  have hmul : (ℓ - 1) * (2 * n) + 2 * n = ℓ * (2 * n) := by
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
    simp [Nat.succ_mul]
  have hdeg' : (ℓ - 1) * (2 * n) = k * (2 * m) := by
    have h2 : 2 * ((ℓ - 1) * n) = 2 * (k * m) := by rw [hdeg]
    calc (ℓ - 1) * (2 * n) = 2 * ((ℓ - 1) * n) := by ring
      _ = 2 * (k * m) := h2
      _ = k * (2 * m) := by ring
  have hzero : (∑ t ∈ marksL F m k, (wronL F m).rootMultiplicity t) = 0 := by omega
  exact ⟨fun t ht => (sum_eq_zero_iff.mp hzero) t ht, by omega, by omega⟩

end JSP773.LCount
