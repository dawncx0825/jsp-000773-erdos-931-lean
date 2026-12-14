/-
Power separation §2, the case of grids of length three (Peilin's weights table).
-/
import JSP773.PowerSep

namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

open Classical in
/-- A rational preimage, when one exists. -/
noncomputable def rat (z : k) : ℚ := if h : ∃ q : ℚ, (q : k) = z then h.choose else 0

lemma rat_cast {z : k} (h : ∃ q : ℚ, (q : k) = z) : ((rat z : ℚ) : k) = z := by
  unfold rat; rw [dif_pos h]; exact h.choose_spec

lemma rat_of (q : ℚ) : rat ((q : ℚ) : k) = q :=
  Rat.cast_injective (α := k) (rat_cast ⟨q, rfl⟩)

lemma rat_nat (n : ℕ) : rat ((n : ℕ) : k) = n := by
  have := rat_of (k := k) (n : ℚ); push_cast at this; exact this

lemma msum_cast (s : Multiset k) (φ : k → k) (w : k → ℚ) (h : ∀ t ∈ s, φ t = (w t : k)) :
    (s.map φ).sum = (((s.map w).sum : ℚ) : k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Rat.cast_add]
    rw [h a (Multiset.mem_cons_self _ _), ih fun t ht => h t (Multiset.mem_cons_of_mem ht)]

lemma finset_le_msum (s : Multiset k) (w : k → ℚ) (hw : ∀ t ∈ s, 0 ≤ w t) :
    ∑ t ∈ s.toFinset, w t ≤ (s.map w).sum := by
  rw [Finset.sum_multiset_map_count]
  apply Finset.sum_le_sum
  intro t ht
  have hm := Multiset.mem_toFinset.mp ht
  have hc : (1 : ℚ) ≤ s.count t := by exact_mod_cast Multiset.one_le_count_iff_mem.mpr hm
  rw [nsmul_eq_mul]
  nlinarith [hw t hm]

/-! The weights. -/
def pA (x : ℚ) : ℚ := if x = 0 then 2 else if x = 1 then -4 else 2
def pB (x : ℚ) : ℚ := if x = 0 then 8 else if x = 1 then 17 else -25
def pC (x : ℚ) : ℚ := if x = 0 then 8 else if x = 1 then 0 else 50
def qA (y : ℚ) : ℚ := if y = 0 then -9 else if y = 1 then 18 else -9
def qB (y : ℚ) : ℚ := if y = 0 then 36 else if y = 1 then -54 else 18
def qC (y : ℚ) : ℚ := if y = 0 then 0 else if y = 1 then 36 else 0
def pw (x y : ℚ) : ℚ := pA x * y ^ 2 + pB x * y + pC x
def qw (y x : ℚ) : ℚ := qA y * x ^ 2 + qB y * x + qC y

lemma table (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    27 ≤ pw i j + qw j i + (if (i : ℚ) = j then 19 else 0) := by
  interval_cases i <;> interval_cases j <;> norm_num [pw, qw, pA, pB, pC, qA, qB, qC]

lemma pw_nonneg (i j : ℕ) (hi : i < 3) (hj : j < 3) : 0 ≤ pw i j := by
  interval_cases i <;> interval_cases j <;> norm_num [pw, pA, pB, pC]

lemma qw_nonneg (j i : ℕ) (hj : j < 3) (hi : i < 3) : 0 ≤ qw j i := by
  interval_cases i <;> interval_cases j <;> norm_num [qw, qA, qB, qC]

lemma pw_zero (y : ℚ) : 0 ≤ pw 0 y := by
  simp only [pw, pA, pB, pC, if_true]; nlinarith [sq_nonneg (y + 2)]

/-- The weight polynomial `P_i(g)`. -/
noncomputable def PP (g : k[X]) (i : ℕ) : k[X] :=
  C ((pA i : ℚ) : k) * g ^ 2 + C ((pB i : ℚ) : k) * g + C ((pC i : ℚ) : k)

/-- The weight polynomial `Q_j(f)`. -/
noncomputable def QQ (f : k[X]) (j : ℕ) : k[X] :=
  C ((qA j : ℚ) : k) * f ^ 2 + C ((qB j : ℚ) : k) * f + C ((qC j : ℚ) : k)

/-- Fibre sums of `g²` are quadratic with known top coefficient. -/
lemma fsum_sq {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∃ e₀ e₁ : k, ∀ x, fsum f (g ^ 2) x =
      e₀ + e₁ * x + f.natDegree * (g.leadingCoeff / f.leadingCoeff) ^ 2 * x ^ 2 := by
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf (g ^ 2)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hdeg; omega
  have h2 : (g ^ 2).natDegree / f.natDegree = 2 := by
    rw [natDegree_pow, hdeg, Nat.mul_div_cancel _ (by omega)]
  rw [h2] at hTd hTc
  have hc := hTc (by rw [natDegree_pow, hdeg]; exact dvd_mul_left _ _)
  refine ⟨T.coeff 0, T.coeff 1, fun x => ?_⟩
  rw [hTe, eval_eq_sum_range' (n := 3) (by omega)]
  simp only [sum_range_succ, sum_range_zero, hc, leadingCoeff_pow]
  ring

lemma sum_PP {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∑ i ∈ range 3, fsum f (PP g i) (i : k) =
      f.natDegree * (4 * (g.leadingCoeff / f.leadingCoeff) ^ 2
        - 33 * (g.leadingCoeff / f.leadingCoeff) + 58) := by
  obtain ⟨c₀, hc₀⟩ := fsum_affine hf hdeg
  obtain ⟨e₀, e₁, he⟩ := fsum_sq hf hdeg
  simp only [sum_range_succ, sum_range_zero, PP, fsum_add, fsum_C_mul, fsum_C hf, hc₀, he]
  norm_num [pA, pB, pC]
  ring

lemma sum_QQ {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∑ j ∈ range 3, fsum g (QQ f j) (j : k) =
      g.natDegree * (36 - 18 * (f.leadingCoeff / g.leadingCoeff)
        - 18 * (f.leadingCoeff / g.leadingCoeff) ^ 2) := by
  have hg : 1 ≤ g.natDegree := hdeg ▸ hf
  obtain ⟨c₀, hc₀⟩ := fsum_affine hg hdeg.symm
  obtain ⟨e₀, e₁, he⟩ := fsum_sq hg hdeg.symm
  simp only [sum_range_succ, sum_range_zero, QQ, fsum_add, fsum_C_mul, fsum_C hg, hc₀, he]
  norm_num [qA, qB, qC]
  ring

/-- The exceptional value over level `0` is rational. -/
lemma rat_at_t0 {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) {t₀ : k} (ht₀ : f.eval t₀ = 0)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) :
    ∃ r : ℚ, (r : k) = g.eval t₀ := by
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have hA : g.leadingCoeff / f.leadingCoeff = (q : k) := by rw [← hq]; field_simp
  obtain ⟨c₀, hc₀⟩ := fsum_affine hf hdeg
  have hm1 : Matched f g 3 (1 : k) := fun t ht => hfm t ⟨1, by norm_num, by simp [ht]⟩
    (by rintro rfl; rw [ht₀] at ht; exact zero_ne_one ht)
  obtain ⟨N₁, hN₁, -, -, -⟩ := matched_sum hf hm1
  set s := (f - C 0).roots with hs
  have hsplit := Multiset.filter_add_not (fun t => t = t₀) s
  have hrep : s.filter (fun t => t = t₀) = Multiset.replicate (s.count t₀) t₀ :=
    Multiset.filter_eq' s t₀
  obtain ⟨M, hM, -, -, -⟩ := grid_sum 3 (s.filter fun t => ¬ t = t₀) g.eval (fun t ht => by
    rw [Multiset.mem_filter] at ht
    exact hfm t ⟨0, by norm_num, by simpa using eval_of_mem_roots hf ht.1⟩ ht.2)
  have hmem : t₀ ∈ s := by
    have hf0 : f - C 0 ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
    rw [hs, mem_roots hf0]; simp [IsRoot, ht₀]
  have hμ : 1 ≤ s.count t₀ := Multiset.one_le_count_iff_mem.mpr hmem
  have h0 : fsum f g 0 = (s.count t₀ : k) * g.eval t₀ + M := by
    unfold fsum
    rw [← hs, ← hsplit, Multiset.map_add, Multiset.sum_add, hrep, hM]
    simp
  have h1 := hc₀ 1
  have h0' := hc₀ 0
  rw [hN₁, hA] at h1
  rw [hA, h0] at h0'
  refine ⟨((N₁ : ℚ) - f.natDegree * q - M) / s.count t₀, ?_⟩
  have hμk : (s.count t₀ : k) ≠ 0 := by exact_mod_cast (show s.count t₀ ≠ 0 by omega)
  push_cast
  rw [div_eq_iff hμk]
  linear_combination h1 - h0'

/-- The final one-variable inequality: no ratio in the golden window survives. -/
lemma final_ineq {q u d : ℚ} (hq0 : 0 < q) (hq2 : q < 2) (hu : u * q = 1)
    (hgold : 1 + u + u ^ 2 < 2) (hd : 0 ≤ d)
    (h : 27 ≤ d * (4 * q ^ 2 - 33 * q + 59 - 18 * u - 18 * u ^ 2)) : False := by
  set E := 4 * q ^ 2 - 33 * q + 59 - 18 * u - 18 * u ^ 2 with hE
  have hEpos : 0 < E := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hd
    linarith
  have hq2pos : 0 < q ^ 2 := by positivity
  have e1 : q ^ 2 * (1 + u + u ^ 2) = q ^ 2 + q + 1 := by linear_combination (q + u * q + 1) * hu
  have hg : 0 < q ^ 2 - q - 1 := by
    have := mul_lt_mul_of_pos_left hgold hq2pos
    linarith
  have hq85 : 8 / 5 < q := by nlinarith
  have h4 : 4 * q ^ 2 - 29 * q + 34 < 0 := by nlinarith [mul_pos (sub_pos.mpr hq85) (sub_pos.mpr hq2)]
  have e2 : q ^ 2 * E = (q ^ 2 - q - 1) * (4 * q ^ 2 - 29 * q + 34) + (16 - 13 * q) := by
    rw [hE]; linear_combination (-18 * q - 18 * (u * q + 1)) * hu
  have hneg : q ^ 2 * E < 0 := by
    rw [e2]; nlinarith [mul_pos hg (neg_pos.mpr h4)]
  have := mul_pos hq2pos hEpos
  linarith

/-- **Length-three case** of power separation §2 (mismatch over `f`-level `0`). -/
theorem weights_L2 {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) {q : ℚ} (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : 0 < q)
    (hq2 : q < 2) (hgold : 1 + 1 / q + (1 / q) ^ 2 < 2)
    (hgm : ∀ t, inG 3 (g.eval t) → inG 3 (f.eval t)) {t₀ : k} (ht₀ : f.eval t₀ = 0)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) : False := by
  have hℓf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  set d := f.natDegree with hd
  have hg : 1 ≤ g.natDegree := hdeg ▸ hf
  have hA : g.leadingCoeff / f.leadingCoeff = (q : k) := by rw [← hq]; field_simp
  have hA' : f.leadingCoeff / g.leadingCoeff = ((1 / q : ℚ) : k) := inv_ratio hf hq hq0.ne'
  obtain ⟨y₀, hy₀⟩ := rat_at_t0 hf hdeg hq ht₀ hfm
  have hgrat : ∀ t, inG 3 (f.eval t) → ∃ r : ℚ, (r : k) = g.eval t := by
    intro t ht
    by_cases h : t = t₀
    · exact h ▸ ⟨y₀, hy₀⟩
    · obtain ⟨j, -, hj⟩ := hfm t ht h; exact ⟨j, by rw [hj]; simp⟩
  let wP : k → ℚ := fun t => pw (rat (f.eval t)) (rat (g.eval t))
  let wQ : k → ℚ := fun t => qw (rat (g.eval t)) (rat (f.eval t))
  set S : Finset k := (range 3).image (fun i : ℕ => (i : k)) with hS
  set Ω := S.biUnion (pts f) with hΩ
  set Cm := S.biUnion (pts g) with hCm
  have hScard : S.card = 3 := by
    rw [hS, card_image_of_injective _ Nat.cast_injective]; simp
  have hmemS : ∀ z, z ∈ S ↔ inG 3 z := by
    intro z; simp [hS, inG, eq_comm]
  have hmemΩ : ∀ t, t ∈ Ω ↔ inG 3 (f.eval t) := by
    intro t; simp only [hΩ, mem_biUnion, mem_pts hf]; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hmemS _).mp hv
    · intro h; exact ⟨_, (hmemS _).mpr h, rfl⟩
  have hmemC : ∀ t, t ∈ Cm ↔ inG 3 (g.eval t) := by
    intro t; simp only [hCm, mem_biUnion, mem_pts hg]; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hmemS _).mp hv
    · intro h; exact ⟨_, (hmemS _).mpr h, rfl⟩
  -- the `P` side
  have hPcast : ∀ i < 3, fsum f (PP g i) (i : k) =
      ((((f - C (i : k)).roots.map wP).sum : ℚ) : k) := by
    intro i hi
    unfold fsum
    apply msum_cast
    intro t ht
    have hft : f.eval t = (i : k) := eval_of_mem_roots hf ht
    obtain ⟨r, hr⟩ := hgrat t ⟨i, hi, hft⟩
    simp only [wP, PP, hft, ← hr, rat_nat, rat_of, eval_add, eval_mul, eval_C, eval_pow, pw]
    push_cast; ring
  have hPsum : ∑ i ∈ range 3, ((f - C (i : k)).roots.map wP).sum =
      d * (4 * q ^ 2 - 33 * q + 58) := by
    apply Rat.cast_injective (α := k)
    have := sum_PP hf hdeg
    rw [sum_congr rfl (fun i hi => hPcast i (mem_range.mp hi)), hA] at this
    rw [Rat.cast_sum, this]
    push_cast; ring
  have hPlb : ∑ t ∈ Cm, wP t ≤ ∑ i ∈ range 3, ((f - C (i : k)).roots.map wP).sum := by
    have hnn : ∀ t ∈ Ω, 0 ≤ wP t := by
      intro t ht
      obtain ⟨i, hi, hfi⟩ := (hmemΩ t).mp ht
      simp only [wP, hfi, rat_nat]
      by_cases h : t = t₀
      · subst h
        rw [ht₀] at hfi
        have : i = 0 := by exact_mod_cast hfi.symm
        subst this
        simpa using pw_zero (rat (g.eval t))
      · obtain ⟨j, hj, hgj⟩ := hfm t ⟨i, hi, hfi⟩ h
        rw [hgj, rat_nat]; exact pw_nonneg i j hi hj
    calc ∑ t ∈ Cm, wP t ≤ ∑ t ∈ Ω, wP t :=
          sum_le_sum_of_subset_of_nonneg
            (fun t ht => (hmemΩ t).mpr (hgm t ((hmemC t).mp ht))) (fun t ht _ => hnn t ht)
      _ = ∑ v ∈ S, ∑ t ∈ pts f v, wP t := sum_biUnion (pts_disjoint f hf S)
      _ = ∑ i ∈ range 3, ∑ t ∈ pts f (i : k), wP t :=
          sum_image (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ _ := sum_le_sum fun i hi => finset_le_msum _ _ (fun t ht => hnn t
          ((hmemΩ t).mpr ⟨i, mem_range.mp hi, eval_of_mem_roots hf ht⟩))
  -- the `Q` side
  have hQcast : ∀ j < 3, fsum g (QQ f j) (j : k) =
      ((((g - C (j : k)).roots.map wQ).sum : ℚ) : k) := by
    intro j hj
    unfold fsum
    apply msum_cast
    intro t ht
    have hgt : g.eval t = (j : k) := eval_of_mem_roots hg ht
    obtain ⟨i, -, hfi⟩ := hgm t ⟨j, hj, hgt⟩
    simp only [wQ, QQ, hgt, hfi, rat_nat, eval_add, eval_mul, eval_C, eval_pow, qw]
    push_cast; ring
  have hQsum : ∑ j ∈ range 3, ((g - C (j : k)).roots.map wQ).sum =
      d * (36 - 18 * (1 / q) - 18 * (1 / q) ^ 2) := by
    apply Rat.cast_injective (α := k)
    have := sum_QQ hf hdeg
    rw [sum_congr rfl (fun j hj => hQcast j (mem_range.mp hj)), hA', hdeg] at this
    rw [Rat.cast_sum, this]
    push_cast; ring
  have hQlb : ∑ t ∈ Cm, wQ t ≤ ∑ j ∈ range 3, ((g - C (j : k)).roots.map wQ).sum := by
    have hnn : ∀ t ∈ Cm, 0 ≤ wQ t := by
      intro t ht
      obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht
      obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
      simp only [wQ, hfi, hgj, rat_nat]; exact qw_nonneg j i hj hi
    calc ∑ t ∈ Cm, wQ t = ∑ v ∈ S, ∑ t ∈ pts g v, wQ t := sum_biUnion (pts_disjoint g hg S)
      _ = ∑ j ∈ range 3, ∑ t ∈ pts g (j : k), wQ t :=
          sum_image (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ _ := sum_le_sum fun j hj => finset_le_msum _ _ (fun t ht => hnn t
          ((hmemC t).mpr ⟨j, mem_range.mp hj, eval_of_mem_roots hg ht⟩))
  -- the diagonal
  have hdiag : (Cm.filter fun t => rat (f.eval t) = rat (g.eval t)).card ≤ d := by
    have hsub : (Cm.filter fun t => rat (f.eval t) = rat (g.eval t)) ⊆ (f - g).roots.toFinset := by
      intro t ht
      rw [mem_filter] at ht
      obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht.1
      obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
      have h2 := ht.2
      rw [hfi, hgj, rat_nat, rat_nat] at h2
      have : f.eval t = g.eval t := by rw [hfi, hgj]; exact_mod_cast h2
      rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne)]
      simp [IsRoot, this]
    calc _ ≤ (f - g).roots.toFinset.card := card_le_card hsub
      _ ≤ Multiset.card (f - g).roots := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := card_roots' _
      _ ≤ d := (natDegree_sub_le _ _).trans (by rw [hdeg]; exact max_le (le_of_eq hd.symm) le_rfl)
  -- pointwise table
  have hpt : ∀ t ∈ Cm, (27 : ℚ) ≤
      wP t + wQ t + (if rat (f.eval t) = rat (g.eval t) then 19 else 0) := by
    intro t ht
    obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht
    obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
    simp only [wP, wQ, hfi, hgj, rat_nat]
    exact table i j hi hj
  have h27 := sum_le_sum hpt
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul] at h27
  have hdiagq : ((Cm.filter fun t => rat (f.eval t) = rat (g.eval t)).card : ℚ) ≤ d := by
    exact_mod_cast hdiag
  have hN : 3 * d ≤ Cm.card + (d - 1) := by
    have := distinct_bound hg S; rw [hScard, hdeg] at this; exact this
  have hNq : (3 : ℚ) * d ≤ Cm.card + d - 1 := by
    have h1 : 1 ≤ d := hf
    have : (((d - 1 : ℕ)) : ℚ) = d - 1 := by push_cast [Nat.cast_sub h1]; ring
    have h' : ((3 * d : ℕ) : ℚ) ≤ ((Cm.card + (d - 1) : ℕ) : ℚ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub h1] at h'
    linarith
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hf
  apply final_ineq hq0 hq2 (show 1 / q * q = 1 by field_simp) hgold (by linarith) (d := d)
  nlinarith


lemma inG_refl {z : k} (h : inG 3 z) : inG 3 (2 - z) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨2 - i, by omega, ?_⟩
  interval_cases i <;> norm_num

/-- The length-three case with the mismatch over either outer level. -/
theorem weights_L2' {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) {q : ℚ} (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : 0 < q)
    (hq2 : q < 2) (hgold : 1 + 1 / q + (1 / q) ^ 2 < 2)
    (hgm : ∀ t, inG 3 (g.eval t) → inG 3 (f.eval t)) {t₀ : k}
    (ht₀ : f.eval t₀ = 0 ∨ f.eval t₀ = 2)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) : False := by
  rcases ht₀ with h0 | h2
  · exact weights_L2 hf hdeg hne hq hq0 hq2 hgold hgm h0 hfm
  · have hrefl : ∀ p : k[X], C 2 - p = -(p - C 2) := fun p => by ring
    have hnd : ∀ p : k[X], (C 2 - p).natDegree = p.natDegree := fun p => by
      rw [hrefl, natDegree_neg, natDegree_sub_C]
    have hlc : ∀ p : k[X], 1 ≤ p.natDegree → (C 2 - p).leadingCoeff = -p.leadingCoeff := by
      intro p hp
      rw [hrefl, leadingCoeff_neg, leadingCoeff_sub_of_degree_lt
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))]
    have hg : 1 ≤ g.natDegree := hdeg ▸ hf
    have hrz : ∀ z : k, 2 - (2 - z) = z := fun z => by ring
    refine weights_L2 (f := C 2 - f) (g := C 2 - g) (t₀ := t₀) (by rw [hnd]; exact hf)
      (by rw [hnd, hnd, hdeg]) (fun h => hne (by linear_combination -h)) (q := q)
      (by rw [hlc f hf, hlc g hg, ← hq]; ring) hq0 hq2 hgold ?_ (by simp [h2]) ?_
    · intro t ht
      simp only [eval_sub, eval_C] at ht ⊢
      have := hgm t (by simpa [hrz] using inG_refl ht)
      exact inG_refl this
    · intro t ht hne'
      simp only [eval_sub, eval_C] at ht ⊢
      have := hfm t (by simpa [hrz] using inG_refl ht) hne'
      exact inG_refl this

/-- **Power separation §2** (Peilin Liu's proposition), polynomial form. -/
theorem equal_degree_affine {kk ll : ℕ} (hℓ : 3 ≤ ll) (hk : ll ≤ kk) {f g : k[X]}
    (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (ha : ∀ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff → 1 ≤ q)
    (hM : ∀ t₁ t₂, Bad kk ll f g t₁ → Bad kk ll f g t₂ → t₁ = t₂) :
    ∃ α β : k, g = C α * f + C β := by
  by_contra hna
  -- unmatched f-levels are unique
  have hunm : ∀ i < kk, ¬ Matched f g ll (i : k) → ∃ t, f.eval t = i ∧ Bad kk ll f g t := by
    intro i hi h
    simp only [Matched, not_forall] at h
    obtain ⟨t, ht, hb⟩ := h
    exact ⟨t, ht, Or.inl ⟨ht ▸ nat_inG hi, hb⟩⟩
  have huniq : ∀ i₁ < kk, ∀ i₂ < kk, ¬ Matched f g ll (i₁ : k) → ¬ Matched f g ll (i₂ : k) →
      i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ hu₁ hu₂
    obtain ⟨t₁, ht₁, hb₁⟩ := hunm i₁ h₁ hu₁
    obtain ⟨t₂, ht₂, hb₂⟩ := hunm i₂ h₂ hu₂
    have := hM t₁ t₂ hb₁ hb₂
    subst this
    exact_mod_cast ht₁.symm.trans ht₂
  have hwidth := fun {i₁ i₂ : ℕ} (hi : i₁ < i₂) (h₁ : Matched f g ll (i₁ : k))
      (h₂ : Matched f g ll (i₂ : k)) => width hf hdeg hi h₁ h₂ hna
  -- Step B: kk = ll
  have hkl : kk = ll := by
    have key : ∀ i₁ i₂ : ℕ, i₁ < i₂ → kk - 2 ≤ i₂ - i₁ → Matched f g ll (i₁ : k) →
        Matched f g ll (i₂ : k) → kk = ll := by
      intro i₁ i₂ hi hd h₁ h₂
      obtain ⟨q, hq, hlt⟩ := hwidth hi h₁ h₂
      have h1 := ha q hq
      have : ((kk : ℚ) - 2) ≤ (i₂ : ℚ) - i₁ := by
        have : ((kk - 2 : ℕ) : ℚ) ≤ ((i₂ - i₁ : ℕ) : ℚ) := by exact_mod_cast hd
        push_cast [Nat.cast_sub (show 2 ≤ kk by omega), Nat.cast_sub hi.le] at this; linarith
      have hpos : (0 : ℚ) ≤ (i₂ : ℚ) - i₁ := by
        have : (i₁ : ℚ) < i₂ := by exact_mod_cast hi
        linarith
      have h3 : ((kk : ℚ) - 2) < ll - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpos]
      have : kk < ll + 1 := by
        have : (kk : ℚ) < ll + 1 := by linarith
        exact_mod_cast this
      omega
    by_cases h0 : Matched f g ll ((0 : ℕ) : k)
    · by_cases hK : Matched f g ll ((kk - 1 : ℕ) : k)
      · exact key 0 (kk - 1) (by omega) (by omega) h0 hK
      · have := fun i (hi : i < kk) (hu : ¬ Matched f g ll (i : k)) =>
          huniq i hi (kk - 1) (by omega) hu hK
        exact key 0 (kk - 2) (by omega) (by omega) h0
          (by by_contra hu; have := this (kk - 2) (by omega) hu; omega)
    · have := fun i (hi : i < kk) (hu : ¬ Matched f g ll (i : k)) => huniq i hi 0 (by omega) hu h0
      exact key 1 (kk - 1) (by omega) (by omega)
        (by by_contra hu; have := this 1 (by omega) hu; omega)
        (by by_contra hu; have := this (kk - 1) (by omega) hu; omega)
  subst hkl
  obtain ⟨L, rfl⟩ : ∃ L, kk = L + 1 := ⟨kk - 1, by omega⟩
  -- Step C: an outer f-level is unmatched
  have hout : ¬ Matched f g (L + 1) ((0 : ℕ) : k) ∨ ¬ Matched f g (L + 1) ((L : ℕ) : k) := by
    by_contra h
    push Not at h
    obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 0 < L) h.1 h.2
    have := ha q hq
    push_cast at hlt
    nlinarith
  obtain ⟨t₀, ht₀, hb₀⟩ : ∃ t₀, (f.eval t₀ = ((0 : ℕ) : k) ∨ f.eval t₀ = ((L : ℕ) : k)) ∧
      Bad (L + 1) (L + 1) f g t₀ := by
    rcases hout with h | h
    · obtain ⟨t, ht, hb⟩ := hunm 0 (by omega) h; exact ⟨t, Or.inl ht, hb⟩
    · obtain ⟨t, ht, hb⟩ := hunm L (by omega) h; exact ⟨t, Or.inr ht, hb⟩
  -- Step D: all g-levels matched
  have hgm : ∀ j ≤ L, Matched g f (L + 1) (j : k) := by
    intro j hj t ht
    by_contra hnot
    have hb : Bad (L + 1) (L + 1) f g t := Or.inr ⟨hnot, ht ▸ nat_inG (by omega)⟩
    have := hM t t₀ hb hb₀
    subst this
    rcases ht₀ with h | h
    · exact hnot (h ▸ nat_inG (by omega))
    · exact hnot (h ▸ nat_inG (by omega))
  -- Step E: q > 1
  have hnaf : ¬ ∃ α β : k, f = C α * g + C β := by
    rintro ⟨α, β, h⟩
    have hα : α ≠ 0 := by
      rintro rfl; rw [h] at hf; simp at hf
    have hCC : C α⁻¹ * C α = 1 := by rw [← C_mul, inv_mul_cancel₀ hα, C_1]
    exact hna ⟨α⁻¹, -α⁻¹ * β, by
      rw [h, show C (-α⁻¹ * β) = -(C α⁻¹ * C β) by rw [C_mul, C_neg, neg_mul]]
      linear_combination (-g) * hCC⟩
  -- Step F: the f-side ratio, with q (L - 1) < L
  have hunm₀ : ∀ e : ℕ, e ≤ L → f.eval t₀ = ((e : ℕ) : k) → ¬ Matched f g (L + 1) ((e : ℕ) : k) := by
    intro e he h hm
    rcases hb₀ with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact hb (hm t₀ h)
    · exact hb (h ▸ nat_inG (by omega))
  obtain ⟨q, hq, hqL⟩ : ∃ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff ∧
      q * ((L : ℚ) - 1) < L := by
    have hmat : ∀ e, e ≤ L → f.eval t₀ = ((e : ℕ) : k) → ∀ i ≤ L, i ≠ e →
        Matched f g (L + 1) ((i : ℕ) : k) := by
      intro e he h i hi hie
      by_contra hu
      exact hie (huniq i (by omega) e (by omega) hu (hunm₀ e he h))
    rcases ht₀ with h | h
    · obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 1 < L) (hmat 0 (by omega) h 1 (by omega) (by omega))
        (hmat 0 (by omega) h L le_rfl (by omega))
      refine ⟨q, hq, ?_⟩; push_cast at hlt; linarith
    · obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 0 < L - 1)
        (hmat L le_rfl h 0 (by omega) (by omega)) (hmat L le_rfl h (L - 1) (by omega) (by omega))
      refine ⟨q, hq, ?_⟩
      push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at hlt; linarith
  have hq1' : 1 ≤ q := ha q hq
  have hℓf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  -- Step E: q > 1
  have hq1 : 1 < q := by
    obtain ⟨q', hq', hlt'⟩ := width (hdeg ▸ hf) hdeg.symm (by omega : 0 < L)
      (hgm 0 (by omega)) (hgm L le_rfl) hnaf
    have hqq : q' * q = 1 := by
      apply Rat.cast_injective (α := k)
      push_cast
      apply mul_right_cancel₀ hℓf
      rw [mul_assoc, hq, hq', one_mul]
    push_cast at hlt'
    by_contra h
    have : q = 1 := le_antisymm (not_lt.mp h) hq1'
    subst this
    have : q' = 1 := by linarith
    subst this
    linarith
  -- Step G: the geometric sum
  have hne : f ≠ g := fun h => hna ⟨1, 0, by rw [h]; simp⟩
  have hgeo := geom_lt_two hf hdeg hne L hgm hq (by positivity)
  -- Step H
  rcases (show L = 2 ∨ 3 ≤ L by omega) with hL | hL
  · subst hL
    have hgold : 1 + 1 / q + (1 / q) ^ 2 < 2 := by
      simpa [sum_range_succ] using hgeo
    refine weights_L2' hf hdeg hne hq (by linarith) (by push_cast at hqL; linarith) hgold
      (fun t ⟨j, hj, hgj⟩ => hgm j (by omega) t hgj) (t₀ := t₀) ?_ ?_
    · rcases ht₀ with h | h
      · left; simpa using h
      · right; simpa using h
    · intro t ht hne'
      by_contra hc
      exact hne' (hM t t₀ (Or.inl ⟨ht, hc⟩) hb₀)
  · have hb : (2 : ℚ) / 3 < 1 / q := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have : (3 : ℚ) ≤ L := by exact_mod_cast hL
      nlinarith
    have h3 : ∑ r ∈ range 3, (1 / q) ^ r ≤ ∑ r ∈ range (L + 1), (1 / q) ^ r :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun r _ _ => by positivity)
    have h3' : ∑ r ∈ range 3, (1 / q) ^ r = 1 + 1 / q + (1 / q) ^ 2 := by
      simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
    rw [h3'] at h3
    have hb2 : (2 / 3 : ℚ) ^ 2 < (1 / q) ^ 2 := pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
    linarith

end JSP773.Fibre
