import JSP773.DistinctBound
import JSP773.PowerSep

/-!
# Appendix A (polynomial case, `k > ℓ`): the strict degree bound

Let `f, g` be polynomials of degrees `m, n ≥ 1` over an algebraically closed field of characteristic
zero, with marked sets `E_f = f⁻¹{0,…,k-1}` and `E_g = g⁻¹{0,…,ℓ-1}` whose symmetric difference has at
most one point. If `k > ℓ ≥ 3` then `(ℓ - 1) n < k m` (Peilin Liu, Erdős 931 notes, Appendix A §§1, 2, 5).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.Strict

open Polynomial Finset JSP773.Fibre

/-! ### Derivatives of the grid polynomial at grid points -/

/-- `dP n i = ∏_{i' < n, i' ≠ i} (i - i')`, the derivative of `∏_{i'<n} (Y - i')` at `Y = i`. -/
def dP {K : Type*} [Field K] (n i : ℕ) : K := ∏ i' ∈ (range n).erase i, ((i : K) - i')

lemma dP_cast {K : Type*} [Field K] [CharZero K] (n i : ℕ) : ((dP n i : ℚ) : K) = dP n i := by
  simp [dP]

lemma dP_succ {K : Type*} [Field K] {n i : ℕ} (h : i < n) :
    (dP (n + 1) i : K) = dP n i * ((i : K) - n) := by
  have hne : n ≠ i := by omega
  have : (range (n + 1)).erase i = insert n ((range n).erase i) := by
    rw [range_add_one, erase_insert_of_ne hne]
  rw [dP, this, prod_insert (by simp), dP, mul_comm]

lemma prod_sub_range (i : ℕ) : ∏ a ∈ range i, ((i : ℚ) - a) = i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    push_cast
    rw [← ih, prod_congr rfl fun (a : ℕ) _ => show (i : ℚ) + 1 - ((a : ℚ) + 1) = (i : ℚ) - a by ring]
    ring

lemma dP_self (i : ℕ) : (dP (i + 1) i : ℚ) = i.factorial := by
  rw [dP, range_add_one, erase_insert (by simp), prod_sub_range]

lemma abs_dP_aux (i d : ℕ) : |(dP (i + 1 + d) i : ℚ)| = i.factorial * d.factorial := by
  induction d with
  | zero => simp [dP_self]
  | succ d ih =>
    rw [← add_assoc, dP_succ (by omega), abs_mul, ih, Nat.factorial_succ]
    have : |((i : ℚ) - ((i + 1 + d : ℕ) : ℚ))| = d + 1 := by
      push_cast
      rw [show (i : ℚ) - (i + 1 + d) = -(d + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [this]; push_cast; ring

theorem abs_dP {n i : ℕ} (h : i < n) :
    |(dP n i : ℚ)| = i.factorial * (n - 1 - i).factorial := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - 1 - i, by omega⟩
  rw [abs_dP_aux, show i + 1 + d - 1 - i = d by omega]

lemma dP_ne_zero {n i : ℕ} (h : i < n) : (dP n i : ℚ) ≠ 0 := by
  intro h0; have := abs_dP h; rw [h0, abs_zero] at this
  exact absurd this.symm (by positivity)

theorem sum_inv_abs_dP (N : ℕ) :
    ∑ i ∈ range (N + 1), 1 / |(dP (N + 1) i : ℚ)| = 2 ^ N / N.factorial := by
  have hN : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [sum_congr rfl fun i hi => by rw [abs_dP (mem_range.mp hi)]]
  have : ∀ i ∈ range (N + 1), (1 : ℚ) / (i.factorial * (N + 1 - 1 - i).factorial) =
      (N.choose i : ℚ) / N.factorial := by
    intro i hi
    have hi' : i ≤ N := by have := mem_range.mp hi; omega
    rw [Nat.cast_choose ℚ hi', show N + 1 - 1 - i = N - i by omega]
    field_simp
  rw [sum_congr rfl this, ← sum_div]
  congr 1
  exact_mod_cast Nat.sum_range_choose N

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- `∏_{i<k} (f - i)`. -/
def gridF (f : 𝕜[X]) (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (f - C (i : 𝕜))

/-- Grid levels as a finset of the field. -/
def lev (k : ℕ) : Finset 𝕜 := (range k).image fun i : ℕ => (i : 𝕜)

lemma lev_card (k : ℕ) : (lev (𝕜 := 𝕜) k).card = k := by
  rw [lev, card_image_of_injective _ Nat.cast_injective, card_range]

/-- Marked points. -/
def marks (f : 𝕜[X]) (k : ℕ) : Finset 𝕜 := (lev k).biUnion (pts f)

lemma sub_C_ne_zero {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (v : 𝕜) : f - C v ≠ 0 := by
  intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega

lemma mem_marks {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k : ℕ} {t : 𝕜} :
    t ∈ marks f k ↔ ∃ i < k, f.eval t = (i : 𝕜) := by
  simp only [marks, mem_biUnion, lev, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩; exact ⟨i, hi, (mem_pts hf).mp ht⟩
  · rintro ⟨i, hi, ht⟩; exact ⟨_, ⟨i, hi, rfl⟩, (mem_pts hf).mpr ht⟩

lemma gridF_ne_zero {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) : gridF f k ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => sub_C_ne_zero hf _

lemma mult_sub_C {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (v t : 𝕜) :
    rootMultiplicity t (f - C v) =
      if f.eval t = v then rootMultiplicity t (derivative f) + 1 else 0 := by
  split_ifs with h
  · have hroot : (f - C v).IsRoot t := by simp [IsRoot, h]
    have h1 := derivative_rootMultiplicity_of_root hroot
    rw [derivative_sub, derivative_C, sub_zero] at h1
    have h2 : 0 < (f - C v).rootMultiplicity t := (rootMultiplicity_pos (sub_C_ne_zero hf v)).mpr hroot
    omega
  · exact rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, h])

lemma mult_gridF_sum {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridF f k) = ∑ i ∈ range k, rootMultiplicity t (f - C (i : 𝕜)) := by
  induction k with
  | zero => simp [gridF]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridF, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridF_ne_zero hf k) (sub_C_ne_zero hf _)

/-- Multiplicity of `∏ (f - i)` at `t`. -/
theorem mult_gridF {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridF f k) =
      if t ∈ marks f k then rootMultiplicity t (derivative f) + 1 else 0 := by
  rw [mult_gridF_sum hf]
  simp_rw [mult_sub_C hf]
  split_ifs with hm
  · obtain ⟨i, hi, hti⟩ := (mem_marks hf).mp hm
    rw [sum_eq_single i]
    · simp [hti]
    · intro b _ hb
      rw [if_neg]
      rw [hti]; exact fun h => hb (Nat.cast_injective h).symm
    · intro h; exact absurd (mem_range.mpr hi) h
  · refine sum_eq_zero fun i hi => ?_
    rw [if_neg]
    exact fun h => hm ((mem_marks hf).mpr ⟨i, mem_range.mp hi, h⟩)

/-- Counting identity: `k · deg f = #marks + Σ_{marks} ord f'`. -/
theorem marks_count {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) :
    k * f.natDegree = (marks f k).card + ∑ t ∈ marks f k, rootMultiplicity t (derivative f) := by
  have hd := pts_disjoint f hf (lev k)
  rw [marks, card_biUnion hd, sum_biUnion hd, ← sum_add_distrib]
  calc k * f.natDegree = (lev (𝕜 := 𝕜) k).card * f.natDegree := by rw [lev_card]
    _ = ∑ v ∈ lev k, f.natDegree := by rw [card_eq_sum_ones, sum_mul, one_mul]
    _ = _ := sum_congr rfl fun v _ => level_count hf v

/-- Total order of `f'` at any set of points is at most `deg f - 1`. -/
lemma sum_ord_le {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (T : Finset 𝕜) :
    ∑ t ∈ T, rootMultiplicity t (derivative f) ≤ f.natDegree - 1 := by
  calc _ = ∑ t ∈ T, (derivative f).roots.count t := sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card (derivative f).roots := sum_count_le _ _
    _ ≤ (derivative f).natDegree := card_roots' _
    _ ≤ f.natDegree - 1 := natDegree_derivative_le f

/-- If the orders of `f'` on `T` add up to `deg f - 1`, then `f'` has no zero off `T`. -/
lemma ord_zero_off {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (T : Finset 𝕜)
    (h : ∑ t ∈ T, rootMultiplicity t (derivative f) = f.natDegree - 1) {s : 𝕜} (hs : s ∉ T) :
    rootMultiplicity s (derivative f) = 0 := by
  have := sum_ord_le hf (insert s T)
  rw [sum_insert hs, h] at this
  omega

/-! ### The extremal configuration -/

/-- Data of the extremal configuration (Appendix A §§1, 5). -/
structure Extremal (f g : 𝕜[X]) (k ℓ : ℕ) (t₀ : 𝕜) : Prop where
  not_mem : t₀ ∉ marks f k
  marks_eq : marks g ℓ = insert t₀ (marks f k)
  simple : ∀ t ∈ marks f k, rootMultiplicity t (derivative f) = 0
  crit : ∀ s ∉ marks g ℓ, rootMultiplicity s (derivative g) = 0
  deg_eq : (ℓ - 1) * g.natDegree = k * f.natDegree

lemma card_symm_split (A B : Finset 𝕜) :
    ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card := by
  refine card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)

theorem extremal_of_le {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ)
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1)
    (hle : k * f.natDegree ≤ (ℓ - 1) * g.natDegree) :
    ∃ t₀, Extremal f g k ℓ t₀ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hle ⊢
  have hf1 := marks_count hf k
  have hg1 := marks_count hg (ℓ' + 1)
  have hSg := sum_ord_le hg (marks g (ℓ' + 1))
  rw [card_symm_split] at hsym
  have hBA := card_sdiff_add_card_inter (marks g (ℓ' + 1)) (marks f k)
  have hAB := card_sdiff_add_card_inter (marks f k) (marks g (ℓ' + 1))
  have hinter : (marks g (ℓ' + 1) ∩ marks f k).card = (marks f k ∩ marks g (ℓ' + 1)).card := by
    rw [inter_comm]
  have hmul : (ℓ' + 1) * g.natDegree = ℓ' * g.natDegree + g.natDegree := by ring
  rw [hmul] at hg1
  set A := marks f k
  set B := marks g (ℓ' + 1)
  set sA := ∑ t ∈ A, rootMultiplicity t (derivative f) with hsA
  set sB := ∑ t ∈ B, rootMultiplicity t (derivative g) with hsB
  generalize hX : k * f.natDegree = X at *
  generalize hY : ℓ' * g.natDegree = Y at *
  have hBcard : (B \ A).card = 1 := by omega
  have hAB0 : (A \ B).card = 0 := by omega
  have hsub : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hAB0)
  obtain ⟨t₀, ht₀⟩ := card_eq_one.mp hBcard
  have ht₀B : t₀ ∈ B \ A := by rw [ht₀]; exact mem_singleton_self _
  have hSf0 : sA = 0 := by omega
  have hSgv : sB = g.natDegree - 1 := by omega
  have hXY : Y = X := by omega
  refine ⟨t₀, ⟨(mem_sdiff.mp ht₀B).2, ?_, fun t ht => (sum_eq_zero_iff.mp hSf0) t ht,
    fun s hs => ord_zero_off hg B hSgv hs, by rw [Nat.add_sub_cancel, hX, hY]; exact hXY⟩⟩
  ext t
  rw [mem_insert]
  constructor
  · intro ht
    by_cases htA : t ∈ A
    · exact Or.inr htA
    · left
      have : t ∈ B \ A := mem_sdiff.mpr ⟨ht, htA⟩
      rw [ht₀] at this; exact mem_singleton.mp this
  · rintro (rfl | ht)
    · exact (mem_sdiff.mp ht₀B).1
    · exact hsub ht

/-! ### Polynomials with the same multiplicities are proportional -/

lemma eq_C_mul_of_mult {p q : 𝕜[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ∀ t, rootMultiplicity t p = rootMultiplicity t q) :
    p = C (p.leadingCoeff / q.leadingCoeff) * q := by
  have hr : p.roots = q.roots := Multiset.ext.mpr fun t => by rw [count_roots, count_roots, h]
  have ep := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree
  have eq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q) IsAlgClosed.card_roots_eq_natDegree
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  calc p = C p.leadingCoeff * (q.roots.map fun a => X - C a).prod := by rw [← hr]; exact ep.symm
    _ = C (p.leadingCoeff / q.leadingCoeff) * (C q.leadingCoeff * (q.roots.map fun a => X - C a).prod) := by
        rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hlq]
    _ = _ := by rw [eq]

lemma derivative_ne_zero' {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) : derivative f ≠ 0 := by
  intro h; have := natDegree_eq_zero_of_derivative_eq_zero h; omega

/-- The key identity of Appendix A: `Q(g) = c · (X - t₀) · P(f) · g'`. -/
theorem gridF_identity {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    {t₀ : 𝕜} (hE : Extremal f g k ℓ t₀) :
    ∃ c : 𝕜, c ≠ 0 ∧ gridF g ℓ = C c * ((X - C t₀) * gridF f k * derivative g) := by
  have h1 : X - C t₀ ≠ 0 := X_sub_C_ne_zero t₀
  have h2 := gridF_ne_zero hf (k := k)
  have h3 := derivative_ne_zero' hg
  have hR : (X - C t₀) * gridF f k * derivative g ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  have hL := gridF_ne_zero hg (k := ℓ)
  refine ⟨_, div_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hR),
    eq_C_mul_of_mult hL hR fun t => ?_⟩
  rw [rootMultiplicity_mul hR, rootMultiplicity_mul (mul_ne_zero h1 h2), rootMultiplicity_X_sub_C,
    mult_gridF hf, mult_gridF hg]
  by_cases ht : t = t₀
  · subst ht; simp [hE.marks_eq, hE.not_mem]; omega
  · by_cases hA : t ∈ marks f k
    · simp [hE.marks_eq, ht, hA, hE.simple t hA]; omega
    · have hB : t ∉ marks g ℓ := by rw [hE.marks_eq, mem_insert]; tauto
      simp [hE.marks_eq, ht, hA, hE.crit t hB]

/-! ### The local value at a marked point -/


lemma gridF_split {f : 𝕜[X]} {k i : ℕ} (hi : i < k) :
    gridF f k = (f - C (i : 𝕜)) * ∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜)) :=
  (mul_prod_erase _ (fun i' : ℕ => f - C (i' : 𝕜)) (mem_range.mpr hi)).symm

lemma eval_rest {f : 𝕜[X]} {k i : ℕ} {t : 𝕜} (h : f.eval t = i) :
    (∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜))).eval t = dP k i := by
  rw [eval_prod, dP]; simp [h]

/-- Appendix A, local computation: at a marked point `t` with `f t = i`, `g t = j`,
`g - j = (X - t)^q u`, `u t ≠ 0`, one has `Q'(j) = c (t - t₀) f'(t) P'(i) q`. -/
theorem local_value {f g : 𝕜[X]} {k ℓ : ℕ} {t₀ c : 𝕜}
    (hid : gridF g ℓ = C c * ((X - C t₀) * gridF f k * derivative g))
    {t : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ) (hfi : f.eval t = i)
    {q : ℕ} {u : 𝕜[X]} (hu : g - C (j : 𝕜) = (X - C t) ^ (q + 1) * u) (hut : u.eval t ≠ 0) :
    dP ℓ j = c * (t - t₀) * (derivative f).eval t * dP k i * (q + 1) := by
  set w := (f - C (i : 𝕜)) /ₘ (X - C t)
  have hw : (X - C t) * w = f - C (i : 𝕜) :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, hfi])
  have hwt : w.eval t = (derivative f).eval t := by
    have := congrArg derivative hw
    rw [derivative_mul, derivative_sub, derivative_C, sub_zero, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul] at this
    have := congrArg (eval t) this
    simpa using this
  have hgt : g.eval t = j := by
    have := congrArg (eval t) hu; simpa [sub_eq_zero] using this
  have hg : g = (X - C t) ^ (q + 1) * u + C (j : 𝕜) := by rw [← hu]; ring
  have hdg : derivative g = (X - C t) ^ q * (C ((q : 𝕜) + 1) * u + (X - C t) * derivative u) := by
    rw [hg, derivative_add, derivative_C, add_zero, derivative_mul, derivative_pow,
      derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    ring
  set Rg := ∏ j' ∈ (range ℓ).erase j, (g - C (j' : 𝕜))
  set Sf := ∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜))
  have key : (X - C t) ^ (q + 1) * (u * Rg) =
      (X - C t) ^ (q + 1) * (C c * (X - C t₀) * w * Sf * (C ((q : 𝕜) + 1) * u + (X - C t) * derivative u)) := by
    have e1 := hid
    rw [gridF_split hj, gridF_split hi, hu, ← hw, hdg] at e1
    rw [show (X - C t) ^ (q + 1) * (u * Rg) = (X - C t) ^ (q + 1) * u * Rg by ring, e1]
    ring
  have key2 := mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero t)) key
  have key3 := congrArg (eval t) key2
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero, eval_add] at key3
  rw [eval_rest hgt, eval_rest hfi, hwt] at key3
  apply mul_left_cancel₀ hut
  rw [key3]; ring

/-! ### The trace convexity (Appendix A §2) -/

lemma cast_msum (φ : 𝕜 → ℚ) (s : Multiset 𝕜) :
    (((s.map φ).sum : ℚ) : 𝕜) = (s.map fun t => (φ t : 𝕜)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Fibre sums of `r²`, where `r` is a rational-valued function agreeing with a polynomial `H` of
degree `deg f` on the integral fibres, are discretely convex: they are bounded by the endpoint
values. -/
theorem trace_convex {f H : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hH : H.natDegree = f.natDegree)
    {N : ℕ} (hN : 1 ≤ N) (r : 𝕜 → ℚ)
    (hr : ∀ i ≤ N, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t) {i : ℕ} (hi : i ≤ N) :
    (N : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
      (N - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum +
        i * ((f - C (N : 𝕜)).roots.map fun t => r t ^ 2).sum := by
  set m := f.natDegree
  set s1 : ℕ → ℚ := fun i => ((f - C (i : 𝕜)).roots.map fun t => r t).sum with hs1
  set s2 : ℕ → ℚ := fun i => ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum with hs2
  have hc1 : ∀ i ≤ N, ((s1 i : ℚ) : 𝕜) = fsum f H i := by
    intro i hi
    rw [hs1, cast_msum, fsum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => (hr i hi t ht).symm)
  have hc2 : ∀ i ≤ N, ((s2 i : ℚ) : 𝕜) = fsum f (H ^ 2) i := by
    intro i hi
    rw [hs2, cast_msum, fsum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => by
      rw [eval_pow, hr i hi t ht]; push_cast; rfl)
  obtain ⟨c0, hc⟩ := fsum_affine hf hH
  set σ := H.leadingCoeff / f.leadingCoeff
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  set σq : ℚ := (s1 1 - s1 0) / m
  have hσ : ((σq : ℚ) : 𝕜) = σ := by
    have e1 := hc1 1 hN
    have e0 := hc1 0 (Nat.zero_le _)
    rw [hc] at e1 e0
    simp only [σq]; push_cast
    rw [e1, e0]; field_simp; ring
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf (H ^ 2)
  have hdeg2 : (H ^ 2).natDegree = 2 * m := by rw [natDegree_pow, hH]
  have hdiv : (H ^ 2).natDegree / m = 2 := by
    rw [hdeg2, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv] at hTd hTc
  have hT2 : T.coeff 2 = m * σ ^ 2 := by
    rw [hTc (by rw [hdeg2]; exact dvd_mul_left _ _), leadingCoeff_pow]
    simp only [σ]; rw [div_pow]; ring
  have hTeval : ∀ x, T.eval x = T.coeff 0 + T.coeff 1 * x + T.coeff 2 * x ^ 2 := by
    intro x
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simp [sum_range_succ]
  have key : (((N : ℚ) * s2 i + m * σq ^ 2 * N * i * (N - i) : ℚ) : 𝕜) =
      (((N - i) * s2 0 + i * s2 N : ℚ) : 𝕜) := by
    push_cast
    rw [hc2 i hi, hc2 0 (Nat.zero_le _), hc2 N le_rfl, hTe, hTe, hTe, hTeval, hTeval, hTeval,
      hσ, hT2]
    push_cast; ring
  have key' := Rat.cast_injective key
  have hnn : (0 : ℚ) ≤ m * σq ^ 2 * N * i * (N - i) := by
    have : (i : ℚ) ≤ N := by exact_mod_cast hi
    have : (0 : ℚ) ≤ N - i := by linarith
    positivity
  change (N : ℚ) * s2 i ≤ (N - i) * s2 0 + i * s2 N
  linarith

/-! ### Bookkeeping for the weighted count (Appendix A §5) -/

lemma sum_marks {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (φ : 𝕜 → ℚ) :
    ∑ t ∈ marks f k, φ t = ∑ i ∈ range k, ∑ t ∈ pts f (i : 𝕜), φ t := by
  rw [marks, sum_biUnion (pts_disjoint f hf _), lev,
    sum_image fun a _ b _ h => Nat.cast_injective h]

lemma sum_pts_roots {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {v : 𝕜}
    (hs : ∀ t, f.eval t = v → rootMultiplicity t (derivative f) = 0) (φ : 𝕜 → ℚ) :
    ∑ t ∈ pts f v, φ t = ((f - C v).roots.map φ).sum := by
  have hnd : (f - C v).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots, mult_sub_C hf]
    split_ifs with h
    · rw [hs t h]
    · omega
  rw [sum_eq_multiset_sum, pts, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

lemma inv_abs_ge {x B : ℚ} (hx : x ≠ 0) (hB : 0 < B) :
    3 / (2 * B) - x ^ 2 / (2 * B ^ 3) ≤ 1 / |x| := by
  have ha : 0 < |x| := abs_pos.mpr hx
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx2]
  have key : 1 / |x| - (3 / (2 * B) - |x| ^ 2 / (2 * B ^ 3)) =
      (|x| - B) ^ 2 * (|x| + 2 * B) / (2 * B ^ 3 * |x|) := by
    field_simp; ring
  have : 0 ≤ (|x| - B) ^ 2 * (|x| + 2 * B) / (2 * B ^ 3 * |x|) := by positivity
  linarith

lemma msum_amgm (s : Multiset 𝕜) (r : 𝕜 → ℚ) {B : ℚ} (hB : 0 < B) (hr : ∀ t ∈ s, r t ≠ 0) :
    (Multiset.card s : ℚ) * (3 / (2 * B)) - (s.map fun t => r t ^ 2).sum / (2 * B ^ 3) ≤
      (s.map fun t => 1 / |r t|).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := inv_abs_ge (hr a (Multiset.mem_cons_self _ _)) hB
    have h2 := ih fun t ht => hr t (Multiset.mem_cons_of_mem ht)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
      Nat.cast_one]
    have : (r a ^ 2 + (s.map fun t => r t ^ 2).sum) / (2 * B ^ 3) =
        r a ^ 2 / (2 * B ^ 3) + (s.map fun t => r t ^ 2).sum / (2 * B ^ 3) := add_div _ _ _
    rw [this]
    linarith

lemma pow_ineq {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) : ℓ + d ≤ (ℓ - 1) * 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simp; omega
    · have := ih hd'
      rw [pow_succ]
      nlinarith

lemma fact_mul_le {N j : ℕ} (h : j ≤ N) : j.factorial * (N - j).factorial ≤ N.factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial h)

/-! ### The strict bound (Appendix A, `k > ℓ ≥ 3`) -/

/-- Final arithmetic: the weighted count inequality contradicts the degree relation. -/
lemma final_arith {k ℓ m n : ℕ} (hℓ : 3 ≤ ℓ) (hkl : ℓ < k) (hm : 1 ≤ m)
    (hdeg : (ℓ - 1) * n = k * m) (hlt : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1)) : False := by
  have hpow := pow_ineq (d := k - ℓ) hℓ (by omega)
  rw [show ℓ + (k - ℓ) = k by omega] at hpow
  rw [show k - 1 = (k - ℓ) + (ℓ - 1) by omega, pow_add] at hlt
  set P := 2 ^ (k - ℓ)
  set Q := 2 ^ (ℓ - 1)
  have hl1 : 0 < ℓ - 1 := by omega
  have h1 : (ℓ - 1) * (m * (P * Q)) < (ℓ - 1) * (n * Q) := Nat.mul_lt_mul_of_pos_left hlt hl1
  have h2 : (ℓ - 1) * (n * Q) = k * m * Q := by rw [← mul_assoc, hdeg]
  have h3 : k * m * Q ≤ (ℓ - 1) * P * m * Q :=
    Nat.mul_le_mul_right Q (Nat.mul_le_mul_right m hpow)
  have h4 : (ℓ - 1) * P * m * Q = (ℓ - 1) * (m * (P * Q)) := by ring
  omega

theorem strict_bound {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hkl : ℓ < k)
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1) :
    (ℓ - 1) * g.natDegree < k * f.natDegree := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₀, hE⟩ := extremal_of_le hf hg (by omega) hsym hcon
  obtain ⟨c, hc, hid⟩ := gridF_identity hf hg hE
  set m := f.natDegree with hm
  set n := g.natDegree with hn
  -- index functions
  let J : 𝕜 → ℕ := fun t =>
    if h : ∃ j, j < ℓ ∧ g.eval t = (j : 𝕜) then Classical.choose h else 0
  let I : 𝕜 → ℕ := fun t =>
    if h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) then Classical.choose h else 0
  have hJ : ∀ t j, j < ℓ → g.eval t = (j : 𝕜) → J t = j := by
    intro t j hj ht
    have h : ∃ j, j < ℓ ∧ g.eval t = (j : 𝕜) := ⟨j, hj, ht⟩
    simp only [J, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  have hI : ∀ t i, i < k → f.eval t = (i : 𝕜) → I t = i := by
    intro t i hi ht
    have h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) := ⟨i, hi, ht⟩
    simp only [I, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  set ord : 𝕜 → ℕ := fun t => rootMultiplicity t (derivative g) with hord
  set r : 𝕜 → ℚ := fun t => dP ℓ (J t) / (dP k (I t) * ((ord t : ℚ) + 1)) with hr
  set H : 𝕜[X] := C c * (X - C t₀) * derivative f with hH
  have hHdeg : H.natDegree = m := by
    rw [hH, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero _))
      (derivative_ne_zero' hf), natDegree_C_mul hc, natDegree_X_sub_C, natDegree_derivative]
    omega
  have hfib : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → ∃ j < ℓ, g.eval t = (j : 𝕜) := by
    intro i hi t ht
    have h1 : t ∈ marks f k := (mem_marks hf).mpr ⟨i, hi, ht⟩
    have h2 : t ∈ marks g ℓ := by rw [hE.marks_eq]; exact mem_insert_of_mem h1
    exact (mem_marks hg).mp h2
  have hsimple : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → rootMultiplicity t (derivative f) = 0 :=
    fun i hi t ht => hE.simple t ((mem_marks hf).mpr ⟨i, hi, ht⟩)
  -- the value of `H` on marked points is the rational number `r t`
  have hval : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → H.eval t = ((r t : ℚ) : 𝕜) := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    obtain ⟨u, hu, hnd⟩ :=
      exists_eq_pow_rootMultiplicity_mul_and_not_dvd (g - C (j : 𝕜)) (sub_C_ne_zero hg _) t
    rw [mult_sub_C hg, if_pos hgt] at hu
    have hut : u.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
    have hlv := local_value hid hi hj ht hu hut
    have hdk : (dP k i : 𝕜) ≠ 0 := by rw [← dP_cast]; exact_mod_cast dP_ne_zero hi
    have hq : ((rootMultiplicity t (derivative g) : 𝕜) + 1) ≠ 0 := by
      have := (Nat.cast_ne_zero (R := 𝕜)).mpr (Nat.succ_ne_zero (rootMultiplicity t (derivative g)))
      push_cast at this; exact this
    simp only [hr, hord, hJ t j hj hgt, hI t i hi ht]
    push_cast
    rw [dP_cast, dP_cast, hlv, eq_div_iff (mul_ne_zero hdk hq)]
    simp only [hH, eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hrne : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → r t ≠ 0 := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    simp only [hr, hJ t j hj hgt, hI t i hi ht]
    exact div_ne_zero (dP_ne_zero hj) (mul_ne_zero (dP_ne_zero hi) (by positivity))
  set B : ℚ := ((ℓ - 1).factorial : ℚ) / (k - 1).factorial with hB
  have hBpos : 0 < B := by positivity
  have habs : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) →
      |r t| = |(dP ℓ (J t) : ℚ)| / (|(dP k i : ℚ)| * ((ord t : ℚ) + 1)) := by
    intro i hi t ht
    simp only [hr, hI t i hi ht]
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℚ) < (ord t : ℚ) + 1 by positivity)]
  -- endpoint fibres: `r² ≤ B²`
  have hend : ∀ i, (i = 0 ∨ i = k - 1) → ∀ t, f.eval t = (i : 𝕜) → r t ^ 2 ≤ B ^ 2 := by
    intro i hi0 t ht
    have hi : i < k := by omega
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    have hD : (i.factorial * (k - 1 - i).factorial : ℚ) = (k - 1).factorial := by
      rcases hi0 with rfl | rfl <;> simp
    have hA : (j.factorial * (ℓ - 1 - j).factorial : ℚ) ≤ (ℓ - 1).factorial := by
      exact_mod_cast fact_mul_le (by omega)
    have h1 : |r t| ≤ B := by
      rw [habs i hi t ht, hJ t j hj hgt, abs_dP hj, abs_dP hi, hD, hB,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℚ) ≤ (ord t : ℚ) + 1 := by have := (ord t).cast_nonneg (α := ℚ); linarith
      have hk : (0 : ℚ) < (k - 1).factorial := by positivity
      have hjj : (0 : ℚ) ≤ (j.factorial * (ℓ - 1 - j).factorial : ℚ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hA hk.le, mul_le_mul_of_nonneg_left this
        (show (0 : ℚ) ≤ (ℓ - 1).factorial * (k - 1).factorial by positivity)]
    nlinarith [abs_nonneg (r t), sq_abs (r t)]
  -- fibre sums of `r²`
  have hroots : ∀ i < k, ∀ t ∈ (f - C (i : 𝕜)).roots, f.eval t = (i : 𝕜) :=
    fun i _ t ht => eval_of_mem_roots hf ht
  have hcard : ∀ x : 𝕜, Multiset.card (f - C x).roots = m := fun x => (fiber_factor hf x).2
  have hs2end : ∀ i, (i = 0 ∨ i = k - 1) →
      ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m * B ^ 2 := by
    intro i hi0
    have := Multiset.sum_le_card_nsmul ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2) (B ^ 2)
      (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        exact hend i hi0 t (hroots i (by omega) t ht))
    rwa [Multiset.card_map, hcard, nsmul_eq_mul] at this
  have hN : 1 ≤ k - 1 := by omega
  have hrN : ∀ i ≤ k - 1, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t :=
    fun i hi t ht => hval i (by omega) t (hroots i (by omega) t ht)
  have hs2 : ∀ i < k, ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m * B ^ 2 := by
    intro i hi
    have hc := trace_convex hf hHdeg hN r hrN (i := i) (by omega)
    have e0 := hs2end 0 (Or.inl rfl)
    have eN := hs2end (k - 1) (Or.inr rfl)
    have hiN : (i : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show i ≤ k - 1 by omega)
    have hNpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have h1 : (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * (m * B ^ 2) := mul_le_mul_of_nonneg_left e0 (by linarith)
    have h2 : (i : ℚ) * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (i : ℚ) * (m * B ^ 2) := mul_le_mul_of_nonneg_left eN (by positivity)
    have h3 : ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        ((k - 1 : ℕ) : ℚ) * (m * B ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 hNpos
  -- per-fibre AM-GM
  have hfiber : ∀ i < k, (m : ℚ) / B ≤ ((f - C (i : 𝕜)).roots.map fun t => 1 / |r t|).sum := by
    intro i hi
    have h := msum_amgm (f - C (i : 𝕜)).roots r hBpos
      (fun t ht => hrne i hi t (hroots i hi t ht))
    rw [hcard] at h
    have h2 : ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum / (2 * B ^ 3) ≤
        (m * B ^ 2) / (2 * B ^ 3) := div_le_div_of_nonneg_right (hs2 i hi) (by positivity)
    have h3 : (m : ℚ) * (3 / (2 * B)) - (m * B ^ 2) / (2 * B ^ 3) = m / B := by
      field_simp; ring
    linarith
  -- the weight `φ`
  set φ : 𝕜 → ℚ := fun t => ((ord t : ℚ) + 1) / |(dP ℓ (J t) : ℚ)| with hφ
  have hφf : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → φ t = 1 / |(dP k i : ℚ)| * (1 / |r t|) := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    rw [habs i hi t ht, hφ]
    simp only [hJ t j hj hgt]
    have h1 : |(dP ℓ j : ℚ)| ≠ 0 := abs_ne_zero.mpr (dP_ne_zero hj)
    have h2 : |(dP k i : ℚ)| ≠ 0 := abs_ne_zero.mpr (dP_ne_zero hi)
    have h3 : (ord t : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hsumk : ∑ i ∈ range k, 1 / |(dP k i : ℚ)| = 2 ^ (k - 1) / (k - 1).factorial := by
    have := sum_inv_abs_dP (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
  have hsuml : ∑ j ∈ range ℓ, 1 / |(dP ℓ j : ℚ)| = 2 ^ (ℓ - 1) / (ℓ - 1).factorial := by
    have := sum_inv_abs_dP (ℓ - 1); rwa [Nat.sub_add_cancel (by omega)] at this
  -- lower bound for the sum over `E_f`
  have hWf : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) ≤ ∑ t ∈ marks f k, φ t := by
    rw [sum_marks hf, ← hsumk, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_pts_roots hf (fun t ht => hsimple i hi' t ht),
      Multiset.map_congr rfl fun t ht => hφf i hi' t (hroots i hi' t ht), Multiset.sum_map_mul_left]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hfiber i hi') (by positivity)
  -- exact value of the sum over `E_g`
  have hWg : ∑ t ∈ marks g ℓ, φ t = n * (2 ^ (ℓ - 1) / (ℓ - 1).factorial) := by
    rw [sum_marks hg, ← hsuml, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have : ∀ t ∈ pts g (j : 𝕜), φ t = ((ord t : ℚ) + 1) * (1 / |(dP ℓ j : ℚ)|) := by
      intro t ht
      rw [hφ]; simp only [hJ t j hj' ((mem_pts hg).mp ht)]; ring
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    have hl := level_count hg (j : 𝕜)
    have : (n : ℚ) = ((pts g (j : 𝕜)).card + ∑ t ∈ pts g (j : 𝕜), ord t : ℕ) := by
      exact_mod_cast hl
    rw [this]; push_cast
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
  have hφ0 : 0 < φ t₀ := by
    have ht : t₀ ∈ marks g ℓ := by rw [hE.marks_eq]; exact mem_insert_self _ _
    obtain ⟨j, hj, hgt⟩ := (mem_marks hg).mp ht
    rw [hφ]; simp only [hJ t₀ j hj hgt]
    have := dP_ne_zero (n := ℓ) hj
    positivity
  have hsplit : ∑ t ∈ marks g ℓ, φ t = φ t₀ + ∑ t ∈ marks f k, φ t := by
    rw [hE.marks_eq, sum_insert hE.not_mem]
  have hlt : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) <
      n * (2 ^ (ℓ - 1) / (ℓ - 1).factorial) := by linarith
  have hlt' : (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by
    have hL : (0 : ℚ) < (ℓ - 1).factorial := by positivity
    have hK : (0 : ℚ) < (k - 1).factorial := by positivity
    have e : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) = m * 2 ^ (k - 1) / (ℓ - 1).factorial := by
      rw [hB]; field_simp
    rw [e, mul_div_assoc'] at hlt
    exact (div_lt_div_iff_of_pos_right hL).mp hlt
  have hltN : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by exact_mod_cast hlt'
  exact final_arith hℓ hkl hf hE.deg_eq.symm.symm hltN

/-- The lower degree bound `(k - 1) deg f ≤ ℓ deg g` (count of marked points). -/
theorem lower_bound {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1) :
    (k - 1) * f.natDegree ≤ ℓ * g.natDegree := by
  have hf1 := marks_count hf k
  have hg1 := marks_count hg ℓ
  have hSf := sum_ord_le hf (marks f k)
  rw [card_symm_split] at hsym
  have hAB := card_sdiff_add_card_inter (marks f k) (marks g ℓ)
  have hle : (marks f k ∩ marks g ℓ).card ≤ (marks g ℓ).card := card_le_card inter_subset_right
  have hmul : (k - 1) * f.natDegree + f.natDegree = k * f.natDegree ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · left; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.succ_mul]
  rcases hmul with hmul | rfl
  · generalize (k - 1) * f.natDegree = X at *
    generalize k * f.natDegree = Y at *
    generalize ℓ * g.natDegree = Z at *
    omega
  · simp

end JSP773.Strict
