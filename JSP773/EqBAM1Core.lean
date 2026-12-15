import JSP773.EqBAM1Cfg

/-!
# Appendix A §§1–5 for equal lengths: building the configuration

`cfg_of` is Appendix A §§1, 5 for `ℓ = k`.  It reruns, for equal lengths, the part of
`JSP773.Strict.strict_bound` that is independent of `ℓ < k` (the extremal configuration, the
differential identity `Q(g) = c (X - t₀) P(f) g'`, the local value of `H`, the trace convexity)
and packages its output as a `Cfg`.

Nothing here uses `ℓ < k`: in `JSP773/StrictBound.lean` that hypothesis is used **only** on the
last line, `exact final_arith hℓ hkl hf hE.deg_eq.symm.symm hltN`, whose `pow_ineq` needs
`d = k - ℓ ≥ 1`.  The two facts that the cloud proof derives inside its proof body and does not
export — `H(t) = r(t)` on the marked set and `Σ r² ≤ m B²` — are re-derived here with `B = 1`
(at `ℓ = k` the normalising constant `B = (ℓ-1)!/(k-1)!` is `1`), together with three facts the
cloud proof never needed: the affineness of `M₁`, the strict `g`-level count, and the bound on
the number of points with `H = ±1`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

namespace JSP773.EqBA1

open Polynomial Finset JSP773.Fibre JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

/-- **Appendix A §§1, 5 for `ℓ = k`.**  If the marked sets of `f` and `g` for the grid
`{0, …, k-1}` differ by at most one point and `k deg f ≤ (k-1) deg g`, then the extremal
configuration exists and carries all the data of `Cfg`. -/
theorem cfg_of {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k : ℕ} (hk : 3 ≤ k)
    (hsym : ((marks f k \ marks g k) ∪ (marks g k \ marks f k)).card ≤ 1)
    (hcon : k * f.natDegree ≤ (k - 1) * g.natDegree) :
    Nonempty (Cfg 𝕜 k f.natDegree g.natDegree) := by
  classical
  obtain ⟨t₀, hE⟩ := extremal_of_le hf hg (by omega) hsym hcon
  obtain ⟨c, hc, hid⟩ := gridF_identity hf hg hE
  set m := f.natDegree with hm
  set n := g.natDegree with hn
  -- level indices
  let J : 𝕜 → ℕ := fun t =>
    if h : ∃ j, j < k ∧ g.eval t = (j : 𝕜) then Classical.choose h else 0
  let I : 𝕜 → ℕ := fun t =>
    if h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) then Classical.choose h else 0
  have hJ : ∀ t j, j < k → g.eval t = (j : 𝕜) → J t = j := by
    intro t j hj ht
    have h : ∃ j, j < k ∧ g.eval t = (j : 𝕜) := ⟨j, hj, ht⟩
    simp only [J, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  have hI : ∀ t i, i < k → f.eval t = (i : 𝕜) → I t = i := by
    intro t i hi ht
    have h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) := ⟨i, hi, ht⟩
    simp only [I, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  set ord : 𝕜 → ℕ := fun t => rootMultiplicity t (derivative g) with hord
  set r : 𝕜 → ℚ := fun t => dP k (J t) / (dP k (I t) * ((ord t : ℚ) + 1)) with hrdef
  set H : 𝕜[X] := C c * (X - C t₀) * derivative f with hH
  have hHdeg : H.natDegree = m := by
    rw [hH, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero _))
      (derivative_ne_zero' hf), natDegree_C_mul hc, natDegree_X_sub_C, natDegree_derivative]
    omega
  have hfib : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → ∃ j < k, g.eval t = (j : 𝕜) := by
    intro i hi t ht
    have h1 : t ∈ marks f k := (mem_marks hf).mpr ⟨i, hi, ht⟩
    have h2 : t ∈ marks g k := by rw [hE.marks_eq]; exact mem_insert_of_mem h1
    exact (mem_marks hg).mp h2
  have hsimple : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → rootMultiplicity t (derivative f) = 0 :=
    fun i hi t ht => hE.simple t ((mem_marks hf).mpr ⟨i, hi, ht⟩)
  -- the local value of `H`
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
    simp only [hrdef, hord, hJ t j hj hgt, hI t i hi ht]
    push_cast
    rw [dP_cast, dP_cast, hlv, eq_div_iff (mul_ne_zero hdk hq)]
    simp only [hH, eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hrne : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → r t ≠ 0 := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    simp only [hrdef, hJ t j hj hgt, hI t i hi ht]
    exact div_ne_zero (dP_ne_zero hj) (mul_ne_zero (dP_ne_zero hi) (by positivity))
  -- `|r| ≤ 1` at the two endpoint levels (`B = 1` because `ℓ = k`)
  have habs : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) →
      |r t| = |(dP k (J t) : ℚ)| / (|(dP k i : ℚ)| * ((ord t : ℚ) + 1)) := by
    intro i hi t ht
    simp only [hrdef, hI t i hi ht]
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℚ) < (ord t : ℚ) + 1 by positivity)]
  have hend : ∀ i, (i = 0 ∨ i = k - 1) → ∀ t, f.eval t = (i : 𝕜) → r t ^ 2 ≤ 1 := by
    intro i hi0 t ht
    have hi : i < k := by omega
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    have hD : (i.factorial * (k - 1 - i).factorial : ℚ) = ((k - 1).factorial : ℚ) := by
      rcases hi0 with rfl | rfl <;> simp
    have hA : (j.factorial * (k - 1 - j).factorial : ℚ) ≤ ((k - 1).factorial : ℚ) := by
      exact_mod_cast fact_mul_le (show j ≤ k - 1 by omega)
    have h1 : |r t| ≤ 1 := by
      rw [habs i hi t ht, hJ t j hj hgt, abs_dP hj, abs_dP hi, hD, div_le_one (by positivity)]
      have h2 : (1 : ℚ) ≤ (ord t : ℚ) + 1 := by
        have := (ord t).cast_nonneg (α := ℚ); linarith
      have h3 : (0 : ℚ) < ((k - 1).factorial : ℚ) := by positivity
      nlinarith [hA, h2, h3]
    nlinarith [abs_nonneg (r t), sq_abs (r t)]
  -- fibre sums of `r²`
  have hroots : ∀ i < k, ∀ t ∈ (f - C (i : 𝕜)).roots, f.eval t = (i : 𝕜) :=
    fun i _ t ht => eval_of_mem_roots hf ht
  have hcard : ∀ x : 𝕜, Multiset.card (f - C x).roots = m := fun x => (fiber_factor hf x).2
  have hs2end : ∀ i, (i = 0 ∨ i = k - 1) →
      ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m := by
    intro i hi0
    have := Multiset.sum_le_card_nsmul ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2) (1 : ℚ)
      (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        exact hend i hi0 t (hroots i (by omega) t ht))
    rwa [Multiset.card_map, hcard, nsmul_eq_mul, mul_one] at this
  have hN : 1 ≤ k - 1 := by omega
  have hrN : ∀ i ≤ k - 1, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t :=
    fun i hi t ht => hval i (by omega) t (hroots i (by omega) t ht)
  have hconvRoots : ∀ i ≤ k - 1,
      ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum +
          i * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum :=
    fun i hi => trace_convex hf hHdeg hN r hrN hi
  have hs2 : ∀ i < k, ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m := by
    intro i hi
    have hc' := hconvRoots i (by omega)
    have e0 := hs2end 0 (Or.inl rfl)
    have eN := hs2end (k - 1) (Or.inr rfl)
    have hiN : (i : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show i ≤ k - 1 by omega)
    have hNpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have h1 : (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * m := mul_le_mul_of_nonneg_left e0 (by linarith)
    have h2 : (i : ℚ) * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (i : ℚ) * m := mul_le_mul_of_nonneg_left eN (by positivity)
    have h3 : ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        ((k - 1 : ℕ) : ℚ) * m := by nlinarith
    exact le_of_mul_le_mul_left h3 hNpos
  -- the filters of the marked set are the level sets
  have hfilt : ∀ a, a < k → (marks f k).filter (fun t => I t = a) = pts f ((a : ℕ) : 𝕜) := by
    intro a ha
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨htm, hIt⟩
      obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
      rw [hI t i hi hfi] at hIt
      subst hIt
      exact (mem_pts hf).mpr hfi
    · intro ht
      have hfi := (mem_pts hf).mp ht
      exact ⟨(mem_marks hf).mpr ⟨a, ha, hfi⟩, hI t a ha hfi⟩
  have hsum_filter : ∀ (a : ℕ), a < k → ∀ φ : 𝕜 → ℚ,
      ∑ t ∈ (marks f k).filter (fun t => I t = a), φ t
        = ((f - C ((a : ℕ) : 𝕜)).roots.map φ).sum := by
    intro a ha φ
    rw [hfilt a ha]
    exact sum_pts_roots hf (fun t ht => hsimple a ha t ht) φ
  refine ⟨{
    E := marks f k
    idx := I
    jdx := J
    qq := fun t => ord t + 1
    r := r
    hk := hk
    hm := hf
    hdeg := hE.deg_eq
    hq := fun t _ => Nat.le_add_left 1 (ord t)
    hidx := ?_
    hjdx := ?_
    hlevel := ?_
    hglt := ?_
    hsq := ?_
    hconv := ?_
    haff := ?_
    hone := ?_
    honeg := ?_
    hr := ?_ }⟩
  · -- hidx
    intro t ht
    obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp ht
    rw [hI t i hi hfi]; exact hi
  · -- hjdx
    intro t ht
    have h2 : t ∈ marks g k := by rw [hE.marks_eq]; exact mem_insert_of_mem ht
    obtain ⟨j, hj, hgj⟩ := (mem_marks hg).mp h2
    rw [hJ t j hj hgj]; exact hj
  · -- hlevel
    intro a ha
    rw [hfilt a ha]
    have hlc := level_count hf ((a : ℕ) : 𝕜)
    have hz : ∑ t ∈ pts f ((a : ℕ) : 𝕜), (derivative f).rootMultiplicity t = 0 :=
      Finset.sum_eq_zero fun t ht => hsimple a ha t ((mem_pts hf).mp ht)
    omega
  · -- hglt
    intro w hw
    have hWg : ∑ t ∈ marks g k, (w (J t) * ((ord t + 1 : ℕ) : ℚ))
        = n * ∑ b ∈ range k, w b := by
      rw [sum_marks hg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := mem_range.mp hb
      have hcong : ∀ t ∈ pts g ((b : ℕ) : 𝕜),
          w (J t) * ((ord t + 1 : ℕ) : ℚ) = w b * ((ord t + 1 : ℕ) : ℚ) := by
        intro t ht
        simp only [hJ t b hb' ((mem_pts hg).mp ht)]
      rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum, mul_comm]
      congr 1
      have hlc := level_count hg ((b : ℕ) : 𝕜)
      have hnat : ∑ t ∈ pts g ((b : ℕ) : 𝕜), (ord t + 1) = n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        simp only [hord]
        omega
      rw [← hnat]
      push_cast
      ring
    have hsplit : ∑ t ∈ marks g k, (w (J t) * ((ord t + 1 : ℕ) : ℚ))
        = w (J t₀) * ((ord t₀ + 1 : ℕ) : ℚ)
          + ∑ t ∈ marks f k, (w (J t) * ((ord t + 1 : ℕ) : ℚ)) := by
      rw [hE.marks_eq, Finset.sum_insert hE.not_mem]
    have hpos : 0 < w (J t₀) * ((ord t₀ + 1 : ℕ) : ℚ) := by
      have ht : t₀ ∈ marks g k := by rw [hE.marks_eq]; exact mem_insert_self _ _
      obtain ⟨j, hj, hgt⟩ := (mem_marks hg).mp ht
      rw [hJ t₀ j hj hgt]
      refine mul_pos (hw j hj) ?_
      exact_mod_cast Nat.succ_pos (ord t₀)
    linarith [hWg, hsplit, hpos]
  · -- hsq
    intro a ha
    rw [hsum_filter a ha]
    exact hs2 a ha
  · -- hconv
    intro a ha
    have hc' := hconvRoots a (by omega)
    rw [hsum_filter a ha, hsum_filter 0 (by omega), hsum_filter (k - 1) (by omega)]
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast] at hc'
    convert hc' using 3
  · -- haff
    obtain ⟨c₀, hc₀⟩ := fsum_affine hf hHdeg
    have hcastval : ∀ a : ℕ, a < k →
        (((∑ t ∈ (marks f k).filter (fun t => I t = a), r t : ℚ)) : 𝕜) = fsum f H ((a : ℕ) : 𝕜) := by
      intro a ha
      rw [hsum_filter a ha, cast_msum, fsum]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
      exact (hval a ha t (hroots a ha t ht)).symm
    intro a ha
    have e0 := hcastval 0 (by omega)
    have e1 := hcastval 1 (by omega)
    have ea := hcastval a ha
    rw [hc₀] at e0 e1 ea
    have key : (((∑ t ∈ (marks f k).filter (fun t => I t = a), r t)
        - (∑ t ∈ (marks f k).filter (fun t => I t = 0), r t)
        - a * ((∑ t ∈ (marks f k).filter (fun t => I t = 1), r t)
          - (∑ t ∈ (marks f k).filter (fun t => I t = 0), r t)) : ℚ) : 𝕜) = ((0 : ℚ) : 𝕜) := by
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero]
      rw [ea, e0, e1]
      push_cast
      ring
    have := Rat.cast_injective (α := 𝕜) key
    linarith [this]
  · -- hone
    have hcount : ∀ v : ℚ, ((marks f k).filter fun t => r t = v).card ≤ m := by
      intro v
      have hne : H - C ((v : ℚ) : 𝕜) ≠ 0 := by
        intro h
        have h2 : H = C ((v : ℚ) : 𝕜) := by rwa [sub_eq_zero] at h
        rw [h2, natDegree_C] at hHdeg
        omega
      have hsub : ((marks f k).filter fun t => r t = v)
          ⊆ (H - C ((v : ℚ) : 𝕜)).roots.toFinset := by
        intro t ht
        rcases mem_filter.mp ht with ⟨htm, hrv⟩
        obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
        have hHt := hval i hi t hfi
        rw [hrv] at hHt
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hHt, sub_self]
      calc ((marks f k).filter fun t => r t = v).card
            ≤ (H - C ((v : ℚ) : 𝕜)).roots.toFinset.card := card_le_card hsub
        _ ≤ Multiset.card (H - C ((v : ℚ) : 𝕜)).roots := Multiset.toFinset_card_le _
        _ ≤ (H - C ((v : ℚ) : 𝕜)).natDegree := card_roots' _
        _ = m := by rw [natDegree_sub_C, hHdeg]
    exact hcount 1
  · -- honeg
    have hcount : ∀ v : ℚ, ((marks f k).filter fun t => r t = v).card ≤ m := by
      intro v
      have hne : H - C ((v : ℚ) : 𝕜) ≠ 0 := by
        intro h
        have h2 : H = C ((v : ℚ) : 𝕜) := by rwa [sub_eq_zero] at h
        rw [h2, natDegree_C] at hHdeg
        omega
      have hsub : ((marks f k).filter fun t => r t = v)
          ⊆ (H - C ((v : ℚ) : 𝕜)).roots.toFinset := by
        intro t ht
        rcases mem_filter.mp ht with ⟨htm, hrv⟩
        obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp htm
        have hHt := hval i hi t hfi
        rw [hrv] at hHt
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, hHt, sub_self]
      calc ((marks f k).filter fun t => r t = v).card
            ≤ (H - C ((v : ℚ) : 𝕜)).roots.toFinset.card := card_le_card hsub
        _ ≤ Multiset.card (H - C ((v : ℚ) : 𝕜)).roots := Multiset.toFinset_card_le _
        _ ≤ (H - C ((v : ℚ) : 𝕜)).natDegree := card_roots' _
        _ = m := by rw [natDegree_sub_C, hHdeg]
    exact hcount (-1)
  · -- hr
    intro t ht
    obtain ⟨i, hi, hfi⟩ := (mem_marks hf).mp ht
    have hdk : (dP k (I t) : ℚ) ≠ 0 := by
      rw [hI t i hi hfi]; exact dP_ne_zero hi
    have hq : ((ord t : ℚ) + 1) ≠ 0 := by positivity
    simp only [hrdef]
    push_cast
    field_simp

end JSP773.EqBA1
