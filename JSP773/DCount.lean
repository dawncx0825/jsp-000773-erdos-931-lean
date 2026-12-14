import JSP773.DBridge

/-!
# Appendix D, counting: more columns than equations gives a relation

Condition (3) at the representative levels is a finite system of linear equations in the
coefficients of the table.  Peilin's count (5) bounds the number of equations in one parity class
by `∑_{i,j} H_k(u+i) H_ℓ(v+j) N_{ij}`.  Here we build the system, bound its rank by the number of
rows, and produce a nonzero relation whenever the table has more columns than that.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 400

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Representative level count `H_{K+1}(u) = ⌊(K + 2 - u % 2)/2⌋`. -/
def Hc (K u : ℕ) : ℕ := (K + 2 - u % 2) / 2

lemma lt_Hc_le {K u t : ℕ} (h : t < Hc K u) : t ≤ K := by
  unfold Hc at h; omega

/-- The derivative rows at Taylor order `(i, j)`: triples `(e, d, hh)`. -/
def dRows (w x y i j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Ico 1 w) ×ˢ (Ico 1 w) ×ˢ (range w)).filter
    fun z => Nat.Coprime z.1 z.2.1 ∧ z.2.2 < w - ((x + i) * z.1 + (y + j) * z.2.1)

lemma mem_dRows {w x y i j e d hh : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) (hew : e < w) (hdw : d < w)
    (hc : Nat.Coprime e d) (hh' : hh < w - ((x + i) * e + (y + j) * d)) :
    (e, d, hh) ∈ dRows w x y i j := by
  have hhw : hh < w := by omega
  simp only [dRows, mem_filter, mem_product, mem_Ico, mem_range]
  exact ⟨⟨⟨he, hew⟩, ⟨hd, hdw⟩, hhw⟩, hc, hh'⟩

/-- The rows actually imposed at one pair of levels and Taylor order `(i, j)`: the identity rows
when the derivative rows are at least `w + 1` in number, the derivative rows otherwise. -/
def kinds (w x y i j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if w + 1 ≤ (dRows w x y i j).card then (range (w + 1)).image (fun r => (0, 0, r))
  else dRows w x y i j

/-- Taylor orders that carry equations. -/
def ijSet (w x y : ℕ) : Finset (ℕ × ℕ) :=
  ((range w) ×ˢ (range w)).filter fun z => z.1 + z.2 < w - x - y

lemma mem_ijSet {w x y i j : ℕ} (h : i + j < w - x - y) : (i, j) ∈ ijSet w x y := by
  simp only [ijSet, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

/-- All rows of the system in parity class `(u, v)`. -/
def rowSet (K L u v w x y : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (ijSet w x y).biUnion fun z =>
    ((range (Hc K (u + z.1))) ×ˢ (range (Hc L (v + z.2))) ×ˢ (kinds w x y z.1 z.2)).image
      fun q => (z.1, z.2, q.1, q.2.1, q.2.2)

lemma mem_rowSet {K L u v w x y i j t s : ℕ} {κ : ℕ × ℕ × ℕ}
    (hij : i + j < w - x - y) (ht : t < Hc K (u + i)) (hs : s < Hc L (v + j))
    (hκ : κ ∈ kinds w x y i j) : (i, j, t, s, κ) ∈ rowSet K L u v w x y := by
  simp only [rowSet, mem_biUnion]
  refine ⟨(i, j), mem_ijSet hij, ?_⟩
  simp only [mem_image, mem_product, mem_range]
  exact ⟨(t, s, κ), ⟨ht, hs, hκ⟩, rfl⟩

/-- The entry of the system in row `q` and column `p`. -/
def rowEnt (K L w : ℕ) (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : 𝕜 :=
  entryG (Wg K q.2.2.1) (pg K q.2.2.1) (Wg L q.2.2.2.1) (pg L q.2.2.2.1) w q.1 q.2.1
    (if q.2.2.2.2.1 = 0 then capK q.2.2.2.2.2.2
      else consK w q.2.2.2.2.2.2 (q.2.2.2.2.1 : 𝕜) (q.2.2.2.2.2.1 : 𝕜)) p

section

variable (K L u v w x y : ℕ) (Cols : Finset (ℕ × ℕ × ℕ))

/-- The system as a linear map from the columns to the rows. -/
def sysMap : ({p // p ∈ Cols} → 𝕜) →ₗ[𝕜] ({q // q ∈ rowSet K L u v w x y} → 𝕜) where
  toFun c := fun q => ∑ p ∈ Cols.attach, c p * rowEnt (𝕜 := 𝕜) K L w q.1 p.1
  map_add' a b := by
    funext q; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  map_smul' a b := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun p _ => by ring

end

/-- **Counting.** If the table has more columns than the system has rows, there is a nonzero
coefficient vector supported on the columns that satisfies every row of condition (3). -/
theorem exists_relation {K L u v w x y : ℕ} {Cols : Finset (ℕ × ℕ × ℕ)}
    (hcard : (rowSet K L u v w x y).card < Cols.card) :
    ∃ c : ℕ × ℕ × ℕ → 𝕜, (∃ p ∈ Cols, c p ≠ 0) ∧ (∀ p ∉ Cols, c p = 0) ∧
      ∀ i j, i + j < w - x - y → ∀ t ≤ K, t < Hc K (u + i) → ∀ s ≤ L, s < Hc L (v + j) →
        rowsOK Cols c w x y (Wg K t) (pg K t) (Wg L s) (pg L s) i j := by
  classical
  set φ := sysMap (𝕜 := 𝕜) K L u v w x y Cols with hφ
  have hinj : ¬ Function.Injective φ := by
    intro h
    have hle := φ.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hker : LinearMap.ker φ ≠ ⊥ := fun h => hinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨c0, hc0mem, hc0ne⟩ := Submodule.ne_bot_iff _ |>.mp hker
  refine ⟨fun p => if h : p ∈ Cols then c0 ⟨p, h⟩ else 0, ?_, ?_, ?_⟩
  · by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    apply hc0ne
    funext p
    have := hall p.1 p.2
    simpa [p.2] using this
  · intro p hp; simp [hp]
  · intro i j hij t _ ht s _ hs
    have hrow : ∀ κ ∈ kinds w x y i j,
        ∑ p ∈ Cols, (if h : p ∈ Cols then c0 ⟨p, h⟩ else 0) *
          rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p = 0 := by
      intro κ hκ
      have hmem := mem_rowSet (K := K) (L := L) (u := u) (v := v) hij ht hs hκ
      have h0 : φ c0 ⟨(i, j, t, s, κ), hmem⟩ = 0 :=
        congrFun (LinearMap.mem_ker.mp hc0mem) _
      refine Eq.trans ?_ h0
      show _ = ∑ p ∈ Cols.attach, c0 p * rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p.1
      rw [← Finset.sum_attach Cols fun p => (if h : p ∈ Cols then c0 ⟨p, h⟩ else 0) *
        rowEnt (𝕜 := 𝕜) K L w (i, j, t, s, κ) p]
      exact sum_congr rfl fun p _ => by simp [p.2]
    unfold kinds at hrow
    split_ifs at hrow with hbig
    · refine Or.inr fun r hr => ?_
      have := hrow (0, 0, r) (by simp only [mem_image, mem_range]; exact ⟨r, hr, rfl⟩)
      simpa [rowEnt] using this
    · refine Or.inl fun e d he hd hew hdw hc hh hh' => ?_
      have hne : e ≠ 0 := by omega
      have := hrow (e, d, hh) (mem_dRows he hd hew hdw hc hh')
      simpa [rowEnt, hne] using this



section card

/-- The uncapped row count at Taylor order `(i, j)`. -/
def Nraw (w x y i j : ℕ) : ℕ :=
  ∑ e ∈ Ico 1 w, ∑ d ∈ Ico 1 w, if Nat.Coprime e d then w - ((x + i) * e + (y + j) * d) else 0

/-- Peilin's bound (5) on the number of equations in parity class `(u, v)`. -/
def Erows (K L u v w x y : ℕ) : ℕ :=
  ∑ z ∈ ijSet w x y, Hc K (u + z.1) * Hc L (v + z.2) * min (w + 1) (Nraw w x y z.1 z.2)

lemma range_filter_lt (w M : ℕ) (h : M ≤ w) : ((range w).filter fun t => t < M) = range M := by
  ext t; simp only [mem_filter, mem_range]; omega

lemma sum_ind_lt (w M : ℕ) (h : M ≤ w) : (∑ hh ∈ range w, if hh < M then 1 else 0) = M := by
  classical
  have e : (∑ hh ∈ range w, if hh < M then 1 else 0)
      = ((range w).filter fun hh => hh < M).card := by rw [card_filter]
  rw [e, range_filter_lt _ _ h, card_range]

lemma sum_and_lt (w M : ℕ) (h : M ≤ w) (p : Prop) [Decidable p] (hp : p) :
    (∑ hh ∈ range w, if p ∧ hh < M then 1 else 0) = M := by
  have e1 : (∑ hh ∈ range w, if p ∧ hh < M then 1 else 0)
      = ∑ hh ∈ range w, if hh < M then 1 else 0 := by
    refine sum_congr rfl fun hh _ => ?_
    by_cases h2 : hh < M
    · rw [if_pos ⟨hp, h2⟩, if_pos h2]
    · rw [if_neg fun hx => h2 hx.2, if_neg h2]
  rw [e1, sum_ind_lt w M h]

lemma card_dRows (w x y i j : ℕ) : (dRows w x y i j).card = Nraw w x y i j := by
  classical
  rw [dRows, card_filter, sum_product]
  simp only [sum_product]
  rw [Nraw]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  by_cases hc : Nat.Coprime e d
  · rw [if_pos hc]
    exact sum_and_lt w _ (Nat.sub_le _ _) _ hc
  · rw [if_neg hc]
    exact sum_eq_zero fun hh _ => if_neg fun h => hc h.1

lemma card_kinds_le (w x y i j : ℕ) :
    (kinds w x y i j).card ≤ min (w + 1) (Nraw w x y i j) := by
  classical
  rw [kinds]
  split_ifs with hbig
  · rw [card_dRows] at hbig
    have h1 : ((range (w + 1)).image fun r => ((0 : ℕ), (0 : ℕ), r)).card ≤ w + 1 :=
      le_trans card_image_le (by simp)
    exact le_min h1 (le_trans h1 hbig)
  · rw [card_dRows] at hbig ⊢
    exact le_min (by omega) le_rfl

/-- The system has at most `Erows` rows, Peilin's count (5). -/
theorem card_rowSet_le (K L u v w x y : ℕ) :
    (rowSet K L u v w x y).card ≤ Erows K L u v w x y := by
  classical
  refine le_trans card_biUnion_le ?_
  refine sum_le_sum fun z _ => ?_
  refine le_trans card_image_le ?_
  rw [card_product, card_product, card_range, card_range, mul_assoc]
  gcongr
  exact card_kinds_le _ _ _ _ _

end card

end JSP773.DSec1
