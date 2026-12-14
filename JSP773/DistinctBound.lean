import JSP773.FibreSum

/-!
# Distinct points over several levels of a polynomial

If `f` has degree `d ≥ 1` over an algebraically closed field of characteristic zero, then over `r`
distinct levels there are at least `r d - (d - 1)` distinct points: a root of multiplicity `e` uses
`e - 1` zeros of `f'`.
-/

noncomputable section

namespace JSP773.Fibre

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

/-- Distinct points over the level `v`. -/
def pts (f : k[X]) (v : k) : Finset k := (f - C v).roots.toFinset

lemma mem_pts {f : k[X]} (hf : 1 ≤ f.natDegree) {v t : k} : t ∈ pts f v ↔ f.eval t = v := by
  have hf0 : f - C v ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  simp [pts, Multiset.mem_toFinset, mem_roots hf0, sub_eq_zero]

lemma sum_count_le (s : Multiset k) (T : Finset k) : ∑ t ∈ T, s.count t ≤ Multiset.card s := by
  rw [← Multiset.toFinset_sum_count_eq s]
  calc ∑ t ∈ T, s.count t = ∑ t ∈ T.filter (· ∈ s.toFinset), s.count t := by
        rw [Finset.sum_filter_of_ne]
        intro t _ h
        simpa [Multiset.mem_toFinset] using Multiset.count_ne_zero.mp h
    _ ≤ ∑ t ∈ s.toFinset, s.count t :=
        Finset.sum_le_sum_of_subset (fun t ht => (Finset.mem_filter.mp ht).2)

lemma level_count {f : k[X]} (hf : 1 ≤ f.natDegree) (v : k) :
    f.natDegree = (pts f v).card + ∑ t ∈ pts f v, (derivative f).rootMultiplicity t := by
  have hf0 : f - C v ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hcard := (fiber_factor hf v).2
  rw [← hcard, ← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [count_roots]
  have hroot : (f - C v).IsRoot t := by
    have := Multiset.mem_toFinset.mp ht
    exact (mem_roots hf0).mp this
  have h1 := derivative_rootMultiplicity_of_root hroot
  rw [derivative_sub, derivative_C, sub_zero] at h1
  have h2 : 0 < (f - C v).rootMultiplicity t := (rootMultiplicity_pos hf0).mpr hroot
  omega

lemma pts_disjoint (f : k[X]) (hf : 1 ≤ f.natDegree) (S : Finset k) :
    (S : Set k).PairwiseDisjoint (pts f) := by
  intro v _ w _ hvw
  refine Finset.disjoint_left.mpr fun t h1 h2 => hvw ?_
  rw [mem_pts hf] at h1 h2
  rw [← h1, ← h2]

/-- Over `r` levels a degree-`d` polynomial has at least `r d - (d - 1)` distinct points. -/
theorem distinct_bound {f : k[X]} (hf : 1 ≤ f.natDegree) (S : Finset k) :
    S.card * f.natDegree ≤ (S.biUnion (pts f)).card + (f.natDegree - 1) := by
  have hsum : S.card * f.natDegree = (S.biUnion (pts f)).card +
      ∑ t ∈ S.biUnion (pts f), (derivative f).rootMultiplicity t := by
    rw [Finset.card_biUnion (pts_disjoint f hf S), Finset.sum_biUnion (pts_disjoint f hf S),
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones S, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun v _ => level_count hf v
  have hder : derivative f ≠ 0 := by
    intro h
    have := natDegree_eq_zero_of_derivative_eq_zero h
    omega
  have hle : ∑ t ∈ S.biUnion (pts f), (derivative f).rootMultiplicity t ≤ f.natDegree - 1 := by
    calc _ = ∑ t ∈ S.biUnion (pts f), (derivative f).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (derivative f).roots := sum_count_le _ _
      _ ≤ (derivative f).natDegree := card_roots' _
      _ ≤ f.natDegree - 1 := natDegree_derivative_le f
  omega

/-- If `g - (a f + b)` vanishes at every point over two distinct levels of `f`, it vanishes. -/
theorem affine_of_two_levels {f g : k[X]} (hf : 1 ≤ f.natDegree) (hg : g.natDegree ≤ f.natDegree)
    (a b v w : k) (hvw : v ≠ w)
    (h : ∀ t, f.eval t = v ∨ f.eval t = w → g.eval t = a * f.eval t + b) :
    g = C a * f + C b := by
  by_contra hne
  have h0 : g - (C a * f + C b) ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (g - (C a * f + C b)).natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le hg ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _)) (by simp))))
  have hb := distinct_bound hf {v, w}
  rw [Finset.card_pair hvw] at hb
  have hsub : ({v, w} : Finset k).biUnion (pts f) ⊆ (g - (C a * f + C b)).roots.toFinset := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.mp ht
    rw [mem_pts hf] at htu
    rw [Multiset.mem_toFinset, mem_roots h0]
    have : f.eval t = v ∨ f.eval t = w := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inl htu
      · exact Or.inr (by rw [Finset.mem_singleton.mp hu] at htu; exact htu)
    simp [IsRoot, h t this]
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

end JSP773.Fibre
