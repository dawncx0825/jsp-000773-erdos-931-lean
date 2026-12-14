import JSP773.DistinctBound

/-!
# The trace identity on a grid (Peilin, power separation §2)

With `B_j` the Lagrange basis of the grid `{0,…,L}`, the "diagonal" fibre sums satisfy
`∑_j fsum g (B_j ∘ f) j = d · ∑_{r ≤ L} (lc f / lc g)^r`: the operator `T` is triangular in the
monomial basis.
-/

noncomputable section

namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- Lagrange basis of the grid `{0, …, L}`. -/
def gridB (L j : ℕ) : k[X] := Lagrange.basis (range (L + 1)) (fun n : ℕ => (n : k)) j

lemma grid_inj (L : ℕ) : Set.InjOn (fun n : ℕ => (n : k)) (range (L + 1) : Set ℕ) :=
  fun a _ b _ h => by simp only at h; exact_mod_cast h

lemma gridB_natDegree (L j : ℕ) (hj : j ≤ L) : (gridB (k := k) L j).natDegree = L := by
  rw [gridB, Lagrange.natDegree_basis (grid_inj L) (by simp; omega)]; simp

lemma gridB_eval (L j i : ℕ) (hj : j ≤ L) (hi : i ≤ L) :
    (gridB (k := k) L j).eval (i : k) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (grid_inj L) (by simp; omega)
  · exact Lagrange.eval_basis_of_ne (v := fun n : ℕ => (n : k)) (Ne.symm h) (by simp; omega)

lemma sum_gridB_coeff (L r s : ℕ) (hs : s ≤ L) :
    ∑ j ∈ range (L + 1), (gridB (k := k) L j).coeff r * (j : k) ^ s = if r = s then 1 else 0 := by
  have h := Lagrange.eq_interpolate (s := range (L + 1)) (grid_inj (k := k) L)
    (f := (X : k[X]) ^ s) (by
      rw [degree_X_pow, card_range]; exact_mod_cast Nat.lt_succ_of_le hs)
  have h2 := congrArg (fun p => p.coeff r) h
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, coeff_X_pow, eval_pow,
    eval_X] at h2
  unfold gridB
  rw [h2]
  exact sum_congr rfl fun j _ => mul_comm _ _

lemma fsum_sum {ι : Type*} (s : Finset ι) (f : k[X]) (h : ι → k[X]) (x : k) :
    fsum f (∑ i ∈ s, h i) x = ∑ i ∈ s, fsum f (h i) x := by
  unfold fsum
  simp only [eval_finsetSum]
  exact Multiset.sum_map_sum_map _ _

lemma fsum_C_mul (f h : k[X]) (c x : k) : fsum f (C c * h) x = c * fsum f h x := by
  unfold fsum
  simp only [eval_mul, eval_C]
  exact Multiset.sum_map_mul_left

lemma fsum_comp (f g p : k[X]) (n : ℕ) (hp : p.natDegree < n) (y : k) :
    fsum g (p.comp f) y = ∑ r ∈ range n, p.coeff r * fsum g (f ^ r) y := by
  have : p.comp f = ∑ r ∈ range n, C (p.coeff r) * f ^ r := by
    conv_lhs => rw [as_sum_range' p n hp]
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun r _ => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
  rw [this, fsum_sum]
  exact sum_congr rfl fun r _ => fsum_C_mul _ _ _ _

/-- The trace identity. -/
theorem trace_identity {f g : k[X]} (hg : 1 ≤ g.natDegree) (hfg : f.natDegree = g.natDegree)
    (L : ℕ) :
    ∑ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j =
      g.natDegree * ∑ r ∈ range (L + 1), (f.leadingCoeff / g.leadingCoeff) ^ r := by
  set d := g.natDegree
  choose T hTd hTe hTc using fun r : ℕ => fsum_poly hg (f ^ r)
  have hdeg : ∀ r, (f ^ r).natDegree = r * d := fun r => by rw [natDegree_pow, hfg]
  have hTd' : ∀ r, (T r).natDegree ≤ r := fun r => by
    have := hTd r; rwa [hdeg, Nat.mul_div_cancel _ (by omega)] at this
  have hTc' : ∀ r, (T r).coeff r = d * (f.leadingCoeff / g.leadingCoeff) ^ r := fun r => by
    have := hTc r (by rw [hdeg]; exact dvd_mul_left _ _)
    rw [hdeg, Nat.mul_div_cancel _ (by omega), leadingCoeff_pow] at this
    rw [this, div_pow]; ring
  have step1 : ∀ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j =
      ∑ r ∈ range (L + 1), (gridB (k := k) L j).coeff r *
        ∑ s ∈ range (L + 1), (T r).coeff s * (j : k) ^ s := by
    intro j hj
    rw [fsum_comp f g _ (L + 1) (by rw [gridB_natDegree L j (by simp at hj; omega)]; omega)]
    refine sum_congr rfl fun r hr => ?_
    rw [hTe, eval_eq_sum_range' (n := L + 1) (by have := hTd' r; simp at hr; omega)]
  rw [sum_congr rfl step1, sum_comm]
  calc _ = ∑ r ∈ range (L + 1), ∑ s ∈ range (L + 1), (T r).coeff s *
        ∑ j ∈ range (L + 1), (gridB (k := k) L j).coeff r * (j : k) ^ s := by
          refine sum_congr rfl fun r _ => ?_
          calc _ = ∑ j ∈ range (L + 1), ∑ s ∈ range (L + 1),
                (gridB (k := k) L j).coeff r * ((T r).coeff s * (j : k) ^ s) :=
                sum_congr rfl fun j _ => mul_sum _ _ _
            _ = ∑ s ∈ range (L + 1), ∑ j ∈ range (L + 1),
                (gridB (k := k) L j).coeff r * ((T r).coeff s * (j : k) ^ s) := sum_comm
            _ = _ := by
                refine sum_congr rfl fun s _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    _ = ∑ r ∈ range (L + 1), (T r).coeff r := by
          refine sum_congr rfl fun r hr => ?_
          rw [sum_congr rfl fun s hs => by rw [sum_gridB_coeff L r s (by simp at hs; omega)]]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq, if_pos hr]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun r _ => hTc' r

end JSP773.Fibre
