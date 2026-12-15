import JSP773.EqBCol

/-!
# Appendix B §3: splitting a column set by parity

**Leaf of this file.** `colFam_of_card` : a set of columns with positive slacks, pairwise distinct
slacks *inside each reflection parity class*, and more than `k²` elements, contains a `ColFam`,
i.e. one parity class that exceeds its own dimension.

Plan: plan_B §1.3, §4.3 item 5 (the step the paper leaves implicit).  Paper: B §3,
"It therefore suffices to choose more than `k²` columns such that no two of the same parity have
the same slack."

Argument.
* The four classes partition `S`: `S = ⋃_{(u,v) ∈ {0,1}²} S.filter (fun x => cpar k x = (u, v))`.
* `∑_{u,v < 2} nrep k u * nrep k v = (nrep k 0 + nrep k 1)² = k²`, because
  `nrep k 0 + nrep k 1 = (k+1)/2 + k/2 = k` (`omega`).
* If every class had `card ≤ nrep k u * nrep k v`, then `S.card ≤ k²`, contradiction.  Hence some
  class has `nrep k u * nrep k v < card`, and that class is the required `ColFam` (its `hparX`,
  `hparY` are the definition of `cpar`, its `hinj` is the hypothesis restricted to the class).

Hints.
* `Finset.card_eq_sum_card_fiberwise` over the map `cpar k` into
  `({0, 1} ×ˢ {0, 1} : Finset (ℕ × ℕ))`; note `cpar k x` has both entries `< 2` by `Nat.mod_lt`.
* Estimated 150 lines.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace JSP773.EqB

open Polynomial Finset

/-- The four parity classes, as an index `Finset`. -/
private def parIdx : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 2

private lemma mem_parIdx {b : ℕ × ℕ} : b ∈ parIdx ↔ b.1 < 2 ∧ b.2 < 2 := by
  simp only [parIdx, Finset.mem_product, Finset.mem_range]

/-- The dimensions of the four parity classes sum to `k²`. -/
private lemma sum_nrep_sq (k : ℕ) :
    ∑ b ∈ parIdx, nrep k b.1 * nrep k b.2 = k * k := by
  have h : nrep k 0 + nrep k 1 = k := by simp only [nrep]; omega
  have h2 : (nrep k 0 + nrep k 1) * (nrep k 0 + nrep k 1) = k * k := by rw [h]
  simp only [parIdx, Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith [h2]

/-- **Leaf (easy).** More than `k²` columns, with distinct slacks in each parity class, give a
parity class exceeding its dimension. -/
theorem colFam_of_card {k q p : ℕ} (S : Finset Col)
    (hr : ∀ x ∈ S, x.1 ≤ 3) (ha : ∀ x ∈ S, x.2.1 < k) (hb : ∀ x ∈ S, x.2.2 < k)
    (hpos : ∀ x ∈ S, 0 < dslack k q p x)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, cpar k x = cpar k y → dslack k q p x = dslack k q p y → x = y)
    (hcard : k * k < S.card) : Nonempty (ColFam k q p) := by
  by_contra hcon
  -- Without a `ColFam`, every parity class stays within its own dimension.
  have hle : ∀ b ∈ parIdx, (S.filter (fun x => cpar k x = b)).card ≤ nrep k b.1 * nrep k b.2 := by
    intro b hbmem
    obtain ⟨hb1, hb2⟩ := mem_parIdx.1 hbmem
    by_contra hbig
    rw [not_le] at hbig
    -- the components of `cpar` on this class
    have hfst : ∀ x ∈ S.filter (fun x => cpar k x = b),
        (x.2.1 + (k - 1) * x.1) % 2 = b.1 % 2 := by
      intro x hx
      have hxc : cpar k x = b := (Finset.mem_filter.1 hx).2
      have h1 : (x.2.1 + (k - 1) * x.1) % 2 = b.1 := congrArg Prod.fst hxc
      rw [h1, Nat.mod_eq_of_lt hb1]
    have hsnd : ∀ x ∈ S.filter (fun x => cpar k x = b),
        (x.2.2 + (k - 1) * (3 - x.1)) % 2 = b.2 % 2 := by
      intro x hx
      have hxc : cpar k x = b := (Finset.mem_filter.1 hx).2
      have h1 : (x.2.2 + (k - 1) * (3 - x.1)) % 2 = b.2 := congrArg Prod.snd hxc
      rw [h1, Nat.mod_eq_of_lt hb2]
    exact hcon ⟨{ Cols := S.filter (fun x => cpar k x = b)
                  u := b.1
                  v := b.2
                  hu := hb1
                  hv := hb2
                  hr := fun x hx => hr x (Finset.mem_filter.1 hx).1
                  ha := fun x hx => ha x (Finset.mem_filter.1 hx).1
                  hb := fun x hx => hb x (Finset.mem_filter.1 hx).1
                  hparX := hfst
                  hparY := hsnd
                  hpos := fun x hx => hpos x (Finset.mem_filter.1 hx).1
                  hinj := fun x hx y hy hd =>
                    hinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
                      ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hd
                  hcard := hbig }⟩
  -- but then the four classes cannot cover more than `k²` columns.
  have hmaps : ∀ x ∈ S, cpar k x ∈ parIdx := by
    intro x _
    exact mem_parIdx.2 ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hbound := Finset.sum_le_sum hle
  rw [← hfib, sum_nrep_sq] at hbound
  omega

end JSP773.EqB
