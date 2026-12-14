/-
Copyright (c) 2026.  Released under Apache 2.0 license.

# Assembly of the unequal-length half, segment 3: §3.2 at `ℓ = 3` and `ℓ = 4`

§3.2's exclusions for the two shortest lengths are already in the tree, with exactly the
thresholds the manuscript's range bookkeeping uses (`K0[3] = 197`, `K0[4] = 128`):

* one pole — `DX32.excluded_32_three` (`197 ≤ k`), `DX32.excluded_32_four` (`128 ≤ k`): `f`, `g`
  on the step-1 grid, the lone mark, and the two degree bounds `(k-1) deg f ≤ ℓ deg g`,
  `(ℓ-1) deg g < k deg f` — i.e. conditions (1) and (3), nothing else.  No slope in lowest
  terms, no column or rank condition.
* two poles — `DLApply.excluded_32_{three,four}_two_count`: the product-form matching
  condition, and the strict upper bound `(ℓ-1) n < k m` as an input.

So these bands needed only the seam, which is this file.  `TwoPoleData.strict_bound` discharges
the two-pole input at `ℓ = 4` (it needs `4 ≤ ℓ`); at `ℓ = 3` there is no such theorem yet, so
that one band keeps the bound as a hypothesis — stated exactly as
`DUnAssembly.isEmpty_twoPoleData_of_108_of` did before `DStrictAssembly` landed.

Nothing in this file touches another line's files.
-/
import JSP773.DUnAssembly
import JSP773.DLApply
import JSP773.DStrictAssembly

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial JSP773.DSec1

attribute [local instance] Classical.decEq

/-- The one-pole seam for §3.2's two short bands: conditions (1) and (3) are read off the data
exactly as in `isEmpty_onePoleData_of_108`, but the slope is not reduced — §3.2 states its
window in the degrees themselves. -/
private theorem onePole_32_seam {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hlk : ℓ < k) (D : OnePoleData k ℓ)
    (E : ∀ {f g : K[X]}, 1 ≤ f.natDegree → 1 ≤ g.natDegree → ∀ {tstar : K},
      (∀ τ, (τ ∈ marksP (fun i : ℕ => (i : K)) f k ∧
          τ ∉ marksP (fun i : ℕ => (i : K)) g ℓ) ∨
        (τ ∈ marksP (fun i : ℕ => (i : K)) g ℓ ∧
          τ ∉ marksP (fun i : ℕ => (i : K)) f k) → τ = tstar) →
      (((k : ℤ) - 1) * f.natDegree ≤ (ℓ : ℤ) * g.natDegree) →
      (((ℓ : ℤ) - 1) * g.natDegree < (k : ℤ) * f.natDegree) → False) :
    False := by
  have hlk' : ℓ ≤ k := le_of_lt hlk
  have hm : 1 ≤ D.F.natDegree := D.degF_pos
  have hmn : D.F.natDegree < D.G.natDegree := D.degF_lt_degG hℓ hlk'
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hm
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by
    rw [natDegree_neg_add_one]; exact le_trans hm (le_of_lt hmn)
  obtain ⟨tstar, hlone⟩ := DUn.exists_tstar_marks D.symm_card
  have hk1 : 1 ≤ k := by omega
  have hl1 : 1 ≤ ℓ := by omega
  have hA : (((k : ℤ) - 1)) * ((-(D.F + C 1)).natDegree : ℤ)
      ≤ (ℓ : ℤ) * ((-(D.G + C 1)).natDegree : ℤ) := by
    rw [natDegree_neg_add_one, natDegree_neg_add_one]
    have h : (((k - 1) * D.F.natDegree : ℕ) : ℤ) ≤ ((ℓ * D.G.natDegree : ℕ) : ℤ) := by
      exact_mod_cast D.lower_degree_bound
    push_cast [Nat.cast_sub hk1] at h
    linarith [h]
  have hB : ((ℓ : ℤ) - 1) * ((-(D.G + C 1)).natDegree : ℤ)
      < (k : ℤ) * ((-(D.F + C 1)).natDegree : ℤ) := by
    rw [natDegree_neg_add_one, natDegree_neg_add_one]
    have h : (((ℓ - 1) * D.G.natDegree : ℕ) : ℤ) < ((k * D.F.natDegree : ℕ) : ℤ) := by
      exact_mod_cast D.strict_degree_bound hℓ hlk
    push_cast [Nat.cast_sub hl1] at h
    linarith [h]
  exact E hf hg hlone hA hB

/-- **§3.2 at `ℓ = 3`, one pole**: `197 ≤ k`. -/
theorem isEmpty_onePoleData_of_32_three {k : ℕ} (hk : 197 ≤ k) : IsEmpty (OnePoleData k 3) := by
  refine ⟨fun D => onePole_32_seam (by norm_num) (by omega) D ?_⟩
  intro f g hf hg tstar hlone hA hB
  have hone : (1 : K) ≠ 0 := by simp
  refine DSec1.excluded_32_three hf hg hone hone (Ag := k - 1) (by omega) hk hlone ?_ ?_
  · have := hA; push_cast at this ⊢; linarith [this]
  · have := hB; push_cast at this ⊢; linarith [this]

/-- **§3.2 at `ℓ = 4`, one pole**: `128 ≤ k`. -/
theorem isEmpty_onePoleData_of_32_four {k : ℕ} (hk : 128 ≤ k) : IsEmpty (OnePoleData k 4) := by
  refine ⟨fun D => onePole_32_seam (by norm_num) (by omega) D ?_⟩
  intro f g hf hg tstar hlone hA hB
  have hone : (1 : K) ≠ 0 := by simp
  refine DSec1.excluded_32_four hf hg hone hone (Ag := k - 1) (by omega) hk hlone ?_ ?_
  · have := hA; push_cast at this ⊢; linarith [this]
  · have := hB; push_cast at this ⊢; linarith [this]

/-- **§3.2 at `ℓ = 4`, two poles**: `128 ≤ k`.  `hstrict` comes from `TwoPoleData.strict_bound`,
which needs `4 ≤ ℓ`. -/
theorem isEmpty_twoPoleData_of_32_four {k : ℕ} (hk : 128 ≤ k) : IsEmpty (TwoPoleData k 4) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  have hlk : (4 : ℕ) < k := by omega
  have hstrict : (4 - 1) * D.n < k * D.m := D.strict_bound (by norm_num) hlk
  refine DSec1.excluded_32_four_two_count hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (by omega) hk D.matching ?_
  have h : ((3 * D.n : ℕ) : ℤ) < ((k * D.m : ℕ) : ℤ) := by exact_mod_cast hstrict
  push_cast at h ⊢
  linarith [h]

/-- **§3.2 at `ℓ = 3`, two poles**: `197 ≤ k`, with the strict upper bound still an input —
`TwoPoleData.strict_bound` covers `4 ≤ ℓ` only. -/
theorem isEmpty_twoPoleData_of_32_three_of {k : ℕ} (hk : 197 ≤ k)
    (hstrict : ∀ D : TwoPoleData k 3, 2 * D.n < k * D.m) : IsEmpty (TwoPoleData k 3) := by
  classical
  refine ⟨fun D => ?_⟩
  have hone : (1 : K) ≠ 0 := by simp
  have hm : 1 ≤ D.m := D.m_pos
  have hn : 1 ≤ D.n := le_trans hm D.m_le
  refine DSec1.excluded_32_three_two_count hm hn D.degF D.degG D.F0 D.G0 hone hone
    (Ag := k - 1) (by omega) hk D.matching ?_
  have h : ((2 * D.n : ℕ) : ℤ) < ((k * D.m : ℕ) : ℤ) := by exact_mod_cast hstrict D
  push_cast at h ⊢
  linarith [h]

/-- **`hUn` at `ℓ = 4` for `k ≥ 128`**, no hypotheses. -/
theorem halves_of_32_four {k : ℕ} (hk : 128 ≤ k) :
    IsEmpty (OnePoleData k 4) ∧ IsEmpty (TwoPoleData k 4) :=
  ⟨isEmpty_onePoleData_of_32_four hk, isEmpty_twoPoleData_of_32_four hk⟩

end JSP773
