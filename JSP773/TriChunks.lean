import JSP773.TriH0
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-! Check the existing two-sided marked-point predicate by ordered level pairs. -/
namespace JSP773.TriH
open JSP773.TriC0 JSP773.TriC3 JSP773.TriC9 JSP773.TriD JSP773.TriC1

/-- The blocks of one ordered pair of levels. -/
def blocksGPair (c : Cert) (S T : SideG) (lf lg : Int × Int × Nat) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  (List.range c.w).flatMap fun X0 =>
    (List.range c.w).filterMap fun Y0 =>
      if (X0 + 1) + (Y0 + 1) < c.w then some (lf, lg, X0 + 1, Y0 + 1) else none

/-- The blocks of one level of the `f` side. -/
def blocksGLev (c : Cert) (S T : SideG) (lf : Int × Int × Nat) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  T.levs.flatMap (blocksGPair c S T lf)

/-- **The chunking knob, by the index of a level of the `f` side**: `S.levs.length` chunks. -/
def blocksGAt (c : Cert) (S T : SideG) (i : Nat) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  blocksGLev c S T (S.levs.getD i (0, 0, 0))

/-- **The finer chunking knob, by the index of an ordered pair of levels**:
`S.levs.length * T.levs.length` chunks. -/
def blocksGAt2 (c : Cert) (S T : SideG) (i j : Nat) :
    List ((Int × Int × Nat) × (Int × Int × Nat) × Nat × Nat) :=
  blocksGPair c S T (S.levs.getD i (0, 0, 0)) (T.levs.getD j (0, 0, 0))

/-- **Gluing lemma**: the block list is the `f`-level chunks, concatenated. -/
theorem blocksG_eq_flatMap (c : Cert) (S T : SideG) :
    blocksG c S T = S.levs.flatMap (blocksGLev c S T) := rfl

/-- **Gluing lemma**: an `f`-level chunk is the level-pair chunks, concatenated. -/
theorem blocksGLev_eq_flatMap (c : Cert) (S T : SideG) (lf : Int × Int × Nat) :
    blocksGLev c S T lf = T.levs.flatMap (blocksGPair c S T lf) := rfl

/-! ## Chunking the check -/

/-- **The whole check from the `f`-level chunks.**  `blocksGAt c S T i` is the `i`-th chunk; a
module that does not fit in one `decide +kernel` declaration splits along `i`. -/
theorem marksOKG_of_range (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (h : ∀ i, i < S.levs.length → chunkOKGen c S T Ltab (blocksGAt c S T i) = true) :
    marksOKG c S T Ltab = true := by
  rw [marksOKG, chunkOKGen, List.all_eq_true]
  intro b hb
  rw [blocksG_eq_flatMap, List.mem_flatMap] at hb
  obtain ⟨lf, hlf, hb'⟩ := hb
  obtain ⟨i, hi, hgi⟩ : ∃ i, i < S.levs.length ∧ S.levs.getD i (0, 0, 0) = lf := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 hlf
    exact ⟨i, hi.1, by rw [List.getD_eq_getElem _ _ hi.1, hi.2]⟩
  have hc := h i hi
  rw [chunkOKGen, List.all_eq_true] at hc
  exact hc b (by rw [blocksGAt, hgi]; exact hb')

/-- **The whole check from the level-pair chunks**: the finer knob,
`S.levs.length * T.levs.length` chunks. -/
theorem marksOKG_of_range2 (c : Cert) (S T : SideG) (Ltab : List (List Ent))
    (h : ∀ i, i < S.levs.length → ∀ j, j < T.levs.length →
      chunkOKGen c S T Ltab (blocksGAt2 c S T i j) = true) :
    marksOKG c S T Ltab = true := by
  refine marksOKG_of_range c S T Ltab fun i hi => ?_
  rw [chunkOKGen, List.all_eq_true]
  intro b hb
  rw [blocksGAt, blocksGLev_eq_flatMap, List.mem_flatMap] at hb
  obtain ⟨lg, hlg, hb'⟩ := hb
  obtain ⟨j, hj, hgj⟩ : ∃ j, j < T.levs.length ∧ T.levs.getD j (0, 0, 0) = lg := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem.1 hlg
    exact ⟨j, hj.1, by rw [List.getD_eq_getElem _ _ hj.1, hj.2]⟩
  have hc := h i hi j hj
  rw [chunkOKGen, List.all_eq_true] at hc
  exact hc b (by rw [blocksGAt2, hgj]; exact hb')

end JSP773.TriH
