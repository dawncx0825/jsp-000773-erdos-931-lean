import JSP773.TriChunks

/-! Drop powers below their prefactor before expanding the jet table.
The cap depends only on the two level multiplicities. -/
namespace JSP773.TriH
open JSP773.TriC0 JSP773.TriC1 JSP773.TriD
abbrev LevelB := Int × Int × Nat

def boundG (c : Cert) (lf lg : LevelB) := c.w - lf.2.2 - lg.2.2 - 1

def boundedAt (c : Cert) (S T : SideG) (lf lg : LevelB) : Bool :=
  let table := expandAll true c.shF c.shG (boundG c lf lg) c.jets
  (blocksGPair c S T lf lg).all fun b =>
    if b.2.2.1 < lf.2.2 ∨ b.2.2.2 < lg.2.2 then true
    else blockOKGen c S T table b

def boundedIdx (c : Cert) (S T : SideG) (i j : Nat) :=
  boundedAt c S T (S.levs.getD i (0,0,0)) (T.levs.getD j (0,0,0))

def BoundedMarks (c : Cert) (S T : SideG) : Prop :=
  ∀ i, i < S.levs.length → ∀ j, j < T.levs.length → boundedIdx c S T i j = true

end JSP773.TriH
