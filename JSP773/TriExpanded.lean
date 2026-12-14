import JSP773.TriBounded

/-! A shared, kernel-checked expansion for several level pairs. -/
namespace JSP773.TriH
open JSP773.TriC0 JSP773.TriC1 JSP773.TriD

theorem expand_append (f g : List Nat) (r : Nat) (a b : List Jet) :
    expandAll true f g r (a ++ b) =
      expandAll true f g r a ++ expandAll true f g r b := by
  induction a with
  | nil => rfl
  | cons j a ih => simp only [List.cons_append, expandAll, ih]

def tableAt (c : Cert) (S T : SideG) (lf lg : LevelB) (table : List (List Ent)) : Bool :=
  (blocksGPair c S T lf lg).all fun b =>
    if b.2.2.1 < lf.2.2 ∨ b.2.2.2 < lg.2.2 then true
    else blockOKGen c S T table b

theorem bounded_of_table (c : Cert) (S T : SideG) (i j r : Nat) (table : List (List Ent))
    (hcap : boundG c (S.levs.getD i (0,0,0)) (T.levs.getD j (0,0,0)) = r)
    (htab : expandAll true c.shF c.shG r c.jets = table)
    (ok : tableAt c S T (S.levs.getD i (0,0,0)) (T.levs.getD j (0,0,0)) table = true) :
    boundedIdx c S T i j = true := by
  rw [boundedIdx, boundedAt, hcap, htab]
  exact ok

end JSP773.TriH
