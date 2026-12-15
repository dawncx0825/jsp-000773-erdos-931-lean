import JSP773.TriC7Excl
import JSP773.TriC7Owed

/-!
# Appendix C: two disjoint triples, `k = ℓ = 3`

The two frozen targets of `INTERFACE-BC.md` §1.  Both are a single application of
`JSP773.TriC7.onePole_empty_of` / `twoPole_empty_of` (`JSP773/TriC7Excl.lean`), which is
`JSP773.TriC2.exclusion_onePole` / `exclusion_twoPole` with

* the coordinate translation `f = F + 2` of plan_C §1.1 (`JSP773/TriC7Coord.lean`),
* the caller-side marked-point data of plan_C §1.4 (`JSP773/TriC7Mark.lean`),
* and the per-range certificate choice of plan_C §2.3 — `triple-low` on `(1, 5/4)`,
  `triple-middle` on `[5/4, 4/3]`, `triple-high` on `(4/3, 3/2)`, whose union is the range
  `ρ = n/m ∈ (1, 3/2)` that Appendix A's milestones `m < n` and `2n < 3m` force
  (`JSP773/TriC7Excl.lean`)

all discharged. The marked-point proofs and the two endpoint checks are
combined in TriC7Owed.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four JSP773.TriC0

/-- Appendix C: two disjoint triples, `k = ℓ = 3`, one pole. -/
theorem triples_onePole_isEmpty : IsEmpty (OnePoleData 3 3) :=
  TriC7.onePole_empty_of
    (TriC7.owed_marks certLow (Or.inl rfl)).1
    (TriC7.owed_marks certLow (Or.inl rfl)).2
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).1
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).2
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).1
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).2
    TriC7.owed_middle_ends

/-- Appendix C: two disjoint triples, `k = ℓ = 3`, two poles. -/
theorem triples_twoPole_isEmpty : IsEmpty (TwoPoleData 3 3) :=
  TriC7.twoPole_empty_of
    (TriC7.owed_marks certLow (Or.inl rfl)).1
    (TriC7.owed_marks certLow (Or.inl rfl)).2
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).1
    (TriC7.owed_marks certMiddle (Or.inr (Or.inl rfl))).2
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).1
    (TriC7.owed_marks certHigh (Or.inr (Or.inr rfl))).2
    TriC7.owed_middle_ends

#print axioms triples_onePole_isEmpty
#print axioms triples_twoPole_isEmpty

end JSP773

end
