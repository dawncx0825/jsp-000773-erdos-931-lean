import JSP773.EqBBigOne
import JSP773.EqBBigTwo
import JSP773.EqBLow

/-!
# Appendix B: equal lengths `k = ℓ ≥ 4`

The two frozen targets of `INTERFACE-BC.md` §1.  Each is the union of two ranges:

* `4 ≤ k ≤ 6` — B §5, the three coefficient tables, through Theorem X (`EqBLow`);
* `7 ≤ k`     — B §§2–4, the cubic differential: for one pole through the cloud's
  `DSec1.no_relation_peilin` (`EqBBigOne`), for two poles through Theorem X (`EqBBigTwo`).

The summary theorem `equalLengths_isEmpty` of `INTERFACE-BC.md` §1 is **not** added here: it also
covers `k = 3`, which is Appendix C (`JSP773/Triples.lean`).
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four

/-- Appendix B: equal lengths `k = ℓ ≥ 4`, one pole. -/
theorem equalLengths_onePole_isEmpty {k : ℕ} (hk : 4 ≤ k) : IsEmpty (OnePoleData k k) := by
  rcases Nat.lt_or_ge k 7 with h | h
  · exact EqB.onePole_low hk (by omega)
  · exact EqB.onePole_ge7 h

/-- Appendix B: equal lengths `k = ℓ ≥ 4`, two poles. -/
theorem equalLengths_twoPole_isEmpty {k : ℕ} (hk : 4 ≤ k) : IsEmpty (TwoPoleData k k) := by
  rcases Nat.lt_or_ge k 7 with h | h
  · exact EqB.twoPole_low hk (by omega)
  · exact EqB.twoPole_ge7 h

end JSP773
