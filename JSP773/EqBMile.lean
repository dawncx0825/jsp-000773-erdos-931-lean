import JSP773.Interface
import JSP773.OnePoleEqual
import JSP773.OnePoleStrict
import JSP773.AffineExclusion
import JSP773.EqBAM4
import JSP773.EqBAM1
import JSP773.EqBAM2
import JSP773.EqBAM3

/-!
# Milestones (statements frozen in `INTERFACE-BC.md` §1)

Appendix A §3–§5 for equal lengths (one pole), Appendix A for two poles, power separation for two
poles, and the two-pole lower degree bound. The proofs live in `EqBA*.lean`; this file only
collects the frozen statements.
-/

noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

/-- Appendix A §4 (+ §5), equal lengths, one pole: `(k-1) deg G < k deg F`. -/
theorem OnePoleData.strict_degree_bound_equal {k : ℕ} (hk : 3 ≤ k) (D : OnePoleData k k) :
    (k - 1) * D.G.natDegree < k * D.F.natDegree :=
  EqB.onePole_strict_degree_bound_equal hk D

/-- Appendix A, two poles (`|I| = 2`): `(ℓ-1) n < k m` on the per-pole orders. -/
theorem TwoPoleData.strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) : (ℓ - 1) * D.n < k * D.m :=
  EqB.twoPole_strict_degree_bound hℓ hk D

/-- Power separation, two poles: the per-pole orders differ. -/
theorem TwoPoleData.not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k)
    (D : TwoPoleData k ℓ) (h : D.m = D.n) : False :=
  EqB.twoPole_not_equal_degree hℓ hk D h

/-- Lower bound, two poles (count of marked points): `(k-1) m ≤ ℓ n`. -/
theorem TwoPoleData.lower_degree_bound {k ℓ : ℕ} (D : TwoPoleData k ℓ) :
    (k - 1) * D.m ≤ ℓ * D.n :=
  EqB.twoPole_lower_degree_bound D

end JSP773
