import JSP773.Cert.R1623Head
import JSP773.Cert.R1623B0
import JSP773.Cert.R1623B1
import JSP773.Cert.R1623B2
import JSP773.Cert.R1623B3
import JSP773.Cert.R1623B4
import JSP773.Cert.R1623B5
import JSP773.Cert.R1623B6
import JSP773.Cert.R1623B7
import JSP773.Cert.R1623B8
import JSP773.DRecord
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open JSP773.Comp JSP773.DCheck

/-- The nine blocks of 98 rows assemble into the certificate hypothesis. -/
theorem cert1623 : CertOK R0 46 NP QP := by
  refine ⟨h1623, ?_⟩
  rw [qlen1623]
  show ∀ idx < 882, rowChk R0 46 29 882 NP QP idx = true
  have c0 : ∀ i < 0, rowChk R0 46 29 882 NP QP i = true := cover_nil
  have c1 := cover_step' (lo := 0) (n := 98) (hi := 98) rfl c0
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_0)
  have c2 := cover_step' (lo := 98) (n := 98) (hi := 196) rfl c1
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_1)
  have c3 := cover_step' (lo := 196) (n := 98) (hi := 294) rfl c2
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_2)
  have c4 := cover_step' (lo := 294) (n := 98) (hi := 392) rfl c3
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_3)
  have c5 := cover_step' (lo := 392) (n := 98) (hi := 490) rfl c4
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_4)
  have c6 := cover_step' (lo := 490) (n := 98) (hi := 588) rfl c5
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_5)
  have c7 := cover_step' (lo := 588) (n := 98) (hi := 686) rfl c6
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_6)
  have c8 := cover_step' (lo := 686) (n := 98) (hi := 784) rfl c7
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_7)
  have c9 := cover_step' (lo := 784) (n := 98) (hi := 882) rfl c8
    (blockChk2_rows (by rw [dlen1623]; try omega) b1623_8)
  exact c9

open Polynomial JSP773.DSec1 in
/-- Record #1623 of `rank-intervals.json`: `k = 196, l = 3`, `deg g / deg f ∈ [289/3, 98)`. -/
theorem rec1623 {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg (R0.k - 1)) f (R0.k - 1 + 1) ∧ τ ∉ marksP (pg (R0.l - 1)) g (R0.l - 1 + 1)) ∨
      (τ ∈ marksP (pg (R0.l - 1)) g (R0.l - 1 + 1) ∧ τ ∉ marksP (pg (R0.k - 1)) f (R0.k - 1 + 1)) → τ = tstar)
    (hρL : (289 : ℤ) * f.natDegree ≤ g.natDegree * 3)
    (hρH : (g.natDegree : ℤ) * 1 < 98 * f.natDegree) : False := by
  classical
  exact record_no_relation (r := 2) (a := 94) (b := 2) cert1623 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hf hg hlone hρL hρH (fun h => absurd h (by decide))

#print axioms rec1623
