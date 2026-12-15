import JSP773.Cert.EqB4Block_0_0_a
import JSP773.Cert.EqB4Block_0_0_b
import JSP773.Cert.EqB4Block_0_0_c
import JSP773.Cert.EqB4Block_0_0_d
import JSP773.Cert.EqB4Block_0_1_a
import JSP773.Cert.EqB4Block_0_1_b
import JSP773.Cert.EqB4Block_0_1_c
import JSP773.Cert.EqB4Block_0_1_d
import JSP773.Cert.EqB4Block_0_2_a
import JSP773.Cert.EqB4Block_0_2_b
import JSP773.Cert.EqB4Block_0_2_c
import JSP773.Cert.EqB4Block_0_2_d
import JSP773.Cert.EqB4Block_0_3_a
import JSP773.Cert.EqB4Block_0_3_b
import JSP773.Cert.EqB4Block_0_3_c
import JSP773.Cert.EqB4Block_0_3_d
import JSP773.Cert.EqB4Block_1_0_a
import JSP773.Cert.EqB4Block_1_0_b
import JSP773.Cert.EqB4Block_1_0_c
import JSP773.Cert.EqB4Block_1_0_d
import JSP773.Cert.EqB4Block_1_1_a
import JSP773.Cert.EqB4Block_1_1_b
import JSP773.Cert.EqB4Block_1_1_c
import JSP773.Cert.EqB4Block_1_1_d
import JSP773.Cert.EqB4Block_1_2_a
import JSP773.Cert.EqB4Block_1_2_b
import JSP773.Cert.EqB4Block_1_2_c
import JSP773.Cert.EqB4Block_1_2_d
import JSP773.Cert.EqB4Block_1_3_a
import JSP773.Cert.EqB4Block_1_3_b
import JSP773.Cert.EqB4Block_1_3_c
import JSP773.Cert.EqB4Block_1_3_d
import JSP773.Cert.EqB4Block_2_0_a
import JSP773.Cert.EqB4Block_2_0_b
import JSP773.Cert.EqB4Block_2_0_c
import JSP773.Cert.EqB4Block_2_0_d
import JSP773.Cert.EqB4Block_2_1_a
import JSP773.Cert.EqB4Block_2_1_b
import JSP773.Cert.EqB4Block_2_1_c
import JSP773.Cert.EqB4Block_2_1_d
import JSP773.Cert.EqB4Block_2_2_a
import JSP773.Cert.EqB4Block_2_2_b
import JSP773.Cert.EqB4Block_2_2_c
import JSP773.Cert.EqB4Block_2_2_d
import JSP773.Cert.EqB4Block_2_3_a
import JSP773.Cert.EqB4Block_2_3_b
import JSP773.Cert.EqB4Block_2_3_c
import JSP773.Cert.EqB4Block_2_3_d
import JSP773.Cert.EqB4Block_3_0_a
import JSP773.Cert.EqB4Block_3_0_b
import JSP773.Cert.EqB4Block_3_0_c
import JSP773.Cert.EqB4Block_3_0_d
import JSP773.Cert.EqB4Block_3_1_a
import JSP773.Cert.EqB4Block_3_1_b
import JSP773.Cert.EqB4Block_3_1_c
import JSP773.Cert.EqB4Block_3_1_d
import JSP773.Cert.EqB4Block_3_2_a
import JSP773.Cert.EqB4Block_3_2_b
import JSP773.Cert.EqB4Block_3_2_c
import JSP773.Cert.EqB4Block_3_2_d
import JSP773.Cert.EqB4Block_3_3_a
import JSP773.Cert.EqB4Block_3_3_b
import JSP773.Cert.EqB4Block_3_3_c
import JSP773.Cert.EqB4Block_3_3_d

namespace JSP773.EqB




/-- Level pair `(0, 0)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_0_0_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 0 0 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_0_0_a, blk_0_0_b, Bool.and_self]

/-- Level pair `(0, 0)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_0_0 : certOKAt 4 10 tbl4 0 0 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_0_0_p1, blk_0_0_c, blk_0_0_d, Bool.and_self]





/-- Level pair `(0, 1)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_0_1_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 0 1 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_0_1_a, blk_0_1_b, Bool.and_self]

/-- Level pair `(0, 1)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_0_1 : certOKAt 4 10 tbl4 0 1 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_0_1_p1, blk_0_1_c, blk_0_1_d, Bool.and_self]





/-- Level pair `(0, 2)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_0_2_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 0 2 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_0_2_a, blk_0_2_b, Bool.and_self]

/-- Level pair `(0, 2)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_0_2 : certOKAt 4 10 tbl4 0 2 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_0_2_p1, blk_0_2_c, blk_0_2_d, Bool.and_self]





/-- Level pair `(0, 3)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_0_3_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 0 3 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_0_3_a, blk_0_3_b, Bool.and_self]

/-- Level pair `(0, 3)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_0_3 : certOKAt 4 10 tbl4 0 3 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_0_3_p1, blk_0_3_c, blk_0_3_d, Bool.and_self]





/-- Level pair `(1, 0)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_1_0_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 0 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_1_0_a, blk_1_0_b, Bool.and_self]

/-- Level pair `(1, 0)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_1_0 : certOKAt 4 10 tbl4 1 0 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_1_0_p1, blk_1_0_c, blk_1_0_d, Bool.and_self]





/-- Level pair `(1, 1)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_1_1_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 1 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_1_1_a, blk_1_1_b, Bool.and_self]

/-- Level pair `(1, 1)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_1_1 : certOKAt 4 10 tbl4 1 1 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_1_1_p1, blk_1_1_c, blk_1_1_d, Bool.and_self]





/-- Level pair `(1, 2)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_1_2_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 2 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_1_2_a, blk_1_2_b, Bool.and_self]

/-- Level pair `(1, 2)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_1_2 : certOKAt 4 10 tbl4 1 2 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_1_2_p1, blk_1_2_c, blk_1_2_d, Bool.and_self]





/-- Level pair `(1, 3)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_1_3_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 1 3 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_1_3_a, blk_1_3_b, Bool.and_self]

/-- Level pair `(1, 3)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_1_3 : certOKAt 4 10 tbl4 1 3 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_1_3_p1, blk_1_3_c, blk_1_3_d, Bool.and_self]





/-- Level pair `(2, 0)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_2_0_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 2 0 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_2_0_a, blk_2_0_b, Bool.and_self]

/-- Level pair `(2, 0)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_2_0 : certOKAt 4 10 tbl4 2 0 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_2_0_p1, blk_2_0_c, blk_2_0_d, Bool.and_self]





/-- Level pair `(2, 1)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_2_1_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 2 1 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_2_1_a, blk_2_1_b, Bool.and_self]

/-- Level pair `(2, 1)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_2_1 : certOKAt 4 10 tbl4 2 1 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_2_1_p1, blk_2_1_c, blk_2_1_d, Bool.and_self]





/-- Level pair `(2, 2)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_2_2_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 2 2 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_2_2_a, blk_2_2_b, Bool.and_self]

/-- Level pair `(2, 2)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_2_2 : certOKAt 4 10 tbl4 2 2 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_2_2_p1, blk_2_2_c, blk_2_2_d, Bool.and_self]





/-- Level pair `(2, 3)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_2_3_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 2 3 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_2_3_a, blk_2_3_b, Bool.and_self]

/-- Level pair `(2, 3)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_2_3 : certOKAt 4 10 tbl4 2 3 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_2_3_p1, blk_2_3_c, blk_2_3_d, Bool.and_self]





/-- Level pair `(3, 0)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_3_0_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 3 0 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_3_0_a, blk_3_0_b, Bool.and_self]

/-- Level pair `(3, 0)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_3_0 : certOKAt 4 10 tbl4 3 0 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_3_0_p1, blk_3_0_c, blk_3_0_d, Bool.and_self]





/-- Level pair `(3, 1)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_3_1_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 3 1 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_3_1_a, blk_3_1_b, Bool.and_self]

/-- Level pair `(3, 1)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_3_1 : certOKAt 4 10 tbl4 3 1 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_3_1_p1, blk_3_1_c, blk_3_1_d, Bool.and_self]





/-- Level pair `(3, 2)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_3_2_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 3 2 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_3_2_a, blk_3_2_b, Bool.and_self]

/-- Level pair `(3, 2)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_3_2 : certOKAt 4 10 tbl4 3 2 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_3_2_p1, blk_3_2_c, blk_3_2_d, Bool.and_self]





/-- Level pair `(3, 3)`, local degree `p = 1`: blocks `a` and `b`. -/
private theorem blk_3_3_p1 : certBlkP 10 tbl4 (dPTab 4) (phiTab 4 10 (maxAB tbl4)) 3 3 1 = true := by
  rw [certBlkP_eq_blkQ, show List.range' 1 10 = 1 :: List.range' 2 9 from rfl]
  simp only [List.all_cons, blk_3_3_a, blk_3_3_b, Bool.and_self]

/-- Level pair `(3, 3)` of `tbl4_cert`: the four blocks, assembled. -/
private theorem tbl4_certAt_3_3 : certOKAt 4 10 tbl4 3 3 = true := by
  rw [certOKAt_eq_blkP, show List.range' 1 10 = 1 :: 2 :: List.range' 3 8 from rfl]
  simp only [List.all_cons, blk_3_3_p1, blk_3_3_c, blk_3_3_d, Bool.and_self]

/-- **Certificate (`decide +kernel`).** B §5.1, the local certificate at all 16 ordered level
pairs and all local degrees.  Replayed in 64 blocks of at most 200 equations; the block checks import EqBTable4. -/
theorem tbl4_cert : certOK 4 10 tbl4 = true := by
  rw [certOK, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.all_cons, List.all_nil, tbl4_certAt_0_0, tbl4_certAt_0_1, tbl4_certAt_0_2, tbl4_certAt_0_3,
    tbl4_certAt_1_0, tbl4_certAt_1_1, tbl4_certAt_1_2, tbl4_certAt_1_3,
    tbl4_certAt_2_0, tbl4_certAt_2_1, tbl4_certAt_2_2, tbl4_certAt_2_3,
    tbl4_certAt_3_0, tbl4_certAt_3_1, tbl4_certAt_3_2, tbl4_certAt_3_3,
    Bool.and_self]

#check tbl4_cert
#print axioms tbl4_cert
end JSP773.EqB
