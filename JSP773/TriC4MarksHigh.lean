import JSP773.TriC4Base
import JSP773.Cert.TriC4TabOKHigh_0
import JSP773.Cert.TriC4TabOKHigh_1
import JSP773.Cert.TriC4TabOKHigh_2
import JSP773.Cert.TriC4TabOKHigh_3
import JSP773.Cert.TriC4TabOKHigh_4
import JSP773.Cert.TriC4BlkHigh_0
import JSP773.Cert.TriC4BlkHigh_1
import JSP773.Cert.TriC4BlkHigh_2
import JSP773.Cert.TriC4BlkHigh_3
import JSP773.Cert.TriC4BlkHigh_4
import JSP773.Cert.TriC4BlkHigh_5
import JSP773.Cert.TriC4BlkHigh_6
import JSP773.Cert.TriC4BlkHigh_7
import JSP773.Cert.TriC4BlkHigh_8
import JSP773.Cert.TriC4BlkHigh_9
import JSP773.Cert.TriC4BlkHigh_10
import JSP773.Cert.TriC4BlkHigh_11
import JSP773.Cert.TriC4BlkHigh_12
import JSP773.Cert.TriC4BlkHigh_13
import JSP773.Cert.TriC4BlkHigh_14
import JSP773.Cert.TriC4BlkHigh_15

/-!
# Appendix C (k = ℓ = 3): the full `marks` replay of `triple-high` (task T15)

The two halves of the replay, glued back together:

* `tabOK_high` — the hoisted expansion table really is `expandAll` at the truncation
  `capT = 10`, from 21 kernel-checked slices (`JSP773.Cert.TriC4TabOKHigh_*`);
* `marksOKA_high` — every one of the 480 blocks of `JSP773.TriC1.blockList` passes, from
  59 kernel-checked slices (`JSP773.Cert.TriC4BlkHigh_*`);
* `certWF_high` — the well-formedness premise, which is what keeps the key packing injective and
  the block check non-vacuous.

`marks_high` is what the main development (`JSP773.TriC2*`) consumes: the vanishing of every
low-order coefficient of plan_C §1.4 step 4, at every level pair, every `X, Y ≥ 1`, every pair of
multiplicities and every label pair, with no side condition beyond the truncation inequality
(`p, q ≥ 1` and `p·X + q·Y + ΣD₁ + ΣD₂ < w` already force `X + Y < w`).
-/

namespace JSP773.TriC4

open JSP773.TriC0 JSP773.TriC1

set_option maxRecDepth 8000000 in
/-- **Certificate (`decide +kernel`).**  The well-formedness premise of the bridge
(`JSP773.TriC1Def.certWF`): base-`β` place values, row grouping aligned with the jets, bidegrees
and label ranges.  Without it the sort key `grp * 1024 + u₂ * 32 + v₂` can collide and a block can
pass vacuously, so it is a soundness premise and not a decoration. -/
theorem certWF_high : certWF certHigh = true := by decide +kernel

set_option maxRecDepth 8000000 in
/-- The hoisted expansion table of `triple-high`, glued from its 21 kernel-checked slices. -/
theorem tabOK_high : LtabHigh2 = expandAll true certHigh.shF certHigh.shG 10 certHigh.jets := by
  have h0 := tabOKHigh_0
  have h1 := tab_step (N := 79) rfl h0 tabOKHigh_1
  have h2 := tab_step (N := 96) rfl h1 tabOKHigh_2
  have h3 := tab_step (N := 109) rfl h2 tabOKHigh_3
  have h4 := tab_step (N := 118) rfl h3 tabOKHigh_4
  have h5 := tab_step (N := 128) rfl h4 tabOKHigh_5
  have h6 := tab_step (N := 137) rfl h5 tabOKHigh_6
  have h7 := tab_step (N := 145) rfl h6 tabOKHigh_7
  have h8 := tab_step (N := 151) rfl h7 tabOKHigh_8
  have h9 := tab_step (N := 156) rfl h8 tabOKHigh_9
  have h10 := tab_step (N := 163) rfl h9 tabOKHigh_10
  have h11 := tab_step (N := 169) rfl h10 tabOKHigh_11
  have h12 := tab_step (N := 174) rfl h11 tabOKHigh_12
  have h13 := tab_step (N := 178) rfl h12 tabOKHigh_13
  have h14 := tab_step (N := 181) rfl h13 tabOKHigh_14
  have h15 := tab_step (N := 184) rfl h14 tabOKHigh_15
  have h16 := tab_step (N := 189) rfl h15 tabOKHigh_16
  have h17 := tab_step (N := 193) rfl h16 tabOKHigh_17
  have h18 := tab_step (N := 196) rfl h17 tabOKHigh_18
  have h19 := tab_step (N := 199) rfl h18 tabOKHigh_19
  have h20 := tab_step (N := 203) rfl h19 tabOKHigh_20
  exact tab_done (N := 203) h20 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000000 in
/-- The whole `marks` check of `triple-high`, glued from its 59 kernel-checked slices. -/
theorem marksOKA_high :
    marksOKA certHigh true LtabHigh2 10 (blockList certHigh) = true := by
  have h0 := blkOKHigh_0
  have h1 := all_step (N := 45) rfl h0 blkOKHigh_1
  have h2 := all_step (N := 46) rfl h1 blkOKHigh_2
  have h3 := all_step (N := 47) rfl h2 blkOKHigh_3
  have h4 := all_step (N := 55) rfl h3 blkOKHigh_4
  have h5 := all_step (N := 56) rfl h4 blkOKHigh_5
  have h6 := all_step (N := 57) rfl h5 blkOKHigh_6
  have h7 := all_step (N := 58) rfl h6 blkOKHigh_7
  have h8 := all_step (N := 60) rfl h7 blkOKHigh_8
  have h9 := all_step (N := 66) rfl h8 blkOKHigh_9
  have h10 := all_step (N := 67) rfl h9 blkOKHigh_10
  have h11 := all_step (N := 68) rfl h10 blkOKHigh_11
  have h12 := all_step (N := 69) rfl h11 blkOKHigh_12
  have h13 := all_step (N := 76) rfl h12 blkOKHigh_13
  have h14 := all_step (N := 77) rfl h13 blkOKHigh_14
  have h15 := all_step (N := 78) rfl h14 blkOKHigh_15
  have h16 := all_step (N := 81) rfl h15 blkOKHigh_16
  have h17 := all_step (N := 86) rfl h16 blkOKHigh_17
  have h18 := all_step (N := 88) rfl h17 blkOKHigh_18
  have h19 := all_step (N := 94) rfl h18 blkOKHigh_19
  have h20 := all_step (N := 101) rfl h19 blkOKHigh_20
  have h21 := all_step (N := 117) rfl h20 blkOKHigh_21
  have h22 := all_step (N := 164) rfl h21 blkOKHigh_22
  have h23 := all_step (N := 165) rfl h22 blkOKHigh_23
  have h24 := all_step (N := 166) rfl h23 blkOKHigh_24
  have h25 := all_step (N := 167) rfl h24 blkOKHigh_25
  have h26 := all_step (N := 176) rfl h25 blkOKHigh_26
  have h27 := all_step (N := 177) rfl h26 blkOKHigh_27
  have h28 := all_step (N := 180) rfl h27 blkOKHigh_28
  have h29 := all_step (N := 187) rfl h28 blkOKHigh_29
  have h30 := all_step (N := 188) rfl h29 blkOKHigh_30
  have h31 := all_step (N := 191) rfl h30 blkOKHigh_31
  have h32 := all_step (N := 197) rfl h31 blkOKHigh_32
  have h33 := all_step (N := 199) rfl h32 blkOKHigh_33
  have h34 := all_step (N := 206) rfl h33 blkOKHigh_34
  have h35 := all_step (N := 210) rfl h34 blkOKHigh_35
  have h36 := all_step (N := 221) rfl h35 blkOKHigh_36
  have h37 := all_step (N := 252) rfl h36 blkOKHigh_37
  have h38 := all_step (N := 295) rfl h37 blkOKHigh_38
  have h39 := all_step (N := 296) rfl h38 blkOKHigh_39
  have h40 := all_step (N := 297) rfl h39 blkOKHigh_40
  have h41 := all_step (N := 298) rfl h40 blkOKHigh_41
  have h42 := all_step (N := 300) rfl h41 blkOKHigh_42
  have h43 := all_step (N := 316) rfl h42 blkOKHigh_43
  have h44 := all_step (N := 317) rfl h43 blkOKHigh_44
  have h45 := all_step (N := 318) rfl h44 blkOKHigh_45
  have h46 := all_step (N := 321) rfl h45 blkOKHigh_46
  have h47 := all_step (N := 334) rfl h46 blkOKHigh_47
  have h48 := all_step (N := 339) rfl h47 blkOKHigh_48
  have h49 := all_step (N := 354) rfl h48 blkOKHigh_49
  have h50 := all_step (N := 394) rfl h49 blkOKHigh_50
  have h51 := all_step (N := 416) rfl h50 blkOKHigh_51
  have h52 := all_step (N := 417) rfl h51 blkOKHigh_52
  have h53 := all_step (N := 420) rfl h52 blkOKHigh_53
  have h54 := all_step (N := 437) rfl h53 blkOKHigh_54
  have h55 := all_step (N := 439) rfl h54 blkOKHigh_55
  have h56 := all_step (N := 454) rfl h55 blkOKHigh_56
  have h57 := all_step (N := 466) rfl h56 blkOKHigh_57
  have h58 := all_step (N := 480) rfl h57 blkOKHigh_58
  exact all_done (N := 480) h58 (by decide +kernel)

/-- **The `marks` certificate of `triple-high` (plan_C §1.4 step 4).**  Every coefficient of
`ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `x^w J` whose weighted order falls below `w` vanishes, at every
level pair `(r, h)` and every pair of multiplicities `(p, q)`.  With plan_C §1.4 steps 1–3 and the
order filtration of plan_C §2.2 this is the regularity of `J` at a common marked point. -/
theorem marks_high (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < certHigh.w) :
    specCoef certHigh centF centG X Y p q D₁ D₂ = 0 :=
  marksA_sound certWF_high tabOK_high (by decide) marksOKA_high centF centG X Y p q D₁ D₂
    hX hY hp hq (by simp) htr

#print axioms certWF_high
#print axioms tabOK_high
#print axioms marksOKA_high
#print axioms marks_high

end JSP773.TriC4
