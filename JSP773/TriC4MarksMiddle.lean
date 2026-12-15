import JSP773.TriC4Base
import JSP773.Cert.TriC4TabOKMiddle_0
import JSP773.Cert.TriC4TabOKMiddle_1
import JSP773.Cert.TriC4TabOKMiddle_2
import JSP773.Cert.TriC4TabOKMiddle_3
import JSP773.Cert.TriC4TabOKMiddle_4
import JSP773.Cert.TriC4TabOKMiddle_5
import JSP773.Cert.TriC4TabOKMiddle_6
import JSP773.Cert.TriC4TabOKMiddle_7
import JSP773.Cert.TriC4BlkMiddle_0
import JSP773.Cert.TriC4BlkMiddle_1
import JSP773.Cert.TriC4BlkMiddle_2
import JSP773.Cert.TriC4BlkMiddle_3
import JSP773.Cert.TriC4BlkMiddle_4
import JSP773.Cert.TriC4BlkMiddle_5
import JSP773.Cert.TriC4BlkMiddle_6
import JSP773.Cert.TriC4BlkMiddle_7
import JSP773.Cert.TriC4BlkMiddle_8
import JSP773.Cert.TriC4BlkMiddle_9
import JSP773.Cert.TriC4BlkMiddle_10
import JSP773.Cert.TriC4BlkMiddle_11
import JSP773.Cert.TriC4BlkMiddle_12
import JSP773.Cert.TriC4BlkMiddle_13
import JSP773.Cert.TriC4BlkMiddle_14
import JSP773.Cert.TriC4BlkMiddle_15
import JSP773.Cert.TriC4BlkMiddle_16
import JSP773.Cert.TriC4BlkMiddle_17
import JSP773.Cert.TriC4BlkMiddle_18
import JSP773.Cert.TriC4BlkMiddle_19
import JSP773.Cert.TriC4BlkMiddle_20
import JSP773.Cert.TriC4BlkMiddle_21
import JSP773.Cert.TriC4BlkMiddle_22
import JSP773.Cert.TriC4BlkMiddle_23
import JSP773.Cert.TriC4BlkMiddle_24
import JSP773.Cert.TriC4BlkMiddle_25
import JSP773.Cert.TriC4BlkMiddle_26
import JSP773.Cert.TriC4BlkMiddle_27
import JSP773.Cert.TriC4BlkMiddle_28
import JSP773.Cert.TriC4BlkMiddle_29
import JSP773.Cert.TriC4BlkMiddle_30
import JSP773.Cert.TriC4BlkMiddle_31
import JSP773.Cert.TriC4BlkMiddle_32
import JSP773.Cert.TriC4BlkMiddle_33
import JSP773.Cert.TriC4BlkMiddle_34
import JSP773.Cert.TriC4BlkMiddle_35
import JSP773.Cert.TriC4BlkMiddle_36

/-!
# Appendix C (k = ℓ = 3): the full `marks` replay of `triple-middle` (task T15)

The two halves of the replay, glued back together:

* `tabOK_middle` — the hoisted expansion table really is `expandAll` at the truncation
  `capT = 11`, from 39 kernel-checked slices (`JSP773.Cert.TriC4TabOKMiddle_*`);
* `marksOKA_middle` — every one of the 544 blocks of `JSP773.TriC1.blockList` passes, from
  100 kernel-checked slices (`JSP773.Cert.TriC4BlkMiddle_*`);
* `certWF_middle` — the well-formedness premise, which is what keeps the key packing injective and
  the block check non-vacuous.

`marks_middle` is what the main development (`JSP773.TriC2*`) consumes: the vanishing of every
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
theorem certWF_middle : certWF certMiddle = true := by decide +kernel

set_option maxRecDepth 8000000 in
/-- The hoisted expansion table of `triple-middle`, glued from its 39 kernel-checked slices. -/
theorem tabOK_middle : LtabMiddle = expandAll true certMiddle.shF certMiddle.shG 11 certMiddle.jets := by
  have h0 := tabOKMiddle_0
  have h1 := tab_step (N := 76) rfl h0 tabOKMiddle_1
  have h2 := tab_step (N := 88) rfl h1 tabOKMiddle_2
  have h3 := tab_step (N := 102) rfl h2 tabOKMiddle_3
  have h4 := tab_step (N := 113) rfl h3 tabOKMiddle_4
  have h5 := tab_step (N := 121) rfl h4 tabOKMiddle_5
  have h6 := tab_step (N := 128) rfl h5 tabOKMiddle_6
  have h7 := tab_step (N := 135) rfl h6 tabOKMiddle_7
  have h8 := tab_step (N := 143) rfl h7 tabOKMiddle_8
  have h9 := tab_step (N := 150) rfl h8 tabOKMiddle_9
  have h10 := tab_step (N := 155) rfl h9 tabOKMiddle_10
  have h11 := tab_step (N := 160) rfl h10 tabOKMiddle_11
  have h12 := tab_step (N := 165) rfl h11 tabOKMiddle_12
  have h13 := tab_step (N := 168) rfl h12 tabOKMiddle_13
  have h14 := tab_step (N := 172) rfl h13 tabOKMiddle_14
  have h15 := tab_step (N := 178) rfl h14 tabOKMiddle_15
  have h16 := tab_step (N := 183) rfl h15 tabOKMiddle_16
  have h17 := tab_step (N := 188) rfl h16 tabOKMiddle_17
  have h18 := tab_step (N := 192) rfl h17 tabOKMiddle_18
  have h19 := tab_step (N := 196) rfl h18 tabOKMiddle_19
  have h20 := tab_step (N := 198) rfl h19 tabOKMiddle_20
  have h21 := tab_step (N := 201) rfl h20 tabOKMiddle_21
  have h22 := tab_step (N := 203) rfl h21 tabOKMiddle_22
  have h23 := tab_step (N := 205) rfl h22 tabOKMiddle_23
  have h24 := tab_step (N := 207) rfl h23 tabOKMiddle_24
  have h25 := tab_step (N := 210) rfl h24 tabOKMiddle_25
  have h26 := tab_step (N := 214) rfl h25 tabOKMiddle_26
  have h27 := tab_step (N := 217) rfl h26 tabOKMiddle_27
  have h28 := tab_step (N := 219) rfl h27 tabOKMiddle_28
  have h29 := tab_step (N := 221) rfl h28 tabOKMiddle_29
  have h30 := tab_step (N := 223) rfl h29 tabOKMiddle_30
  have h31 := tab_step (N := 225) rfl h30 tabOKMiddle_31
  have h32 := tab_step (N := 227) rfl h31 tabOKMiddle_32
  have h33 := tab_step (N := 229) rfl h32 tabOKMiddle_33
  have h34 := tab_step (N := 231) rfl h33 tabOKMiddle_34
  have h35 := tab_step (N := 233) rfl h34 tabOKMiddle_35
  have h36 := tab_step (N := 235) rfl h35 tabOKMiddle_36
  have h37 := tab_step (N := 237) rfl h36 tabOKMiddle_37
  have h38 := tab_step (N := 238) rfl h37 tabOKMiddle_38
  exact tab_done (N := 238) h38 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000000 in
/-- The whole `marks` check of `triple-middle`, glued from its 100 kernel-checked slices. -/
theorem marksOKA_middle :
    marksOKA certMiddle true LtabMiddle 11 (blockList certMiddle) = true := by
  have h0 := blkOKMiddle_0
  have h1 := all_step (N := 47) rfl h0 blkOKMiddle_1
  have h2 := all_step (N := 48) rfl h1 blkOKMiddle_2
  have h3 := all_step (N := 49) rfl h2 blkOKMiddle_3
  have h4 := all_step (N := 50) rfl h3 blkOKMiddle_4
  have h5 := all_step (N := 51) rfl h4 blkOKMiddle_5
  have h6 := all_step (N := 59) rfl h5 blkOKMiddle_6
  have h7 := all_step (N := 60) rfl h6 blkOKMiddle_7
  have h8 := all_step (N := 61) rfl h7 blkOKMiddle_8
  have h9 := all_step (N := 62) rfl h8 blkOKMiddle_9
  have h10 := all_step (N := 63) rfl h9 blkOKMiddle_10
  have h11 := all_step (N := 64) rfl h10 blkOKMiddle_11
  have h12 := all_step (N := 71) rfl h11 blkOKMiddle_12
  have h13 := all_step (N := 72) rfl h12 blkOKMiddle_13
  have h14 := all_step (N := 73) rfl h13 blkOKMiddle_14
  have h15 := all_step (N := 74) rfl h14 blkOKMiddle_15
  have h16 := all_step (N := 75) rfl h15 blkOKMiddle_16
  have h17 := all_step (N := 77) rfl h16 blkOKMiddle_17
  have h18 := all_step (N := 82) rfl h17 blkOKMiddle_18
  have h19 := all_step (N := 83) rfl h18 blkOKMiddle_19
  have h20 := all_step (N := 84) rfl h19 blkOKMiddle_20
  have h21 := all_step (N := 85) rfl h20 blkOKMiddle_21
  have h22 := all_step (N := 87) rfl h21 blkOKMiddle_22
  have h23 := all_step (N := 92) rfl h22 blkOKMiddle_23
  have h24 := all_step (N := 93) rfl h23 blkOKMiddle_24
  have h25 := all_step (N := 94) rfl h24 blkOKMiddle_25
  have h26 := all_step (N := 95) rfl h25 blkOKMiddle_26
  have h27 := all_step (N := 101) rfl h26 blkOKMiddle_27
  have h28 := all_step (N := 102) rfl h27 blkOKMiddle_28
  have h29 := all_step (N := 103) rfl h28 blkOKMiddle_29
  have h30 := all_step (N := 109) rfl h29 blkOKMiddle_30
  have h31 := all_step (N := 110) rfl h30 blkOKMiddle_31
  have h32 := all_step (N := 116) rfl h31 blkOKMiddle_32
  have h33 := all_step (N := 122) rfl h32 blkOKMiddle_33
  have h34 := all_step (N := 141) rfl h33 blkOKMiddle_34
  have h35 := all_step (N := 178) rfl h34 blkOKMiddle_35
  have h36 := all_step (N := 183) rfl h35 blkOKMiddle_36
  have h37 := all_step (N := 184) rfl h36 blkOKMiddle_37
  have h38 := all_step (N := 185) rfl h37 blkOKMiddle_38
  have h39 := all_step (N := 186) rfl h38 blkOKMiddle_39
  have h40 := all_step (N := 187) rfl h39 blkOKMiddle_40
  have h41 := all_step (N := 188) rfl h40 blkOKMiddle_41
  have h42 := all_step (N := 196) rfl h41 blkOKMiddle_42
  have h43 := all_step (N := 197) rfl h42 blkOKMiddle_43
  have h44 := all_step (N := 198) rfl h43 blkOKMiddle_44
  have h45 := all_step (N := 199) rfl h44 blkOKMiddle_45
  have h46 := all_step (N := 202) rfl h45 blkOKMiddle_46
  have h47 := all_step (N := 208) rfl h46 blkOKMiddle_47
  have h48 := all_step (N := 209) rfl h47 blkOKMiddle_48
  have h49 := all_step (N := 210) rfl h48 blkOKMiddle_49
  have h50 := all_step (N := 211) rfl h49 blkOKMiddle_50
  have h51 := all_step (N := 214) rfl h50 blkOKMiddle_51
  have h52 := all_step (N := 219) rfl h51 blkOKMiddle_52
  have h53 := all_step (N := 220) rfl h52 blkOKMiddle_53
  have h54 := all_step (N := 223) rfl h53 blkOKMiddle_54
  have h55 := all_step (N := 229) rfl h54 blkOKMiddle_55
  have h56 := all_step (N := 230) rfl h55 blkOKMiddle_56
  have h57 := all_step (N := 235) rfl h56 blkOKMiddle_57
  have h58 := all_step (N := 240) rfl h57 blkOKMiddle_58
  have h59 := all_step (N := 246) rfl h58 blkOKMiddle_59
  have h60 := all_step (N := 253) rfl h59 blkOKMiddle_60
  have h61 := all_step (N := 269) rfl h60 blkOKMiddle_61
  have h62 := all_step (N := 306) rfl h61 blkOKMiddle_62
  have h63 := all_step (N := 331) rfl h62 blkOKMiddle_63
  have h64 := all_step (N := 332) rfl h63 blkOKMiddle_64
  have h65 := all_step (N := 333) rfl h64 blkOKMiddle_65
  have h66 := all_step (N := 334) rfl h65 blkOKMiddle_66
  have h67 := all_step (N := 335) rfl h66 blkOKMiddle_67
  have h68 := all_step (N := 336) rfl h67 blkOKMiddle_68
  have h69 := all_step (N := 352) rfl h68 blkOKMiddle_69
  have h70 := all_step (N := 354) rfl h69 blkOKMiddle_70
  have h71 := all_step (N := 355) rfl h70 blkOKMiddle_71
  have h72 := all_step (N := 356) rfl h71 blkOKMiddle_72
  have h73 := all_step (N := 357) rfl h72 blkOKMiddle_73
  have h74 := all_step (N := 359) rfl h73 blkOKMiddle_74
  have h75 := all_step (N := 373) rfl h74 blkOKMiddle_75
  have h76 := all_step (N := 374) rfl h75 blkOKMiddle_76
  have h77 := all_step (N := 375) rfl h76 blkOKMiddle_77
  have h78 := all_step (N := 377) rfl h77 blkOKMiddle_78
  have h79 := all_step (N := 388) rfl h78 blkOKMiddle_79
  have h80 := all_step (N := 389) rfl h79 blkOKMiddle_80
  have h81 := all_step (N := 391) rfl h80 blkOKMiddle_81
  have h82 := all_step (N := 400) rfl h81 blkOKMiddle_82
  have h83 := all_step (N := 412) rfl h82 blkOKMiddle_83
  have h84 := all_step (N := 449) rfl h83 blkOKMiddle_84
  have h85 := all_step (N := 468) rfl h84 blkOKMiddle_85
  have h86 := all_step (N := 469) rfl h85 blkOKMiddle_86
  have h87 := all_step (N := 470) rfl h86 blkOKMiddle_87
  have h88 := all_step (N := 471) rfl h87 blkOKMiddle_88
  have h89 := all_step (N := 474) rfl h88 blkOKMiddle_89
  have h90 := all_step (N := 489) rfl h89 blkOKMiddle_90
  have h91 := all_step (N := 491) rfl h90 blkOKMiddle_91
  have h92 := all_step (N := 492) rfl h91 blkOKMiddle_92
  have h93 := all_step (N := 495) rfl h92 blkOKMiddle_93
  have h94 := all_step (N := 508) rfl h93 blkOKMiddle_94
  have h95 := all_step (N := 510) rfl h94 blkOKMiddle_95
  have h96 := all_step (N := 512) rfl h95 blkOKMiddle_96
  have h97 := all_step (N := 522) rfl h96 blkOKMiddle_97
  have h98 := all_step (N := 528) rfl h97 blkOKMiddle_98
  have h99 := all_step (N := 544) rfl h98 blkOKMiddle_99
  exact all_done (N := 544) h99 (by decide +kernel)

/-- **The `marks` certificate of `triple-middle` (plan_C §1.4 step 4).**  Every coefficient of
`ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `x^w J` whose weighted order falls below `w` vanishes, at every
level pair `(r, h)` and every pair of multiplicities `(p, q)`.  With plan_C §1.4 steps 1–3 and the
order filtration of plan_C §2.2 this is the regularity of `J` at a common marked point. -/
theorem marks_middle (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < certMiddle.w) :
    specCoef certMiddle centF centG X Y p q D₁ D₂ = 0 :=
  marksA_sound certWF_middle tabOK_middle (by decide) marksOKA_middle centF centG X Y p q D₁ D₂
    hX hY hp hq (by simp) htr

#print axioms certWF_middle
#print axioms tabOK_middle
#print axioms marksOKA_middle
#print axioms marks_middle

end JSP773.TriC4
