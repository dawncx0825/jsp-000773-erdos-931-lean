import JSP773.TriC4Base
import JSP773.Cert.TriC4TabOKLow_0
import JSP773.Cert.TriC4TabOKLow_1
import JSP773.Cert.TriC4TabOKLow_2
import JSP773.Cert.TriC4TabOKLow_3
import JSP773.Cert.TriC4TabOKLow_4
import JSP773.Cert.TriC4TabOKLow_5
import JSP773.Cert.TriC4TabOKLow_6
import JSP773.Cert.TriC4TabOKLow_7
import JSP773.Cert.TriC4TabOKLow_8
import JSP773.Cert.TriC4TabOKLow_9
import JSP773.Cert.TriC4TabOKLow_10
import JSP773.Cert.TriC4TabOKLow_11
import JSP773.Cert.TriC4TabOKLow_12
import JSP773.Cert.TriC4TabOKLow_13
import JSP773.Cert.TriC4TabOKLow_14
import JSP773.Cert.TriC4TabOKLow_15
import JSP773.Cert.TriC4TabOKLow_16
import JSP773.Cert.TriC4TabOKLow_17
import JSP773.Cert.TriC4TabOKLow_18
import JSP773.Cert.TriC4TabOKLow_19
import JSP773.Cert.TriC4TabOKLow_20
import JSP773.Cert.TriC4TabOKLow_21
import JSP773.Cert.TriC4TabOKLow_22
import JSP773.Cert.TriC4TabOKLow_23
import JSP773.Cert.TriC4TabOKLow_24
import JSP773.Cert.TriC4TabOKLow_25
import JSP773.Cert.TriC4BlkLow_0
import JSP773.Cert.TriC4BlkLow_1
import JSP773.Cert.TriC4BlkLow_2
import JSP773.Cert.TriC4BlkLow_3
import JSP773.Cert.TriC4BlkLow_4
import JSP773.Cert.TriC4BlkLow_5
import JSP773.Cert.TriC4BlkLow_6
import JSP773.Cert.TriC4BlkLow_7
import JSP773.Cert.TriC4BlkLow_8
import JSP773.Cert.TriC4BlkLow_9
import JSP773.Cert.TriC4BlkLow_10
import JSP773.Cert.TriC4BlkLow_11
import JSP773.Cert.TriC4BlkLow_12
import JSP773.Cert.TriC4BlkLow_13
import JSP773.Cert.TriC4BlkLow_14
import JSP773.Cert.TriC4BlkLow_15
import JSP773.Cert.TriC4BlkLow_16
import JSP773.Cert.TriC4BlkLow_17
import JSP773.Cert.TriC4BlkLow_18
import JSP773.Cert.TriC4BlkLow_19
import JSP773.Cert.TriC4BlkLow_20
import JSP773.Cert.TriC4BlkLow_21
import JSP773.Cert.TriC4BlkLow_22
import JSP773.Cert.TriC4BlkLow_23
import JSP773.Cert.TriC4BlkLow_24
import JSP773.Cert.TriC4BlkLow_25
import JSP773.Cert.TriC4BlkLow_26
import JSP773.Cert.TriC4BlkLow_27
import JSP773.Cert.TriC4BlkLow_28
import JSP773.Cert.TriC4BlkLow_29
import JSP773.Cert.TriC4BlkLow_30
import JSP773.Cert.TriC4BlkLow_31
import JSP773.Cert.TriC4BlkLow_32
import JSP773.Cert.TriC4BlkLow_33
import JSP773.Cert.TriC4BlkLow_34
import JSP773.Cert.TriC4BlkLow_35
import JSP773.Cert.TriC4BlkLow_36
import JSP773.Cert.TriC4BlkLow_37

/-!
# Appendix C (k = ℓ = 3): the full `marks` replay of `triple-low` (task T15)

The components of the replay, glued back together:

* `tabOK_low` — the hoisted expansion table really is `expandAll` at the truncation
  `capT = 11`, from 148 kernel-checked slices (`JSP773.Cert.TriC4TabOKLow_*`);
* `cleared_low` — every one of the 612 blocks of `JSP773.TriC1.blockList` passes, from
  81 direct slices and seven blocks partitioned by label (`JSP773.Cert.TriC4BlkLow_*`);
* `certWF_low` — the well-formedness premise, which is what keeps the key packing injective and
  the block check non-vacuous.

`marks_low` is what the main development (`JSP773.TriC2*`) consumes: the vanishing of every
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
theorem certWF_low : certWF certLow = true := by decide +kernel

set_option maxRecDepth 8000000 in
/-- The hoisted expansion table of `triple-low`, glued from its 148 kernel-checked slices. -/
theorem tabOK_low : LtabLow = expandAll true certLow.shF certLow.shG 11 certLow.jets := by
  have h0 := tabOKLow_0
  have h1 := tab_step (N := 74) rfl h0 tabOKLow_1
  have h2 := tab_step (N := 88) rfl h1 tabOKLow_2
  have h3 := tab_step (N := 97) rfl h2 tabOKLow_3
  have h4 := tab_step (N := 110) rfl h3 tabOKLow_4
  have h5 := tab_step (N := 121) rfl h4 tabOKLow_5
  have h6 := tab_step (N := 129) rfl h5 tabOKLow_6
  have h7 := tab_step (N := 135) rfl h6 tabOKLow_7
  have h8 := tab_step (N := 141) rfl h7 tabOKLow_8
  have h9 := tab_step (N := 147) rfl h8 tabOKLow_9
  have h10 := tab_step (N := 154) rfl h9 tabOKLow_10
  have h11 := tab_step (N := 160) rfl h10 tabOKLow_11
  have h12 := tab_step (N := 168) rfl h11 tabOKLow_12
  have h13 := tab_step (N := 174) rfl h12 tabOKLow_13
  have h14 := tab_step (N := 179) rfl h13 tabOKLow_14
  have h15 := tab_step (N := 183) rfl h14 tabOKLow_15
  have h16 := tab_step (N := 187) rfl h15 tabOKLow_16
  have h17 := tab_step (N := 191) rfl h16 tabOKLow_17
  have h18 := tab_step (N := 194) rfl h17 tabOKLow_18
  have h19 := tab_step (N := 198) rfl h18 tabOKLow_19
  have h20 := tab_step (N := 201) rfl h19 tabOKLow_20
  have h21 := tab_step (N := 205) rfl h20 tabOKLow_21
  have h22 := tab_step (N := 207) rfl h21 tabOKLow_22
  have h23 := tab_step (N := 210) rfl h22 tabOKLow_23
  have h24 := tab_step (N := 213) rfl h23 tabOKLow_24
  have h25 := tab_step (N := 218) rfl h24 tabOKLow_25
  have h26 := tab_step (N := 222) rfl h25 tabOKLow_26
  have h27 := tab_step (N := 226) rfl h26 tabOKLow_27
  have h28 := tab_step (N := 230) rfl h27 tabOKLow_28
  have h29 := tab_step (N := 233) rfl h28 tabOKLow_29
  have h30 := tab_step (N := 237) rfl h29 tabOKLow_30
  have h31 := tab_step (N := 239) rfl h30 tabOKLow_31
  have h32 := tab_step (N := 242) rfl h31 tabOKLow_32
  have h33 := tab_step (N := 246) rfl h32 tabOKLow_33
  have h34 := tab_step (N := 248) rfl h33 tabOKLow_34
  have h35 := tab_step (N := 251) rfl h34 tabOKLow_35
  have h36 := tab_step (N := 254) rfl h35 tabOKLow_36
  have h37 := tab_step (N := 256) rfl h36 tabOKLow_37
  have h38 := tab_step (N := 257) rfl h37 tabOKLow_38
  have h39 := tab_step (N := 258) rfl h38 tabOKLow_39
  have h40 := tab_step (N := 259) rfl h39 tabOKLow_40
  have h41 := tab_step (N := 260) rfl h40 tabOKLow_41
  have h42 := tab_step (N := 261) rfl h41 tabOKLow_42
  have h43 := tab_step (N := 263) rfl h42 tabOKLow_43
  have h44 := tab_step (N := 264) rfl h43 tabOKLow_44
  have h45 := tab_step (N := 266) rfl h44 tabOKLow_45
  have h46 := tab_step (N := 267) rfl h45 tabOKLow_46
  have h47 := tab_step (N := 268) rfl h46 tabOKLow_47
  have h48 := tab_step (N := 270) rfl h47 tabOKLow_48
  have h49 := tab_step (N := 272) rfl h48 tabOKLow_49
  have h50 := tab_step (N := 274) rfl h49 tabOKLow_50
  have h51 := tab_step (N := 277) rfl h50 tabOKLow_51
  have h52 := tab_step (N := 280) rfl h51 tabOKLow_52
  have h53 := tab_step (N := 282) rfl h52 tabOKLow_53
  have h54 := tab_step (N := 284) rfl h53 tabOKLow_54
  have h55 := tab_step (N := 287) rfl h54 tabOKLow_55
  have h56 := tab_step (N := 289) rfl h55 tabOKLow_56
  have h57 := tab_step (N := 291) rfl h56 tabOKLow_57
  have h58 := tab_step (N := 293) rfl h57 tabOKLow_58
  have h59 := tab_step (N := 296) rfl h58 tabOKLow_59
  have h60 := tab_step (N := 298) rfl h59 tabOKLow_60
  have h61 := tab_step (N := 299) rfl h60 tabOKLow_61
  have h62 := tab_step (N := 300) rfl h61 tabOKLow_62
  have h63 := tab_step (N := 301) rfl h62 tabOKLow_63
  have h64 := tab_step (N := 302) rfl h63 tabOKLow_64
  have h65 := tab_step (N := 303) rfl h64 tabOKLow_65
  have h66 := tab_step (N := 304) rfl h65 tabOKLow_66
  have h67 := tab_step (N := 305) rfl h66 tabOKLow_67
  have h68 := tab_step (N := 306) rfl h67 tabOKLow_68
  have h69 := tab_step (N := 307) rfl h68 tabOKLow_69
  have h70 := tab_step (N := 308) rfl h69 tabOKLow_70
  have h71 := tab_step (N := 309) rfl h70 tabOKLow_71
  have h72 := tab_step (N := 310) rfl h71 tabOKLow_72
  have h73 := tab_step (N := 311) rfl h72 tabOKLow_73
  have h74 := tab_step (N := 312) rfl h73 tabOKLow_74
  have h75 := tab_step (N := 313) rfl h74 tabOKLow_75
  have h76 := tab_step (N := 314) rfl h75 tabOKLow_76
  have h77 := tab_step (N := 315) rfl h76 tabOKLow_77
  have h78 := tab_step (N := 316) rfl h77 tabOKLow_78
  have h79 := tab_step (N := 317) rfl h78 tabOKLow_79
  have h80 := tab_step (N := 318) rfl h79 tabOKLow_80
  have h81 := tab_step (N := 319) rfl h80 tabOKLow_81
  have h82 := tab_step (N := 320) rfl h81 tabOKLow_82
  have h83 := tab_step (N := 321) rfl h82 tabOKLow_83
  have h84 := tab_step (N := 322) rfl h83 tabOKLow_84
  have h85 := tab_step (N := 323) rfl h84 tabOKLow_85
  have h86 := tab_step (N := 324) rfl h85 tabOKLow_86
  have h87 := tab_step (N := 325) rfl h86 tabOKLow_87
  have h88 := tab_step (N := 326) rfl h87 tabOKLow_88
  have h89 := tab_step (N := 328) rfl h88 tabOKLow_89
  have h90 := tab_step (N := 330) rfl h89 tabOKLow_90
  have h91 := tab_step (N := 332) rfl h90 tabOKLow_91
  have h92 := tab_step (N := 333) rfl h91 tabOKLow_92
  have h93 := tab_step (N := 334) rfl h92 tabOKLow_93
  have h94 := tab_step (N := 335) rfl h93 tabOKLow_94
  have h95 := tab_step (N := 336) rfl h94 tabOKLow_95
  have h96 := tab_step (N := 337) rfl h95 tabOKLow_96
  have h97 := tab_step (N := 338) rfl h96 tabOKLow_97
  have h98 := tab_step (N := 339) rfl h97 tabOKLow_98
  have h99 := tab_step (N := 340) rfl h98 tabOKLow_99
  have h100 := tab_step (N := 341) rfl h99 tabOKLow_100
  have h101 := tab_step (N := 342) rfl h100 tabOKLow_101
  have h102 := tab_step (N := 343) rfl h101 tabOKLow_102
  have h103 := tab_step (N := 344) rfl h102 tabOKLow_103
  have h104 := tab_step (N := 345) rfl h103 tabOKLow_104
  have h105 := tab_step (N := 346) rfl h104 tabOKLow_105
  have h106 := tab_step (N := 347) rfl h105 tabOKLow_106
  have h107 := tab_step (N := 348) rfl h106 tabOKLow_107
  have h108 := tab_step (N := 349) rfl h107 tabOKLow_108
  have h109 := tab_step (N := 350) rfl h108 tabOKLow_109
  have h110 := tab_step (N := 351) rfl h109 tabOKLow_110
  have h111 := tab_step (N := 352) rfl h110 tabOKLow_111
  have h112 := tab_step (N := 353) rfl h111 tabOKLow_112
  have h113 := tab_step (N := 354) rfl h112 tabOKLow_113
  have h114 := tab_step (N := 355) rfl h113 tabOKLow_114
  have h115 := tab_step (N := 356) rfl h114 tabOKLow_115
  have h116 := tab_step (N := 357) rfl h115 tabOKLow_116
  have h117 := tab_step (N := 358) rfl h116 tabOKLow_117
  have h118 := tab_step (N := 359) rfl h117 tabOKLow_118
  have h119 := tab_step (N := 360) rfl h118 tabOKLow_119
  have h120 := tab_step (N := 361) rfl h119 tabOKLow_120
  have h121 := tab_step (N := 362) rfl h120 tabOKLow_121
  have h122 := tab_step (N := 363) rfl h121 tabOKLow_122
  have h123 := tab_step (N := 364) rfl h122 tabOKLow_123
  have h124 := tab_step (N := 365) rfl h123 tabOKLow_124
  have h125 := tab_step (N := 366) rfl h124 tabOKLow_125
  have h126 := tab_step (N := 367) rfl h125 tabOKLow_126
  have h127 := tab_step (N := 368) rfl h126 tabOKLow_127
  have h128 := tab_step (N := 369) rfl h127 tabOKLow_128
  have h129 := tab_step (N := 370) rfl h128 tabOKLow_129
  have h130 := tab_step (N := 371) rfl h129 tabOKLow_130
  have h131 := tab_step (N := 372) rfl h130 tabOKLow_131
  have h132 := tab_step (N := 373) rfl h131 tabOKLow_132
  have h133 := tab_step (N := 374) rfl h132 tabOKLow_133
  have h134 := tab_step (N := 375) rfl h133 tabOKLow_134
  have h135 := tab_step (N := 376) rfl h134 tabOKLow_135
  have h136 := tab_step (N := 377) rfl h135 tabOKLow_136
  have h137 := tab_step (N := 378) rfl h136 tabOKLow_137
  have h138 := tab_step (N := 379) rfl h137 tabOKLow_138
  have h139 := tab_step (N := 380) rfl h138 tabOKLow_139
  have h140 := tab_step (N := 381) rfl h139 tabOKLow_140
  have h141 := tab_step (N := 382) rfl h140 tabOKLow_141
  have h142 := tab_step (N := 383) rfl h141 tabOKLow_142
  have h143 := tab_step (N := 384) rfl h142 tabOKLow_143
  have h144 := tab_step (N := 385) rfl h143 tabOKLow_144
  have h145 := tab_step (N := 386) rfl h144 tabOKLow_145
  have h146 := tab_step (N := 387) rfl h145 tabOKLow_146
  have h147 := tab_step (N := 388) rfl h146 tabOKLow_147
  exact tab_done (N := 388) h147 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000000 in
/-- Every low block has been checked for all admissible multiplicities and labels. -/
theorem cleared_low : ClearedList certLow (blockList certLow) := by
  have hc : 11 < certLow.w := by decide
  have h0 := (from_all certWF_low tabOK_low hc blkOKLow_0)
  have h1 := cleared_step (N := 50) rfl h0 (from_all certWF_low tabOK_low hc blkOKLow_1)
  have h2 := cleared_step (N := 51) rfl h1 (clearLow_2 certWF_low tabOK_low)
  have h3 := cleared_step (N := 52) rfl h2 (clearLow_3 certWF_low tabOK_low)
  have h4 := cleared_step (N := 53) rfl h3 (from_all certWF_low tabOK_low hc blkOKLow_4)
  have h5 := cleared_step (N := 54) rfl h4 (from_all certWF_low tabOK_low hc blkOKLow_5)
  have h6 := cleared_step (N := 56) rfl h5 (from_all certWF_low tabOK_low hc blkOKLow_6)
  have h7 := cleared_step (N := 64) rfl h6 (from_all certWF_low tabOK_low hc blkOKLow_7)
  have h8 := cleared_step (N := 65) rfl h7 (clearLow_8 certWF_low tabOK_low)
  have h9 := cleared_step (N := 66) rfl h8 (from_all certWF_low tabOK_low hc blkOKLow_9)
  have h10 := cleared_step (N := 67) rfl h9 (from_all certWF_low tabOK_low hc blkOKLow_10)
  have h11 := cleared_step (N := 68) rfl h10 (from_all certWF_low tabOK_low hc blkOKLow_11)
  have h12 := cleared_step (N := 77) rfl h11 (from_all certWF_low tabOK_low hc blkOKLow_12)
  have h13 := cleared_step (N := 78) rfl h12 (from_all certWF_low tabOK_low hc blkOKLow_13)
  have h14 := cleared_step (N := 79) rfl h13 (from_all certWF_low tabOK_low hc blkOKLow_14)
  have h15 := cleared_step (N := 80) rfl h14 (from_all certWF_low tabOK_low hc blkOKLow_15)
  have h16 := cleared_step (N := 89) rfl h15 (from_all certWF_low tabOK_low hc blkOKLow_16)
  have h17 := cleared_step (N := 90) rfl h16 (from_all certWF_low tabOK_low hc blkOKLow_17)
  have h18 := cleared_step (N := 91) rfl h17 (from_all certWF_low tabOK_low hc blkOKLow_18)
  have h19 := cleared_step (N := 100) rfl h18 (from_all certWF_low tabOK_low hc blkOKLow_19)
  have h20 := cleared_step (N := 101) rfl h19 (from_all certWF_low tabOK_low hc blkOKLow_20)
  have h21 := cleared_step (N := 110) rfl h20 (from_all certWF_low tabOK_low hc blkOKLow_21)
  have h22 := cleared_step (N := 119) rfl h21 (from_all certWF_low tabOK_low hc blkOKLow_22)
  have h23 := cleared_step (N := 146) rfl h22 (from_all certWF_low tabOK_low hc blkOKLow_23)
  have h24 := cleared_step (N := 181) rfl h23 (from_all certWF_low tabOK_low hc blkOKLow_24)
  have h25 := cleared_step (N := 203) rfl h24 (from_all certWF_low tabOK_low hc blkOKLow_25)
  have h26 := cleared_step (N := 204) rfl h25 (clearLow_26 certWF_low tabOK_low)
  have h27 := cleared_step (N := 205) rfl h26 (from_all certWF_low tabOK_low hc blkOKLow_27)
  have h28 := cleared_step (N := 206) rfl h27 (from_all certWF_low tabOK_low hc blkOKLow_28)
  have h29 := cleared_step (N := 207) rfl h28 (from_all certWF_low tabOK_low hc blkOKLow_29)
  have h30 := cleared_step (N := 208) rfl h29 (from_all certWF_low tabOK_low hc blkOKLow_30)
  have h31 := cleared_step (N := 211) rfl h30 (from_all certWF_low tabOK_low hc blkOKLow_31)
  have h32 := cleared_step (N := 217) rfl h31 (from_all certWF_low tabOK_low hc blkOKLow_32)
  have h33 := cleared_step (N := 218) rfl h32 (clearLow_33 certWF_low tabOK_low)
  have h34 := cleared_step (N := 219) rfl h33 (from_all certWF_low tabOK_low hc blkOKLow_34)
  have h35 := cleared_step (N := 220) rfl h34 (from_all certWF_low tabOK_low hc blkOKLow_35)
  have h36 := cleared_step (N := 222) rfl h35 (from_all certWF_low tabOK_low hc blkOKLow_36)
  have h37 := cleared_step (N := 230) rfl h36 (from_all certWF_low tabOK_low hc blkOKLow_37)
  have h38 := cleared_step (N := 231) rfl h37 (from_all certWF_low tabOK_low hc blkOKLow_38)
  have h39 := cleared_step (N := 232) rfl h38 (from_all certWF_low tabOK_low hc blkOKLow_39)
  have h40 := cleared_step (N := 233) rfl h39 (from_all certWF_low tabOK_low hc blkOKLow_40)
  have h41 := cleared_step (N := 242) rfl h40 (from_all certWF_low tabOK_low hc blkOKLow_41)
  have h42 := cleared_step (N := 243) rfl h41 (from_all certWF_low tabOK_low hc blkOKLow_42)
  have h43 := cleared_step (N := 247) rfl h42 (from_all certWF_low tabOK_low hc blkOKLow_43)
  have h44 := cleared_step (N := 253) rfl h43 (from_all certWF_low tabOK_low hc blkOKLow_44)
  have h45 := cleared_step (N := 255) rfl h44 (from_all certWF_low tabOK_low hc blkOKLow_45)
  have h46 := cleared_step (N := 263) rfl h45 (from_all certWF_low tabOK_low hc blkOKLow_46)
  have h47 := cleared_step (N := 273) rfl h46 (from_all certWF_low tabOK_low hc blkOKLow_47)
  have h48 := cleared_step (N := 306) rfl h47 (from_all certWF_low tabOK_low hc blkOKLow_48)
  have h49 := cleared_step (N := 341) rfl h48 (from_all certWF_low tabOK_low hc blkOKLow_49)
  have h50 := cleared_step (N := 370) rfl h49 (from_all certWF_low tabOK_low hc blkOKLow_50)
  have h51 := cleared_step (N := 371) rfl h50 (clearLow_51 certWF_low tabOK_low)
  have h52 := cleared_step (N := 372) rfl h51 (from_all certWF_low tabOK_low hc blkOKLow_52)
  have h53 := cleared_step (N := 373) rfl h52 (from_all certWF_low tabOK_low hc blkOKLow_53)
  have h54 := cleared_step (N := 374) rfl h53 (from_all certWF_low tabOK_low hc blkOKLow_54)
  have h55 := cleared_step (N := 380) rfl h54 (from_all certWF_low tabOK_low hc blkOKLow_55)
  have h56 := cleared_step (N := 395) rfl h55 (from_all certWF_low tabOK_low hc blkOKLow_56)
  have h57 := cleared_step (N := 396) rfl h56 (from_all certWF_low tabOK_low hc blkOKLow_57)
  have h58 := cleared_step (N := 397) rfl h57 (from_all certWF_low tabOK_low hc blkOKLow_58)
  have h59 := cleared_step (N := 398) rfl h58 (from_all certWF_low tabOK_low hc blkOKLow_59)
  have h60 := cleared_step (N := 407) rfl h59 (from_all certWF_low tabOK_low hc blkOKLow_60)
  have h61 := cleared_step (N := 416) rfl h60 (from_all certWF_low tabOK_low hc blkOKLow_61)
  have h62 := cleared_step (N := 417) rfl h61 (from_all certWF_low tabOK_low hc blkOKLow_62)
  have h63 := cleared_step (N := 418) rfl h62 (from_all certWF_low tabOK_low hc blkOKLow_63)
  have h64 := cleared_step (N := 430) rfl h63 (from_all certWF_low tabOK_low hc blkOKLow_64)
  have h65 := cleared_step (N := 434) rfl h64 (from_all certWF_low tabOK_low hc blkOKLow_65)
  have h66 := cleared_step (N := 446) rfl h65 (from_all certWF_low tabOK_low hc blkOKLow_66)
  have h67 := cleared_step (N := 457) rfl h66 (from_all certWF_low tabOK_low hc blkOKLow_67)
  have h68 := cleared_step (N := 492) rfl h67 (from_all certWF_low tabOK_low hc blkOKLow_68)
  have h69 := cleared_step (N := 523) rfl h68 (from_all certWF_low tabOK_low hc blkOKLow_69)
  have h70 := cleared_step (N := 524) rfl h69 (clearLow_70 certWF_low tabOK_low)
  have h71 := cleared_step (N := 525) rfl h70 (from_all certWF_low tabOK_low hc blkOKLow_71)
  have h72 := cleared_step (N := 526) rfl h71 (from_all certWF_low tabOK_low hc blkOKLow_72)
  have h73 := cleared_step (N := 527) rfl h72 (from_all certWF_low tabOK_low hc blkOKLow_73)
  have h74 := cleared_step (N := 528) rfl h73 (from_all certWF_low tabOK_low hc blkOKLow_74)
  have h75 := cleared_step (N := 533) rfl h74 (from_all certWF_low tabOK_low hc blkOKLow_75)
  have h76 := cleared_step (N := 548) rfl h75 (from_all certWF_low tabOK_low hc blkOKLow_76)
  have h77 := cleared_step (N := 549) rfl h76 (from_all certWF_low tabOK_low hc blkOKLow_77)
  have h78 := cleared_step (N := 550) rfl h77 (from_all certWF_low tabOK_low hc blkOKLow_78)
  have h79 := cleared_step (N := 551) rfl h78 (from_all certWF_low tabOK_low hc blkOKLow_79)
  have h80 := cleared_step (N := 554) rfl h79 (from_all certWF_low tabOK_low hc blkOKLow_80)
  have h81 := cleared_step (N := 569) rfl h80 (from_all certWF_low tabOK_low hc blkOKLow_81)
  have h82 := cleared_step (N := 570) rfl h81 (from_all certWF_low tabOK_low hc blkOKLow_82)
  have h83 := cleared_step (N := 573) rfl h82 (from_all certWF_low tabOK_low hc blkOKLow_83)
  have h84 := cleared_step (N := 586) rfl h83 (from_all certWF_low tabOK_low hc blkOKLow_84)
  have h85 := cleared_step (N := 588) rfl h84 (from_all certWF_low tabOK_low hc blkOKLow_85)
  have h86 := cleared_step (N := 599) rfl h85 (from_all certWF_low tabOK_low hc blkOKLow_86)
  have h87 := cleared_step (N := 612) rfl h86 (from_all certWF_low tabOK_low hc blkOKLow_87)
  exact cleared_done (N := 612) h87 (by decide +kernel)

/-- **The `marks` certificate of `triple-low` (plan_C §1.4 step 4).**  Every coefficient of
`ϖ_f^X ϖ_g^Y S^{D₁} T^{D₂}` in `x^w J` whose weighted order falls below `w` vanishes, at every
level pair `(r, h)` and every pair of multiplicities `(p, q)`.  With plan_C §1.4 steps 1–3 and the
order filtration of plan_C §2.2 this is the regularity of `J` at a common marked point. -/
theorem marks_low (centF centG : Bool) (X Y p q : Nat) (D₁ D₂ : List Nat)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (htr : p * X + q * Y + D₁.sum + D₂.sum < certLow.w) :
    specCoef certLow centF centG X Y p q D₁ D₂ = 0 :=
  cleared_low (centF,centG,X,Y) (mem_blockList hX hY (by
    have hXp : X ≤ p * X := Nat.le_mul_of_pos_left X hp
    have hYq : Y ≤ q * Y := Nat.le_mul_of_pos_left Y hq
    omega)) p q D₁ D₂ hX hY hp hq htr

#print axioms certWF_low
#print axioms tabOK_low
#print axioms cleared_low
#print axioms marks_low

end JSP773.TriC4
