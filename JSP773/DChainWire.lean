/-
Appendix D, §4.1 — the wiring: for each of the 410 unequal-length pairs, its records'
exclusions give the pair's exclusion.

Machine-written by `gen_wire_lean.py`.  `wired_k_l` takes one exclusion per link — `RankExcl`
for a rank record, `SmallIdExcl` for a §5 identity — and the pair's slope bounds, and returns
`False`.  Nothing else is needed: the chain facts are `decide`d in `DChainData`, and each
link's slope condition is exactly the hypothesis its record's own theorem wants
(`recLink_covers_imp`, `srecLink_covers_pt`, `srecLink_covers_iv`).

So the step from "405 pairs" to "410 pairs" is here and in `DChainData`: the rank records
alone leave 7 open intervals and 43 cut points uncovered on 16 pairs and cover nothing at all
on 5 more, and the §5 identities fill exactly those.
-/
import JSP773.DChainData

namespace JSP773.DChain.Wire

open Polynomial JSP773.Comp JSP773.DSec1

/-- `(4,3)`: 13 links. -/
theorem wired_4_3 (E0 : SmallIdExcl ℂ Recs.s0)
    (E1 : SmallIdExcl ℂ Recs.s1)
    (E2 : SmallIdExcl ℂ Recs.s2)
    (E3 : SmallIdExcl ℂ Recs.s3)
    (E4 : SmallIdExcl ℂ Recs.s4)
    (E5 : SmallIdExcl ℂ Recs.s5)
    (E6 : SmallIdExcl ℂ Recs.s6)
    (E7 : SmallIdExcl ℂ Recs.s7)
    (E8 : SmallIdExcl ℂ Recs.s8)
    (E9 : SmallIdExcl ℂ Recs.s9)
    (E10 : SmallIdExcl ℂ Recs.s10)
    (E11 : SmallIdExcl ℂ Recs.s11)
    (E12 : SmallIdExcl ℂ Recs.s12)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 3) f 4 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 3) f 4) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 1 < 2 * f.natDegree) : False := by
  refine Data.excluded_4_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc
  · exact fun hc => smallId_no_relation E12 hf hg hlone hc

/-- `(5,3)`: 6 links. -/
theorem wired_5_3 (E0 : SmallIdExcl ℂ Recs.s13)
    (E1 : SmallIdExcl ℂ Recs.s14)
    (E2 : SmallIdExcl ℂ Recs.s15)
    (E3 : SmallIdExcl ℂ Recs.s16)
    (E4 : SmallIdExcl ℂ Recs.s17)
    (E5 : SmallIdExcl ℂ Recs.s18)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 4) f 5 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 4) f 5) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 5 * f.natDegree) : False := by
  refine Data.excluded_5_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc

/-- `(5,4)`: 5 links. -/
theorem wired_5_4 (E0 : SmallIdExcl ℂ Recs.s121)
    (E1 : SmallIdExcl ℂ Recs.s122)
    (E2 : SmallIdExcl ℂ Recs.s123)
    (E3 : SmallIdExcl ℂ Recs.s124)
    (E4 : SmallIdExcl ℂ Recs.s125)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 4) f 5 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 4) f 5) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 3 < 5 * f.natDegree) : False := by
  refine Data.excluded_5_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc

/-- `(6,3)`: 6 links. -/
theorem wired_6_3 (E0 : SmallIdExcl ℂ Recs.s19)
    (E1 : SmallIdExcl ℂ Recs.s20)
    (E2 : SmallIdExcl ℂ Recs.s21)
    (E3 : SmallIdExcl ℂ Recs.s22)
    (E4 : SmallIdExcl ℂ Recs.s23)
    (E5 : SmallIdExcl ℂ Recs.s24)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 5) f 6 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 5) f 6) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 3 * f.natDegree) : False := by
  refine Data.excluded_6_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc

/-- `(6,4)`: 14 links. -/
theorem wired_6_4 (E0 : SmallIdExcl ℂ Recs.s126)
    (E1 : RankExcl ℂ Recs.r0)
    (E2 : SmallIdExcl ℂ Recs.s127)
    (E3 : RankExcl ℂ Recs.r1)
    (E4 : SmallIdExcl ℂ Recs.s128)
    (E5 : SmallIdExcl ℂ Recs.s129)
    (E6 : SmallIdExcl ℂ Recs.s130)
    (E7 : SmallIdExcl ℂ Recs.s131)
    (E8 : SmallIdExcl ℂ Recs.s132)
    (E9 : SmallIdExcl ℂ Recs.s133)
    (E10 : SmallIdExcl ℂ Recs.s134)
    (E11 : SmallIdExcl ℂ Recs.s135)
    (E12 : SmallIdExcl ℂ Recs.s136)
    (E13 : SmallIdExcl ℂ Recs.s137)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 5) f 6 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 5) f 6) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 2 * f.natDegree) : False := by
  refine Data.excluded_6_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc
  · exact fun hc => smallId_no_relation E12 hf hg hlone hc
  · exact fun hc => smallId_no_relation E13 hf hg hlone hc

/-- `(6,5)`: 3 links. -/
theorem wired_6_5 (E0 : RankExcl ℂ Recs.r748)
    (E1 : RankExcl ℂ Recs.r749)
    (E2 : RankExcl ℂ Recs.r750)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 5) f 6 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 5) f 6) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 2 < 3 * f.natDegree) : False := by
  refine Data.excluded_6_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(7,3)`: 18 links. -/
theorem wired_7_3 (E0 : SmallIdExcl ℂ Recs.s25)
    (E1 : SmallIdExcl ℂ Recs.s26)
    (E2 : SmallIdExcl ℂ Recs.s27)
    (E3 : SmallIdExcl ℂ Recs.s28)
    (E4 : SmallIdExcl ℂ Recs.s29)
    (E5 : SmallIdExcl ℂ Recs.s30)
    (E6 : SmallIdExcl ℂ Recs.s31)
    (E7 : SmallIdExcl ℂ Recs.s32)
    (E8 : SmallIdExcl ℂ Recs.s33)
    (E9 : SmallIdExcl ℂ Recs.s34)
    (E10 : SmallIdExcl ℂ Recs.s35)
    (E11 : SmallIdExcl ℂ Recs.s36)
    (E12 : SmallIdExcl ℂ Recs.s37)
    (E13 : SmallIdExcl ℂ Recs.s38)
    (E14 : SmallIdExcl ℂ Recs.s39)
    (E15 : SmallIdExcl ℂ Recs.s40)
    (E16 : SmallIdExcl ℂ Recs.s41)
    (E17 : SmallIdExcl ℂ Recs.s42)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 6) f 7 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 6) f 7) → τ = tstar)
    (hlo : 2 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 7 * f.natDegree) : False := by
  refine Data.excluded_7_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc
  · exact fun hc => smallId_no_relation E12 hf hg hlone hc
  · exact fun hc => smallId_no_relation E13 hf hg hlone hc
  · exact fun hc => smallId_no_relation E14 hf hg hlone hc
  · exact fun hc => smallId_no_relation E15 hf hg hlone hc
  · exact fun hc => smallId_no_relation E16 hf hg hlone hc
  · exact fun hc => smallId_no_relation E17 hf hg hlone hc

/-- `(7,4)`: 10 links. -/
theorem wired_7_4 (E0 : SmallIdExcl ℂ Recs.s138)
    (E1 : RankExcl ℂ Recs.r2)
    (E2 : SmallIdExcl ℂ Recs.s139)
    (E3 : RankExcl ℂ Recs.r3)
    (E4 : SmallIdExcl ℂ Recs.s140)
    (E5 : RankExcl ℂ Recs.r4)
    (E6 : RankExcl ℂ Recs.r5)
    (E7 : RankExcl ℂ Recs.r6)
    (E8 : SmallIdExcl ℂ Recs.s141)
    (E9 : RankExcl ℂ Recs.r7)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 6) f 7 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 6) f 7) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 7 * f.natDegree) : False := by
  refine Data.excluded_7_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => rank_no_relation E9 hf hg hlone hc

/-- `(7,5)`: 5 links. -/
theorem wired_7_5 (E0 : RankExcl ℂ Recs.r751)
    (E1 : RankExcl ℂ Recs.r752)
    (E2 : RankExcl ℂ Recs.r753)
    (E3 : RankExcl ℂ Recs.r754)
    (E4 : RankExcl ℂ Recs.r755)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 6) f 7 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 6) f 7) → τ = tstar)
    (hlo : 6 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 7 * f.natDegree) : False := by
  refine Data.excluded_7_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(7,6)`: 2 links. -/
theorem wired_7_6 (E0 : RankExcl ℂ Recs.r876)
    (E1 : RankExcl ℂ Recs.r877)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 6) f 7 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 6) f 7) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 5 < 7 * f.natDegree) : False := by
  refine Data.excluded_7_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(8,3)`: 18 links. -/
theorem wired_8_3 (E0 : SmallIdExcl ℂ Recs.s43)
    (E1 : RankExcl ℂ Recs.r975)
    (E2 : SmallIdExcl ℂ Recs.s44)
    (E3 : SmallIdExcl ℂ Recs.s45)
    (E4 : SmallIdExcl ℂ Recs.s46)
    (E5 : SmallIdExcl ℂ Recs.s47)
    (E6 : SmallIdExcl ℂ Recs.s48)
    (E7 : SmallIdExcl ℂ Recs.s49)
    (E8 : SmallIdExcl ℂ Recs.s50)
    (E9 : SmallIdExcl ℂ Recs.s51)
    (E10 : SmallIdExcl ℂ Recs.s52)
    (E11 : SmallIdExcl ℂ Recs.s53)
    (E12 : SmallIdExcl ℂ Recs.s54)
    (E13 : SmallIdExcl ℂ Recs.s55)
    (E14 : SmallIdExcl ℂ Recs.s56)
    (E15 : SmallIdExcl ℂ Recs.s57)
    (E16 : SmallIdExcl ℂ Recs.s58)
    (E17 : SmallIdExcl ℂ Recs.s59)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 7) f 8 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 7) f 8) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 4 * f.natDegree) : False := by
  refine Data.excluded_8_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc
  · exact fun hc => smallId_no_relation E12 hf hg hlone hc
  · exact fun hc => smallId_no_relation E13 hf hg hlone hc
  · exact fun hc => smallId_no_relation E14 hf hg hlone hc
  · exact fun hc => smallId_no_relation E15 hf hg hlone hc
  · exact fun hc => smallId_no_relation E16 hf hg hlone hc
  · exact fun hc => smallId_no_relation E17 hf hg hlone hc

/-- `(8,4)`: 6 links. -/
theorem wired_8_4 (E0 : RankExcl ℂ Recs.r8)
    (E1 : RankExcl ℂ Recs.r9)
    (E2 : SmallIdExcl ℂ Recs.s142)
    (E3 : RankExcl ℂ Recs.r10)
    (E4 : RankExcl ℂ Recs.r11)
    (E5 : RankExcl ℂ Recs.r12)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 7) f 8 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 7) f 8) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 8 * f.natDegree) : False := by
  refine Data.excluded_8_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(8,5)`: 5 links. -/
theorem wired_8_5 (E0 : RankExcl ℂ Recs.r756)
    (E1 : RankExcl ℂ Recs.r757)
    (E2 : RankExcl ℂ Recs.r758)
    (E3 : RankExcl ℂ Recs.r759)
    (E4 : RankExcl ℂ Recs.r760)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 7) f 8 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 7) f 8) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 2 * f.natDegree) : False := by
  refine Data.excluded_8_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(8,6)`: 4 links. -/
theorem wired_8_6 (E0 : RankExcl ℂ Recs.r878)
    (E1 : RankExcl ℂ Recs.r879)
    (E2 : RankExcl ℂ Recs.r880)
    (E3 : RankExcl ℂ Recs.r881)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 7) f 8 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 7) f 8) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 8 * f.natDegree) : False := by
  refine Data.excluded_8_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(8,7)`: 2 links. -/
theorem wired_8_7 (E0 : RankExcl ℂ Recs.r942)
    (E1 : RankExcl ℂ Recs.r943)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 7) f 8 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 7) f 8) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 3 < 4 * f.natDegree) : False := by
  refine Data.excluded_8_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(9,3)`: 12 links. -/
theorem wired_9_3 (E0 : RankExcl ℂ Recs.r976)
    (E1 : RankExcl ℂ Recs.r977)
    (E2 : SmallIdExcl ℂ Recs.s60)
    (E3 : SmallIdExcl ℂ Recs.s61)
    (E4 : SmallIdExcl ℂ Recs.s62)
    (E5 : SmallIdExcl ℂ Recs.s63)
    (E6 : SmallIdExcl ℂ Recs.s64)
    (E7 : SmallIdExcl ℂ Recs.s65)
    (E8 : SmallIdExcl ℂ Recs.s66)
    (E9 : SmallIdExcl ℂ Recs.s67)
    (E10 : SmallIdExcl ℂ Recs.s68)
    (E11 : SmallIdExcl ℂ Recs.s69)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 9 * f.natDegree) : False := by
  refine Data.excluded_9_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc

/-- `(9,4)`: 7 links. -/
theorem wired_9_4 (E0 : SmallIdExcl ℂ Recs.s143)
    (E1 : RankExcl ℂ Recs.r13)
    (E2 : RankExcl ℂ Recs.r14)
    (E3 : RankExcl ℂ Recs.r15)
    (E4 : RankExcl ℂ Recs.r16)
    (E5 : RankExcl ℂ Recs.r17)
    (E6 : RankExcl ℂ Recs.r18)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : 2 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 3 * f.natDegree) : False := by
  refine Data.excluded_9_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(9,5)`: 3 links. -/
theorem wired_9_5 (E0 : RankExcl ℂ Recs.r761)
    (E1 : RankExcl ℂ Recs.r762)
    (E2 : RankExcl ℂ Recs.r763)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 9 * f.natDegree) : False := by
  refine Data.excluded_9_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(9,6)`: 3 links. -/
theorem wired_9_6 (E0 : RankExcl ℂ Recs.r882)
    (E1 : RankExcl ℂ Recs.r883)
    (E2 : RankExcl ℂ Recs.r884)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 9 * f.natDegree) : False := by
  refine Data.excluded_9_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(9,7)`: 3 links. -/
theorem wired_9_7 (E0 : RankExcl ℂ Recs.r944)
    (E1 : RankExcl ℂ Recs.r945)
    (E2 : RankExcl ℂ Recs.r946)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 2 < 3 * f.natDegree) : False := by
  refine Data.excluded_9_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(9,8)`: 1 links. -/
theorem wired_9_8 (E0 : RankExcl ℂ Recs.r961)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 8) f 9 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 8) f 9) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 7 < 9 * f.natDegree) : False := by
  refine Data.excluded_9_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc

/-- `(10,3)`: 18 links. -/
theorem wired_10_3 (E0 : SmallIdExcl ℂ Recs.s70)
    (E1 : RankExcl ℂ Recs.r978)
    (E2 : SmallIdExcl ℂ Recs.s71)
    (E3 : RankExcl ℂ Recs.r979)
    (E4 : SmallIdExcl ℂ Recs.s72)
    (E5 : RankExcl ℂ Recs.r980)
    (E6 : SmallIdExcl ℂ Recs.s73)
    (E7 : SmallIdExcl ℂ Recs.s74)
    (E8 : SmallIdExcl ℂ Recs.s75)
    (E9 : SmallIdExcl ℂ Recs.s76)
    (E10 : SmallIdExcl ℂ Recs.s77)
    (E11 : SmallIdExcl ℂ Recs.s78)
    (E12 : SmallIdExcl ℂ Recs.s79)
    (E13 : SmallIdExcl ℂ Recs.s80)
    (E14 : SmallIdExcl ℂ Recs.s81)
    (E15 : SmallIdExcl ℂ Recs.s82)
    (E16 : SmallIdExcl ℂ Recs.s83)
    (E17 : SmallIdExcl ℂ Recs.s84)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 5 * f.natDegree) : False := by
  refine Data.excluded_10_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => smallId_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc
  · exact fun hc => smallId_no_relation E12 hf hg hlone hc
  · exact fun hc => smallId_no_relation E13 hf hg hlone hc
  · exact fun hc => smallId_no_relation E14 hf hg hlone hc
  · exact fun hc => smallId_no_relation E15 hf hg hlone hc
  · exact fun hc => smallId_no_relation E16 hf hg hlone hc
  · exact fun hc => smallId_no_relation E17 hf hg hlone hc

/-- `(10,4)`: 3 links. -/
theorem wired_10_4 (E0 : RankExcl ℂ Recs.r19)
    (E1 : RankExcl ℂ Recs.r20)
    (E2 : RankExcl ℂ Recs.r21)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 10 * f.natDegree) : False := by
  refine Data.excluded_10_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(10,5)`: 3 links. -/
theorem wired_10_5 (E0 : RankExcl ℂ Recs.r764)
    (E1 : RankExcl ℂ Recs.r765)
    (E2 : RankExcl ℂ Recs.r766)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 5 * f.natDegree) : False := by
  refine Data.excluded_10_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(10,6)`: 3 links. -/
theorem wired_10_6 (E0 : RankExcl ℂ Recs.r885)
    (E1 : RankExcl ℂ Recs.r886)
    (E2 : RankExcl ℂ Recs.r887)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 2 * f.natDegree) : False := by
  refine Data.excluded_10_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(10,7)`: 2 links. -/
theorem wired_10_7 (E0 : RankExcl ℂ Recs.r947)
    (E1 : RankExcl ℂ Recs.r948)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 3 < 5 * f.natDegree) : False := by
  refine Data.excluded_10_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(10,8)`: 3 links. -/
theorem wired_10_8 (E0 : RankExcl ℂ Recs.r962)
    (E1 : RankExcl ℂ Recs.r963)
    (E2 : RankExcl ℂ Recs.r964)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 8) (hhi : (g.natDegree : Int) * 7 < 10 * f.natDegree) : False := by
  refine Data.excluded_10_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(10,9)`: 1 links. -/
theorem wired_10_9 (E0 : RankExcl ℂ Recs.r974)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 9) f 10 ∧ τ ∉ marksP (pg 8) g 9) ∨
      (τ ∈ marksP (pg 8) g 9 ∧ τ ∉ marksP (pg 9) f 10) → τ = tstar)
    (hlo : (f.natDegree : Int) < g.natDegree) (hhi : (g.natDegree : Int) * 4 < 5 * f.natDegree) : False := by
  refine Data.excluded_10_9 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc

/-- `(11,3)`: 25 links. -/
theorem wired_11_3 (E0 : RankExcl ℂ Recs.r981)
    (E1 : SmallIdExcl ℂ Recs.s85)
    (E2 : RankExcl ℂ Recs.r982)
    (E3 : SmallIdExcl ℂ Recs.s86)
    (E4 : RankExcl ℂ Recs.r983)
    (E5 : SmallIdExcl ℂ Recs.s87)
    (E6 : RankExcl ℂ Recs.r984)
    (E7 : SmallIdExcl ℂ Recs.s88)
    (E8 : RankExcl ℂ Recs.r985)
    (E9 : RankExcl ℂ Recs.r986)
    (E10 : SmallIdExcl ℂ Recs.s98)
    (E11 : RankExcl ℂ Recs.r987)
    (E12 : RankExcl ℂ Recs.r988)
    (E13 : SmallIdExcl ℂ Recs.s89)
    (E14 : RankExcl ℂ Recs.r989)
    (E15 : SmallIdExcl ℂ Recs.s90)
    (E16 : RankExcl ℂ Recs.r990)
    (E17 : SmallIdExcl ℂ Recs.s91)
    (E18 : RankExcl ℂ Recs.r991)
    (E19 : SmallIdExcl ℂ Recs.s92)
    (E20 : SmallIdExcl ℂ Recs.s93)
    (E21 : SmallIdExcl ℂ Recs.s94)
    (E22 : SmallIdExcl ℂ Recs.s95)
    (E23 : SmallIdExcl ℂ Recs.s96)
    (E24 : SmallIdExcl ℂ Recs.s97)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc
  · exact fun hc => rank_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => rank_no_relation E11 hf hg hlone hc
  · exact fun hc => rank_no_relation E12 hf hg hlone hc
  · exact fun hc => smallId_no_relation E13 hf hg hlone hc
  · exact fun hc => rank_no_relation E14 hf hg hlone hc
  · exact fun hc => smallId_no_relation E15 hf hg hlone hc
  · exact fun hc => rank_no_relation E16 hf hg hlone hc
  · exact fun hc => smallId_no_relation E17 hf hg hlone hc
  · exact fun hc => rank_no_relation E18 hf hg hlone hc
  · exact fun hc => smallId_no_relation E19 hf hg hlone hc
  · exact fun hc => smallId_no_relation E20 hf hg hlone hc
  · exact fun hc => smallId_no_relation E21 hf hg hlone hc
  · exact fun hc => smallId_no_relation E22 hf hg hlone hc
  · exact fun hc => smallId_no_relation E23 hf hg hlone hc
  · exact fun hc => smallId_no_relation E24 hf hg hlone hc

/-- `(11,4)`: 3 links. -/
theorem wired_11_4 (E0 : RankExcl ℂ Recs.r22)
    (E1 : RankExcl ℂ Recs.r23)
    (E2 : RankExcl ℂ Recs.r24)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(11,5)`: 3 links. -/
theorem wired_11_5 (E0 : RankExcl ℂ Recs.r767)
    (E1 : RankExcl ℂ Recs.r768)
    (E2 : RankExcl ℂ Recs.r769)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 2 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 4 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(11,6)`: 4 links. -/
theorem wired_11_6 (E0 : RankExcl ℂ Recs.r888)
    (E1 : RankExcl ℂ Recs.r889)
    (E2 : RankExcl ℂ Recs.r890)
    (E3 : RankExcl ℂ Recs.r891)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(11,7)`: 4 links. -/
theorem wired_11_7 (E0 : RankExcl ℂ Recs.r949)
    (E1 : RankExcl ℂ Recs.r950)
    (E2 : RankExcl ℂ Recs.r951)
    (E3 : RankExcl ℂ Recs.r952)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 6 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(11,8)`: 2 links. -/
theorem wired_11_8 (E0 : RankExcl ℂ Recs.r965)
    (E1 : RankExcl ℂ Recs.r966)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 10) f 11 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 10) f 11) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 7 < 11 * f.natDegree) : False := by
  refine Data.excluded_11_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(12,3)`: 9 links. -/
theorem wired_12_3 (E0 : RankExcl ℂ Recs.r992)
    (E1 : SmallIdExcl ℂ Recs.s99)
    (E2 : RankExcl ℂ Recs.r993)
    (E3 : RankExcl ℂ Recs.r994)
    (E4 : SmallIdExcl ℂ Recs.s100)
    (E5 : RankExcl ℂ Recs.r995)
    (E6 : RankExcl ℂ Recs.r996)
    (E7 : SmallIdExcl ℂ Recs.s102)
    (E8 : SmallIdExcl ℂ Recs.s101)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 6 * f.natDegree) : False := by
  refine Data.excluded_12_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc

/-- `(12,4)`: 3 links. -/
theorem wired_12_4 (E0 : RankExcl ℂ Recs.r25)
    (E1 : RankExcl ℂ Recs.r26)
    (E2 : RankExcl ℂ Recs.r27)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 4 * f.natDegree) : False := by
  refine Data.excluded_12_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(12,5)`: 2 links. -/
theorem wired_12_5 (E0 : RankExcl ℂ Recs.r770)
    (E1 : RankExcl ℂ Recs.r771)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 3 * f.natDegree) : False := by
  refine Data.excluded_12_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(12,6)`: 2 links. -/
theorem wired_12_6 (E0 : RankExcl ℂ Recs.r892)
    (E1 : RankExcl ℂ Recs.r893)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 12 * f.natDegree) : False := by
  refine Data.excluded_12_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(12,7)`: 2 links. -/
theorem wired_12_7 (E0 : RankExcl ℂ Recs.r953)
    (E1 : RankExcl ℂ Recs.r954)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 1 < 2 * f.natDegree) : False := by
  refine Data.excluded_12_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(12,8)`: 3 links. -/
theorem wired_12_8 (E0 : RankExcl ℂ Recs.r967)
    (E1 : RankExcl ℂ Recs.r968)
    (E2 : RankExcl ℂ Recs.r969)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 11) f 12 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 11) f 12) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 8) (hhi : (g.natDegree : Int) * 7 < 12 * f.natDegree) : False := by
  refine Data.excluded_12_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(13,3)`: 12 links. -/
theorem wired_13_3 (E0 : RankExcl ℂ Recs.r997)
    (E1 : RankExcl ℂ Recs.r998)
    (E2 : SmallIdExcl ℂ Recs.s103)
    (E3 : RankExcl ℂ Recs.r999)
    (E4 : SmallIdExcl ℂ Recs.s104)
    (E5 : RankExcl ℂ Recs.r1000)
    (E6 : SmallIdExcl ℂ Recs.s105)
    (E7 : RankExcl ℂ Recs.r1001)
    (E8 : SmallIdExcl ℂ Recs.s106)
    (E9 : SmallIdExcl ℂ Recs.s107)
    (E10 : SmallIdExcl ℂ Recs.s108)
    (E11 : SmallIdExcl ℂ Recs.s109)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 12) f 13 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 12) f 13) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 13 * f.natDegree) : False := by
  refine Data.excluded_13_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => smallId_no_relation E9 hf hg hlone hc
  · exact fun hc => smallId_no_relation E10 hf hg hlone hc
  · exact fun hc => smallId_no_relation E11 hf hg hlone hc

/-- `(13,4)`: 4 links. -/
theorem wired_13_4 (E0 : RankExcl ℂ Recs.r28)
    (E1 : RankExcl ℂ Recs.r29)
    (E2 : RankExcl ℂ Recs.r30)
    (E3 : RankExcl ℂ Recs.r31)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 12) f 13 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 12) f 13) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 13 * f.natDegree) : False := by
  refine Data.excluded_13_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(13,5)`: 3 links. -/
theorem wired_13_5 (E0 : RankExcl ℂ Recs.r772)
    (E1 : RankExcl ℂ Recs.r773)
    (E2 : RankExcl ℂ Recs.r774)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 12) f 13 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 12) f 13) → τ = tstar)
    (hlo : 12 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 13 * f.natDegree) : False := by
  refine Data.excluded_13_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(13,6)`: 2 links. -/
theorem wired_13_6 (E0 : RankExcl ℂ Recs.r894)
    (E1 : RankExcl ℂ Recs.r895)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 12) f 13 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 12) f 13) → τ = tstar)
    (hlo : 2 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 5 < 13 * f.natDegree) : False := by
  refine Data.excluded_13_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(13,7)`: 2 links. -/
theorem wired_13_7 (E0 : RankExcl ℂ Recs.r955)
    (E1 : RankExcl ℂ Recs.r956)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 12) f 13 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 12) f 13) → τ = tstar)
    (hlo : 12 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 6 < 13 * f.natDegree) : False := by
  refine Data.excluded_13_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(14,3)`: 11 links. -/
theorem wired_14_3 (E0 : RankExcl ℂ Recs.r1002)
    (E1 : RankExcl ℂ Recs.r1003)
    (E2 : SmallIdExcl ℂ Recs.s110)
    (E3 : RankExcl ℂ Recs.r1004)
    (E4 : SmallIdExcl ℂ Recs.s111)
    (E5 : RankExcl ℂ Recs.r1005)
    (E6 : SmallIdExcl ℂ Recs.s112)
    (E7 : RankExcl ℂ Recs.r1006)
    (E8 : SmallIdExcl ℂ Recs.s113)
    (E9 : RankExcl ℂ Recs.r1007)
    (E10 : RankExcl ℂ Recs.r1008)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 13) f 14 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 13) f 14) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 7 * f.natDegree) : False := by
  refine Data.excluded_14_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => smallId_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => smallId_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => smallId_no_relation E8 hf hg hlone hc
  · exact fun hc => rank_no_relation E9 hf hg hlone hc
  · exact fun hc => rank_no_relation E10 hf hg hlone hc

/-- `(14,4)`: 3 links. -/
theorem wired_14_4 (E0 : RankExcl ℂ Recs.r32)
    (E1 : RankExcl ℂ Recs.r33)
    (E2 : RankExcl ℂ Recs.r34)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 13) f 14 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 13) f 14) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 14 * f.natDegree) : False := by
  refine Data.excluded_14_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(14,5)`: 2 links. -/
theorem wired_14_5 (E0 : RankExcl ℂ Recs.r775)
    (E1 : RankExcl ℂ Recs.r776)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 13) f 14 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 13) f 14) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 7 * f.natDegree) : False := by
  refine Data.excluded_14_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(14,6)`: 3 links. -/
theorem wired_14_6 (E0 : RankExcl ℂ Recs.r896)
    (E1 : RankExcl ℂ Recs.r897)
    (E2 : RankExcl ℂ Recs.r898)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 13) f 14 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 13) f 14) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 14 * f.natDegree) : False := by
  refine Data.excluded_14_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(14,7)`: 2 links. -/
theorem wired_14_7 (E0 : RankExcl ℂ Recs.r957)
    (E1 : RankExcl ℂ Recs.r958)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 13) f 14 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 13) f 14) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 7) (hhi : (g.natDegree : Int) * 3 < 7 * f.natDegree) : False := by
  refine Data.excluded_14_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(15,3)`: 9 links. -/
theorem wired_15_3 (E0 : RankExcl ℂ Recs.r1009)
    (E1 : SmallIdExcl ℂ Recs.s114)
    (E2 : RankExcl ℂ Recs.r1010)
    (E3 : RankExcl ℂ Recs.r1011)
    (E4 : SmallIdExcl ℂ Recs.s115)
    (E5 : RankExcl ℂ Recs.r1012)
    (E6 : RankExcl ℂ Recs.r1013)
    (E7 : SmallIdExcl ℂ Recs.s116)
    (E8 : RankExcl ℂ Recs.r1014)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 14 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 15 * f.natDegree) : False := by
  refine Data.excluded_15_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => smallId_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => smallId_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(15,4)`: 3 links. -/
theorem wired_15_4 (E0 : RankExcl ℂ Recs.r35)
    (E1 : RankExcl ℂ Recs.r36)
    (E2 : RankExcl ℂ Recs.r37)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 5 * f.natDegree) : False := by
  refine Data.excluded_15_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(15,5)`: 2 links. -/
theorem wired_15_5 (E0 : RankExcl ℂ Recs.r777)
    (E1 : RankExcl ℂ Recs.r778)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 14 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 15 * f.natDegree) : False := by
  refine Data.excluded_15_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(15,6)`: 3 links. -/
theorem wired_15_6 (E0 : RankExcl ℂ Recs.r899)
    (E1 : RankExcl ℂ Recs.r900)
    (E2 : RankExcl ℂ Recs.r901)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 3 * f.natDegree) : False := by
  refine Data.excluded_15_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(15,7)`: 2 links. -/
theorem wired_15_7 (E0 : RankExcl ℂ Recs.r959)
    (E1 : RankExcl ℂ Recs.r960)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 6) g 7) ∨
      (τ ∈ marksP (pg 6) g 7 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 2 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 5 * f.natDegree) : False := by
  refine Data.excluded_15_7 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(15,8)`: 2 links. -/
theorem wired_15_8 (E0 : RankExcl ℂ Recs.r970)
    (E1 : RankExcl ℂ Recs.r971)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 14) f 15 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 14) f 15) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 7 < 15 * f.natDegree) : False := by
  refine Data.excluded_15_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(16,3)`: 7 links. -/
theorem wired_16_3 (E0 : RankExcl ℂ Recs.r1015)
    (E1 : RankExcl ℂ Recs.r1016)
    (E2 : RankExcl ℂ Recs.r1017)
    (E3 : RankExcl ℂ Recs.r1018)
    (E4 : RankExcl ℂ Recs.r1019)
    (E5 : SmallIdExcl ℂ Recs.s117)
    (E6 : RankExcl ℂ Recs.r1020)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 15) f 16 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 15) f 16) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 8 * f.natDegree) : False := by
  refine Data.excluded_16_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(16,4)`: 4 links. -/
theorem wired_16_4 (E0 : RankExcl ℂ Recs.r38)
    (E1 : RankExcl ℂ Recs.r39)
    (E2 : RankExcl ℂ Recs.r40)
    (E3 : RankExcl ℂ Recs.r41)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 15) f 16 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 15) f 16) → τ = tstar)
    (hlo : 15 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 16 * f.natDegree) : False := by
  refine Data.excluded_16_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(16,5)`: 1 links. -/
theorem wired_16_5 (E0 : RankExcl ℂ Recs.r779)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 15) f 16 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 15) f 16) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 4 * f.natDegree) : False := by
  refine Data.excluded_16_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc

/-- `(16,6)`: 3 links. -/
theorem wired_16_6 (E0 : RankExcl ℂ Recs.r902)
    (E1 : RankExcl ℂ Recs.r903)
    (E2 : RankExcl ℂ Recs.r904)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 15) f 16 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 15) f 16) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 5 < 16 * f.natDegree) : False := by
  refine Data.excluded_16_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(16,8)`: 2 links. -/
theorem wired_16_8 (E0 : RankExcl ℂ Recs.r972)
    (E1 : RankExcl ℂ Recs.r973)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 15) f 16 ∧ τ ∉ marksP (pg 7) g 8) ∨
      (τ ∈ marksP (pg 7) g 8 ∧ τ ∉ marksP (pg 15) f 16) → τ = tstar)
    (hlo : 15 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 8) (hhi : (g.natDegree : Int) * 7 < 16 * f.natDegree) : False := by
  refine Data.excluded_16_8 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(17,3)`: 7 links. -/
theorem wired_17_3 (E0 : RankExcl ℂ Recs.r1021)
    (E1 : RankExcl ℂ Recs.r1022)
    (E2 : RankExcl ℂ Recs.r1023)
    (E3 : SmallIdExcl ℂ Recs.s118)
    (E4 : RankExcl ℂ Recs.r1024)
    (E5 : RankExcl ℂ Recs.r1025)
    (E6 : RankExcl ℂ Recs.r1026)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 16) f 17 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 16) f 17) → τ = tstar)
    (hlo : 16 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 17 * f.natDegree) : False := by
  refine Data.excluded_17_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => smallId_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(17,4)`: 3 links. -/
theorem wired_17_4 (E0 : RankExcl ℂ Recs.r42)
    (E1 : RankExcl ℂ Recs.r43)
    (E2 : RankExcl ℂ Recs.r44)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 16) f 17 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 16) f 17) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 17 * f.natDegree) : False := by
  refine Data.excluded_17_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(17,5)`: 3 links. -/
theorem wired_17_5 (E0 : RankExcl ℂ Recs.r780)
    (E1 : RankExcl ℂ Recs.r781)
    (E2 : RankExcl ℂ Recs.r782)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 16) f 17 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 16) f 17) → τ = tstar)
    (hlo : 16 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 17 * f.natDegree) : False := by
  refine Data.excluded_17_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(17,6)`: 2 links. -/
theorem wired_17_6 (E0 : RankExcl ℂ Recs.r905)
    (E1 : RankExcl ℂ Recs.r906)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 16) f 17 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 16) f 17) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 17 * f.natDegree) : False := by
  refine Data.excluded_17_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(18,3)`: 7 links. -/
theorem wired_18_3 (E0 : RankExcl ℂ Recs.r1027)
    (E1 : RankExcl ℂ Recs.r1028)
    (E2 : RankExcl ℂ Recs.r1029)
    (E3 : RankExcl ℂ Recs.r1030)
    (E4 : RankExcl ℂ Recs.r1031)
    (E5 : SmallIdExcl ℂ Recs.s119)
    (E6 : RankExcl ℂ Recs.r1032)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 17) f 18 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 17) f 18) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 9 * f.natDegree) : False := by
  refine Data.excluded_18_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => smallId_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(18,4)`: 3 links. -/
theorem wired_18_4 (E0 : RankExcl ℂ Recs.r45)
    (E1 : RankExcl ℂ Recs.r46)
    (E2 : RankExcl ℂ Recs.r47)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 17) f 18 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 17) f 18) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 6 * f.natDegree) : False := by
  refine Data.excluded_18_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(18,5)`: 2 links. -/
theorem wired_18_5 (E0 : RankExcl ℂ Recs.r783)
    (E1 : RankExcl ℂ Recs.r784)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 17) f 18 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 17) f 18) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 9 * f.natDegree) : False := by
  refine Data.excluded_18_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(18,6)`: 2 links. -/
theorem wired_18_6 (E0 : RankExcl ℂ Recs.r907)
    (E1 : RankExcl ℂ Recs.r908)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 17) f 18 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 17) f 18) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 18 * f.natDegree) : False := by
  refine Data.excluded_18_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(19,3)`: 7 links. -/
theorem wired_19_3 (E0 : RankExcl ℂ Recs.r1033)
    (E1 : RankExcl ℂ Recs.r1034)
    (E2 : RankExcl ℂ Recs.r1035)
    (E3 : RankExcl ℂ Recs.r1036)
    (E4 : SmallIdExcl ℂ Recs.s120)
    (E5 : RankExcl ℂ Recs.r1037)
    (E6 : RankExcl ℂ Recs.r1038)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 18) f 19 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 18) f 19) → τ = tstar)
    (hlo : 6 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 19 * f.natDegree) : False := by
  refine Data.excluded_19_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => smallId_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(19,4)`: 4 links. -/
theorem wired_19_4 (E0 : RankExcl ℂ Recs.r48)
    (E1 : RankExcl ℂ Recs.r49)
    (E2 : RankExcl ℂ Recs.r50)
    (E3 : RankExcl ℂ Recs.r51)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 18) f 19 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 18) f 19) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 19 * f.natDegree) : False := by
  refine Data.excluded_19_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(19,5)`: 2 links. -/
theorem wired_19_5 (E0 : RankExcl ℂ Recs.r785)
    (E1 : RankExcl ℂ Recs.r786)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 18) f 19 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 18) f 19) → τ = tstar)
    (hlo : 18 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 19 * f.natDegree) : False := by
  refine Data.excluded_19_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(19,6)`: 3 links. -/
theorem wired_19_6 (E0 : RankExcl ℂ Recs.r909)
    (E1 : RankExcl ℂ Recs.r910)
    (E2 : RankExcl ℂ Recs.r911)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 18) f 19 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 18) f 19) → τ = tstar)
    (hlo : 3 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 5 < 19 * f.natDegree) : False := by
  refine Data.excluded_19_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(20,3)`: 6 links. -/
theorem wired_20_3 (E0 : RankExcl ℂ Recs.r1039)
    (E1 : RankExcl ℂ Recs.r1040)
    (E2 : RankExcl ℂ Recs.r1041)
    (E3 : RankExcl ℂ Recs.r1042)
    (E4 : RankExcl ℂ Recs.r1043)
    (E5 : RankExcl ℂ Recs.r1044)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 19) f 20 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 19) f 20) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 10 * f.natDegree) : False := by
  refine Data.excluded_20_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(20,4)`: 3 links. -/
theorem wired_20_4 (E0 : RankExcl ℂ Recs.r52)
    (E1 : RankExcl ℂ Recs.r53)
    (E2 : RankExcl ℂ Recs.r54)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 19) f 20 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 19) f 20) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 20 * f.natDegree) : False := by
  refine Data.excluded_20_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(20,5)`: 2 links. -/
theorem wired_20_5 (E0 : RankExcl ℂ Recs.r787)
    (E1 : RankExcl ℂ Recs.r788)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 19) f 20 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 19) f 20) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 5 * f.natDegree) : False := by
  refine Data.excluded_20_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(20,6)`: 2 links. -/
theorem wired_20_6 (E0 : RankExcl ℂ Recs.r912)
    (E1 : RankExcl ℂ Recs.r913)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 19) f 20 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 19) f 20) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 1 < 4 * f.natDegree) : False := by
  refine Data.excluded_20_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(21,3)`: 5 links. -/
theorem wired_21_3 (E0 : RankExcl ℂ Recs.r1045)
    (E1 : RankExcl ℂ Recs.r1046)
    (E2 : RankExcl ℂ Recs.r1047)
    (E3 : RankExcl ℂ Recs.r1048)
    (E4 : RankExcl ℂ Recs.r1049)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 20) f 21 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 20) f 21) → τ = tstar)
    (hlo : 20 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 21 * f.natDegree) : False := by
  refine Data.excluded_21_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(21,4)`: 2 links. -/
theorem wired_21_4 (E0 : RankExcl ℂ Recs.r55)
    (E1 : RankExcl ℂ Recs.r56)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 20) f 21 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 20) f 21) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 7 * f.natDegree) : False := by
  refine Data.excluded_21_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(21,5)`: 3 links. -/
theorem wired_21_5 (E0 : RankExcl ℂ Recs.r789)
    (E1 : RankExcl ℂ Recs.r790)
    (E2 : RankExcl ℂ Recs.r791)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 20) f 21 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 20) f 21) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 4 < 21 * f.natDegree) : False := by
  refine Data.excluded_21_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(21,6)`: 3 links. -/
theorem wired_21_6 (E0 : RankExcl ℂ Recs.r914)
    (E1 : RankExcl ℂ Recs.r915)
    (E2 : RankExcl ℂ Recs.r916)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 20) f 21 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 20) f 21) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 21 * f.natDegree) : False := by
  refine Data.excluded_21_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(22,3)`: 6 links. -/
theorem wired_22_3 (E0 : RankExcl ℂ Recs.r1050)
    (E1 : RankExcl ℂ Recs.r1051)
    (E2 : RankExcl ℂ Recs.r1052)
    (E3 : RankExcl ℂ Recs.r1053)
    (E4 : RankExcl ℂ Recs.r1054)
    (E5 : RankExcl ℂ Recs.r1055)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 21) f 22 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 21) f 22) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 11 * f.natDegree) : False := by
  refine Data.excluded_22_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(22,4)`: 5 links. -/
theorem wired_22_4 (E0 : RankExcl ℂ Recs.r57)
    (E1 : RankExcl ℂ Recs.r58)
    (E2 : RankExcl ℂ Recs.r59)
    (E3 : RankExcl ℂ Recs.r60)
    (E4 : RankExcl ℂ Recs.r61)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 21) f 22 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 21) f 22) → τ = tstar)
    (hlo : 21 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 22 * f.natDegree) : False := by
  refine Data.excluded_22_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(22,5)`: 3 links. -/
theorem wired_22_5 (E0 : RankExcl ℂ Recs.r792)
    (E1 : RankExcl ℂ Recs.r793)
    (E2 : RankExcl ℂ Recs.r794)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 21) f 22 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 21) f 22) → τ = tstar)
    (hlo : 21 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 11 * f.natDegree) : False := by
  refine Data.excluded_22_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(22,6)`: 2 links. -/
theorem wired_22_6 (E0 : RankExcl ℂ Recs.r917)
    (E1 : RankExcl ℂ Recs.r918)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 21) f 22 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 21) f 22) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 5 < 22 * f.natDegree) : False := by
  refine Data.excluded_22_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(23,3)`: 5 links. -/
theorem wired_23_3 (E0 : RankExcl ℂ Recs.r1056)
    (E1 : RankExcl ℂ Recs.r1057)
    (E2 : RankExcl ℂ Recs.r1058)
    (E3 : RankExcl ℂ Recs.r1059)
    (E4 : RankExcl ℂ Recs.r1060)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 22) f 23 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 22) f 23) → τ = tstar)
    (hlo : 22 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 23 * f.natDegree) : False := by
  refine Data.excluded_23_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(23,4)`: 3 links. -/
theorem wired_23_4 (E0 : RankExcl ℂ Recs.r62)
    (E1 : RankExcl ℂ Recs.r63)
    (E2 : RankExcl ℂ Recs.r64)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 22) f 23 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 22) f 23) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 23 * f.natDegree) : False := by
  refine Data.excluded_23_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(23,5)`: 3 links. -/
theorem wired_23_5 (E0 : RankExcl ℂ Recs.r795)
    (E1 : RankExcl ℂ Recs.r796)
    (E2 : RankExcl ℂ Recs.r797)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 22) f 23 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 22) f 23) → τ = tstar)
    (hlo : 22 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 23 * f.natDegree) : False := by
  refine Data.excluded_23_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(23,6)`: 2 links. -/
theorem wired_23_6 (E0 : RankExcl ℂ Recs.r919)
    (E1 : RankExcl ℂ Recs.r920)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 22) f 23 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 22) f 23) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 23 * f.natDegree) : False := by
  refine Data.excluded_23_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(24,3)`: 6 links. -/
theorem wired_24_3 (E0 : RankExcl ℂ Recs.r1061)
    (E1 : RankExcl ℂ Recs.r1062)
    (E2 : RankExcl ℂ Recs.r1063)
    (E3 : RankExcl ℂ Recs.r1064)
    (E4 : RankExcl ℂ Recs.r1065)
    (E5 : RankExcl ℂ Recs.r1066)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 23) f 24 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 23) f 24) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 12 * f.natDegree) : False := by
  refine Data.excluded_24_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(24,4)`: 3 links. -/
theorem wired_24_4 (E0 : RankExcl ℂ Recs.r65)
    (E1 : RankExcl ℂ Recs.r66)
    (E2 : RankExcl ℂ Recs.r67)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 23) f 24 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 23) f 24) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 8 * f.natDegree) : False := by
  refine Data.excluded_24_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(24,5)`: 3 links. -/
theorem wired_24_5 (E0 : RankExcl ℂ Recs.r798)
    (E1 : RankExcl ℂ Recs.r799)
    (E2 : RankExcl ℂ Recs.r800)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 23) f 24 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 23) f 24) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 6 * f.natDegree) : False := by
  refine Data.excluded_24_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(24,6)`: 2 links. -/
theorem wired_24_6 (E0 : RankExcl ℂ Recs.r921)
    (E1 : RankExcl ℂ Recs.r922)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 23) f 24 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 23) f 24) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 24 * f.natDegree) : False := by
  refine Data.excluded_24_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(25,3)`: 6 links. -/
theorem wired_25_3 (E0 : RankExcl ℂ Recs.r1067)
    (E1 : RankExcl ℂ Recs.r1068)
    (E2 : RankExcl ℂ Recs.r1069)
    (E3 : RankExcl ℂ Recs.r1070)
    (E4 : RankExcl ℂ Recs.r1071)
    (E5 : RankExcl ℂ Recs.r1072)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 24) f 25 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 24) f 25) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 25 * f.natDegree) : False := by
  refine Data.excluded_25_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(25,4)`: 3 links. -/
theorem wired_25_4 (E0 : RankExcl ℂ Recs.r68)
    (E1 : RankExcl ℂ Recs.r69)
    (E2 : RankExcl ℂ Recs.r70)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 24) f 25 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 24) f 25) → τ = tstar)
    (hlo : 6 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 25 * f.natDegree) : False := by
  refine Data.excluded_25_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(25,5)`: 3 links. -/
theorem wired_25_5 (E0 : RankExcl ℂ Recs.r801)
    (E1 : RankExcl ℂ Recs.r802)
    (E2 : RankExcl ℂ Recs.r803)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 24) f 25 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 24) f 25) → τ = tstar)
    (hlo : 24 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 25 * f.natDegree) : False := by
  refine Data.excluded_25_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(25,6)`: 2 links. -/
theorem wired_25_6 (E0 : RankExcl ℂ Recs.r923)
    (E1 : RankExcl ℂ Recs.r924)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 24) f 25 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 24) f 25) → τ = tstar)
    (hlo : 4 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 5 * f.natDegree) : False := by
  refine Data.excluded_25_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(26,3)`: 7 links. -/
theorem wired_26_3 (E0 : RankExcl ℂ Recs.r1073)
    (E1 : RankExcl ℂ Recs.r1074)
    (E2 : RankExcl ℂ Recs.r1075)
    (E3 : RankExcl ℂ Recs.r1076)
    (E4 : RankExcl ℂ Recs.r1077)
    (E5 : RankExcl ℂ Recs.r1078)
    (E6 : RankExcl ℂ Recs.r1079)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 25) f 26 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 25) f 26) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 13 * f.natDegree) : False := by
  refine Data.excluded_26_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(26,4)`: 4 links. -/
theorem wired_26_4 (E0 : RankExcl ℂ Recs.r71)
    (E1 : RankExcl ℂ Recs.r72)
    (E2 : RankExcl ℂ Recs.r73)
    (E3 : RankExcl ℂ Recs.r74)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 25) f 26 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 25) f 26) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 26 * f.natDegree) : False := by
  refine Data.excluded_26_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(26,5)`: 3 links. -/
theorem wired_26_5 (E0 : RankExcl ℂ Recs.r804)
    (E1 : RankExcl ℂ Recs.r805)
    (E2 : RankExcl ℂ Recs.r806)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 25) f 26 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 25) f 26) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 13 * f.natDegree) : False := by
  refine Data.excluded_26_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(26,6)`: 2 links. -/
theorem wired_26_6 (E0 : RankExcl ℂ Recs.r925)
    (E1 : RankExcl ℂ Recs.r926)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 25) f 26 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 25) f 26) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 26 * f.natDegree) : False := by
  refine Data.excluded_26_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(27,3)`: 7 links. -/
theorem wired_27_3 (E0 : RankExcl ℂ Recs.r1080)
    (E1 : RankExcl ℂ Recs.r1081)
    (E2 : RankExcl ℂ Recs.r1082)
    (E3 : RankExcl ℂ Recs.r1083)
    (E4 : RankExcl ℂ Recs.r1084)
    (E5 : RankExcl ℂ Recs.r1085)
    (E6 : RankExcl ℂ Recs.r1086)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 26) f 27 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 26) f 27) → τ = tstar)
    (hlo : 26 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 27 * f.natDegree) : False := by
  refine Data.excluded_27_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(27,4)`: 3 links. -/
theorem wired_27_4 (E0 : RankExcl ℂ Recs.r75)
    (E1 : RankExcl ℂ Recs.r76)
    (E2 : RankExcl ℂ Recs.r77)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 26) f 27 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 26) f 27) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 9 * f.natDegree) : False := by
  refine Data.excluded_27_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(27,5)`: 3 links. -/
theorem wired_27_5 (E0 : RankExcl ℂ Recs.r807)
    (E1 : RankExcl ℂ Recs.r808)
    (E2 : RankExcl ℂ Recs.r809)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 26) f 27 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 26) f 27) → τ = tstar)
    (hlo : 26 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 27 * f.natDegree) : False := by
  refine Data.excluded_27_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(27,6)`: 2 links. -/
theorem wired_27_6 (E0 : RankExcl ℂ Recs.r927)
    (E1 : RankExcl ℂ Recs.r928)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 26) f 27 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 26) f 27) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 27 * f.natDegree) : False := by
  refine Data.excluded_27_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(28,3)`: 5 links. -/
theorem wired_28_3 (E0 : RankExcl ℂ Recs.r1087)
    (E1 : RankExcl ℂ Recs.r1088)
    (E2 : RankExcl ℂ Recs.r1089)
    (E3 : RankExcl ℂ Recs.r1090)
    (E4 : RankExcl ℂ Recs.r1091)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 27) f 28 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 27) f 28) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 14 * f.natDegree) : False := by
  refine Data.excluded_28_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(28,4)`: 3 links. -/
theorem wired_28_4 (E0 : RankExcl ℂ Recs.r78)
    (E1 : RankExcl ℂ Recs.r79)
    (E2 : RankExcl ℂ Recs.r80)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 27) f 28 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 27) f 28) → τ = tstar)
    (hlo : 27 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 28 * f.natDegree) : False := by
  refine Data.excluded_28_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(28,5)`: 2 links. -/
theorem wired_28_5 (E0 : RankExcl ℂ Recs.r810)
    (E1 : RankExcl ℂ Recs.r811)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 27) f 28 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 27) f 28) → τ = tstar)
    (hlo : 27 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 7 * f.natDegree) : False := by
  refine Data.excluded_28_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(28,6)`: 3 links. -/
theorem wired_28_6 (E0 : RankExcl ℂ Recs.r929)
    (E1 : RankExcl ℂ Recs.r930)
    (E2 : RankExcl ℂ Recs.r931)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 27) f 28 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 27) f 28) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 5 < 28 * f.natDegree) : False := by
  refine Data.excluded_28_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(29,3)`: 5 links. -/
theorem wired_29_3 (E0 : RankExcl ℂ Recs.r1092)
    (E1 : RankExcl ℂ Recs.r1093)
    (E2 : RankExcl ℂ Recs.r1094)
    (E3 : RankExcl ℂ Recs.r1095)
    (E4 : RankExcl ℂ Recs.r1096)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 28) f 29 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 28) f 29) → τ = tstar)
    (hlo : 28 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 29 * f.natDegree) : False := by
  refine Data.excluded_29_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(29,4)`: 4 links. -/
theorem wired_29_4 (E0 : RankExcl ℂ Recs.r81)
    (E1 : RankExcl ℂ Recs.r82)
    (E2 : RankExcl ℂ Recs.r83)
    (E3 : RankExcl ℂ Recs.r84)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 28) f 29 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 28) f 29) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 29 * f.natDegree) : False := by
  refine Data.excluded_29_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(29,5)`: 3 links. -/
theorem wired_29_5 (E0 : RankExcl ℂ Recs.r812)
    (E1 : RankExcl ℂ Recs.r813)
    (E2 : RankExcl ℂ Recs.r814)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 28) f 29 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 28) f 29) → τ = tstar)
    (hlo : 28 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 29 * f.natDegree) : False := by
  refine Data.excluded_29_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(29,6)`: 2 links. -/
theorem wired_29_6 (E0 : RankExcl ℂ Recs.r932)
    (E1 : RankExcl ℂ Recs.r933)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 28) f 29 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 28) f 29) → τ = tstar)
    (hlo : 14 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 5 < 29 * f.natDegree) : False := by
  refine Data.excluded_29_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(30,3)`: 5 links. -/
theorem wired_30_3 (E0 : RankExcl ℂ Recs.r1097)
    (E1 : RankExcl ℂ Recs.r1098)
    (E2 : RankExcl ℂ Recs.r1099)
    (E3 : RankExcl ℂ Recs.r1100)
    (E4 : RankExcl ℂ Recs.r1101)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 29) f 30 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 29) f 30) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 15 * f.natDegree) : False := by
  refine Data.excluded_30_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(30,4)`: 3 links. -/
theorem wired_30_4 (E0 : RankExcl ℂ Recs.r85)
    (E1 : RankExcl ℂ Recs.r86)
    (E2 : RankExcl ℂ Recs.r87)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 29) f 30 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 29) f 30) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 10 * f.natDegree) : False := by
  refine Data.excluded_30_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(30,5)`: 3 links. -/
theorem wired_30_5 (E0 : RankExcl ℂ Recs.r815)
    (E1 : RankExcl ℂ Recs.r816)
    (E2 : RankExcl ℂ Recs.r817)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 29) f 30 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 29) f 30) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 15 * f.natDegree) : False := by
  refine Data.excluded_30_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(30,6)`: 2 links. -/
theorem wired_30_6 (E0 : RankExcl ℂ Recs.r934)
    (E1 : RankExcl ℂ Recs.r935)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 29) f 30 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 29) f 30) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 1 < 6 * f.natDegree) : False := by
  refine Data.excluded_30_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(31,3)`: 5 links. -/
theorem wired_31_3 (E0 : RankExcl ℂ Recs.r1102)
    (E1 : RankExcl ℂ Recs.r1103)
    (E2 : RankExcl ℂ Recs.r1104)
    (E3 : RankExcl ℂ Recs.r1105)
    (E4 : RankExcl ℂ Recs.r1106)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 30) f 31 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 30) f 31) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 31 * f.natDegree) : False := by
  refine Data.excluded_31_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(31,4)`: 3 links. -/
theorem wired_31_4 (E0 : RankExcl ℂ Recs.r88)
    (E1 : RankExcl ℂ Recs.r89)
    (E2 : RankExcl ℂ Recs.r90)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 30) f 31 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 30) f 31) → τ = tstar)
    (hlo : 15 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 31 * f.natDegree) : False := by
  refine Data.excluded_31_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(31,5)`: 2 links. -/
theorem wired_31_5 (E0 : RankExcl ℂ Recs.r818)
    (E1 : RankExcl ℂ Recs.r819)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 30) f 31 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 30) f 31) → τ = tstar)
    (hlo : 6 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 4 < 31 * f.natDegree) : False := by
  refine Data.excluded_31_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(31,6)`: 2 links. -/
theorem wired_31_6 (E0 : RankExcl ℂ Recs.r936)
    (E1 : RankExcl ℂ Recs.r937)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 30) f 31 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 30) f 31) → τ = tstar)
    (hlo : 5 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 5 < 31 * f.natDegree) : False := by
  refine Data.excluded_31_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(32,3)`: 4 links. -/
theorem wired_32_3 (E0 : RankExcl ℂ Recs.r1107)
    (E1 : RankExcl ℂ Recs.r1108)
    (E2 : RankExcl ℂ Recs.r1109)
    (E3 : RankExcl ℂ Recs.r1110)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 31) f 32 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 31) f 32) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 16 * f.natDegree) : False := by
  refine Data.excluded_32_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(32,4)`: 4 links. -/
theorem wired_32_4 (E0 : RankExcl ℂ Recs.r91)
    (E1 : RankExcl ℂ Recs.r92)
    (E2 : RankExcl ℂ Recs.r93)
    (E3 : RankExcl ℂ Recs.r94)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 31) f 32 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 31) f 32) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 32 * f.natDegree) : False := by
  refine Data.excluded_32_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(32,5)`: 2 links. -/
theorem wired_32_5 (E0 : RankExcl ℂ Recs.r820)
    (E1 : RankExcl ℂ Recs.r821)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 31) f 32 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 31) f 32) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 8 * f.natDegree) : False := by
  refine Data.excluded_32_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(32,6)`: 2 links. -/
theorem wired_32_6 (E0 : RankExcl ℂ Recs.r938)
    (E1 : RankExcl ℂ Recs.r939)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 31) f 32 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 31) f 32) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 6) (hhi : (g.natDegree : Int) * 5 < 32 * f.natDegree) : False := by
  refine Data.excluded_32_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(33,3)`: 5 links. -/
theorem wired_33_3 (E0 : RankExcl ℂ Recs.r1111)
    (E1 : RankExcl ℂ Recs.r1112)
    (E2 : RankExcl ℂ Recs.r1113)
    (E3 : RankExcl ℂ Recs.r1114)
    (E4 : RankExcl ℂ Recs.r1115)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 32) f 33 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 32) f 33) → τ = tstar)
    (hlo : 32 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 33 * f.natDegree) : False := by
  refine Data.excluded_33_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(33,4)`: 3 links. -/
theorem wired_33_4 (E0 : RankExcl ℂ Recs.r95)
    (E1 : RankExcl ℂ Recs.r96)
    (E2 : RankExcl ℂ Recs.r97)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 32) f 33 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 32) f 33) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 11 * f.natDegree) : False := by
  refine Data.excluded_33_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(33,5)`: 2 links. -/
theorem wired_33_5 (E0 : RankExcl ℂ Recs.r822)
    (E1 : RankExcl ℂ Recs.r823)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 32) f 33 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 32) f 33) → τ = tstar)
    (hlo : 32 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 33 * f.natDegree) : False := by
  refine Data.excluded_33_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(34,3)`: 5 links. -/
theorem wired_34_3 (E0 : RankExcl ℂ Recs.r1116)
    (E1 : RankExcl ℂ Recs.r1117)
    (E2 : RankExcl ℂ Recs.r1118)
    (E3 : RankExcl ℂ Recs.r1119)
    (E4 : RankExcl ℂ Recs.r1120)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 33) f 34 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 33) f 34) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 17 * f.natDegree) : False := by
  refine Data.excluded_34_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(34,4)`: 3 links. -/
theorem wired_34_4 (E0 : RankExcl ℂ Recs.r98)
    (E1 : RankExcl ℂ Recs.r99)
    (E2 : RankExcl ℂ Recs.r100)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 33) f 34 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 33) f 34) → τ = tstar)
    (hlo : 33 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 34 * f.natDegree) : False := by
  refine Data.excluded_34_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(34,5)`: 3 links. -/
theorem wired_34_5 (E0 : RankExcl ℂ Recs.r824)
    (E1 : RankExcl ℂ Recs.r825)
    (E2 : RankExcl ℂ Recs.r826)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 33) f 34 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 33) f 34) → τ = tstar)
    (hlo : 33 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 17 * f.natDegree) : False := by
  refine Data.excluded_34_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(34,6)`: 2 links. -/
theorem wired_34_6 (E0 : RankExcl ℂ Recs.r940)
    (E1 : RankExcl ℂ Recs.r941)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 33) f 34 ∧ τ ∉ marksP (pg 5) g 6) ∨
      (τ ∈ marksP (pg 5) g 6 ∧ τ ∉ marksP (pg 33) f 34) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 5 < 34 * f.natDegree) : False := by
  refine Data.excluded_34_6 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(35,3)`: 5 links. -/
theorem wired_35_3 (E0 : RankExcl ℂ Recs.r1121)
    (E1 : RankExcl ℂ Recs.r1122)
    (E2 : RankExcl ℂ Recs.r1123)
    (E3 : RankExcl ℂ Recs.r1124)
    (E4 : RankExcl ℂ Recs.r1125)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 34) f 35 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 34) f 35) → τ = tstar)
    (hlo : 34 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 35 * f.natDegree) : False := by
  refine Data.excluded_35_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(35,4)`: 5 links. -/
theorem wired_35_4 (E0 : RankExcl ℂ Recs.r101)
    (E1 : RankExcl ℂ Recs.r102)
    (E2 : RankExcl ℂ Recs.r103)
    (E3 : RankExcl ℂ Recs.r104)
    (E4 : RankExcl ℂ Recs.r105)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 34) f 35 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 34) f 35) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 35 * f.natDegree) : False := by
  refine Data.excluded_35_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(35,5)`: 3 links. -/
theorem wired_35_5 (E0 : RankExcl ℂ Recs.r827)
    (E1 : RankExcl ℂ Recs.r828)
    (E2 : RankExcl ℂ Recs.r829)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 34) f 35 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 34) f 35) → τ = tstar)
    (hlo : 34 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 35 * f.natDegree) : False := by
  refine Data.excluded_35_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(36,3)`: 5 links. -/
theorem wired_36_3 (E0 : RankExcl ℂ Recs.r1126)
    (E1 : RankExcl ℂ Recs.r1127)
    (E2 : RankExcl ℂ Recs.r1128)
    (E3 : RankExcl ℂ Recs.r1129)
    (E4 : RankExcl ℂ Recs.r1130)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 35) f 36 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 35) f 36) → τ = tstar)
    (hlo : 35 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 18 * f.natDegree) : False := by
  refine Data.excluded_36_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(36,4)`: 3 links. -/
theorem wired_36_4 (E0 : RankExcl ℂ Recs.r106)
    (E1 : RankExcl ℂ Recs.r107)
    (E2 : RankExcl ℂ Recs.r108)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 35) f 36 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 35) f 36) → τ = tstar)
    (hlo : 35 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 12 * f.natDegree) : False := by
  refine Data.excluded_36_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(36,5)`: 2 links. -/
theorem wired_36_5 (E0 : RankExcl ℂ Recs.r830)
    (E1 : RankExcl ℂ Recs.r831)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 35) f 36 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 35) f 36) → τ = tstar)
    (hlo : 7 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 9 * f.natDegree) : False := by
  refine Data.excluded_36_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(37,3)`: 4 links. -/
theorem wired_37_3 (E0 : RankExcl ℂ Recs.r1131)
    (E1 : RankExcl ℂ Recs.r1132)
    (E2 : RankExcl ℂ Recs.r1133)
    (E3 : RankExcl ℂ Recs.r1134)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 36) f 37 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 36) f 37) → τ = tstar)
    (hlo : 12 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 37 * f.natDegree) : False := by
  refine Data.excluded_37_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(37,4)`: 2 links. -/
theorem wired_37_4 (E0 : RankExcl ℂ Recs.r109)
    (E1 : RankExcl ℂ Recs.r110)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 36) f 37 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 36) f 37) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 37 * f.natDegree) : False := by
  refine Data.excluded_37_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(37,5)`: 2 links. -/
theorem wired_37_5 (E0 : RankExcl ℂ Recs.r832)
    (E1 : RankExcl ℂ Recs.r833)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 36) f 37 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 36) f 37) → τ = tstar)
    (hlo : 36 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 37 * f.natDegree) : False := by
  refine Data.excluded_37_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(38,3)`: 4 links. -/
theorem wired_38_3 (E0 : RankExcl ℂ Recs.r1135)
    (E1 : RankExcl ℂ Recs.r1136)
    (E2 : RankExcl ℂ Recs.r1137)
    (E3 : RankExcl ℂ Recs.r1138)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 37) f 38 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 37) f 38) → τ = tstar)
    (hlo : 37 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 19 * f.natDegree) : False := by
  refine Data.excluded_38_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(38,4)`: 5 links. -/
theorem wired_38_4 (E0 : RankExcl ℂ Recs.r111)
    (E1 : RankExcl ℂ Recs.r112)
    (E2 : RankExcl ℂ Recs.r113)
    (E3 : RankExcl ℂ Recs.r114)
    (E4 : RankExcl ℂ Recs.r115)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 37) f 38 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 37) f 38) → τ = tstar)
    (hlo : 37 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 38 * f.natDegree) : False := by
  refine Data.excluded_38_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc

/-- `(38,5)`: 2 links. -/
theorem wired_38_5 (E0 : RankExcl ℂ Recs.r834)
    (E1 : RankExcl ℂ Recs.r835)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 37) f 38 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 37) f 38) → τ = tstar)
    (hlo : 37 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 19 * f.natDegree) : False := by
  refine Data.excluded_38_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(39,3)`: 4 links. -/
theorem wired_39_3 (E0 : RankExcl ℂ Recs.r1139)
    (E1 : RankExcl ℂ Recs.r1140)
    (E2 : RankExcl ℂ Recs.r1141)
    (E3 : RankExcl ℂ Recs.r1142)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 38) f 39 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 38) f 39) → τ = tstar)
    (hlo : 38 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 39 * f.natDegree) : False := by
  refine Data.excluded_39_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(39,4)`: 4 links. -/
theorem wired_39_4 (E0 : RankExcl ℂ Recs.r116)
    (E1 : RankExcl ℂ Recs.r117)
    (E2 : RankExcl ℂ Recs.r118)
    (E3 : RankExcl ℂ Recs.r119)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 38) f 39 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 38) f 39) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 13 * f.natDegree) : False := by
  refine Data.excluded_39_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(39,5)`: 3 links. -/
theorem wired_39_5 (E0 : RankExcl ℂ Recs.r836)
    (E1 : RankExcl ℂ Recs.r837)
    (E2 : RankExcl ℂ Recs.r838)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 38) f 39 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 38) f 39) → τ = tstar)
    (hlo : 38 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 39 * f.natDegree) : False := by
  refine Data.excluded_39_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(40,3)`: 4 links. -/
theorem wired_40_3 (E0 : RankExcl ℂ Recs.r1143)
    (E1 : RankExcl ℂ Recs.r1144)
    (E2 : RankExcl ℂ Recs.r1145)
    (E3 : RankExcl ℂ Recs.r1146)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 39) f 40 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 39) f 40) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 20 * f.natDegree) : False := by
  refine Data.excluded_40_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(40,4)`: 3 links. -/
theorem wired_40_4 (E0 : RankExcl ℂ Recs.r120)
    (E1 : RankExcl ℂ Recs.r121)
    (E2 : RankExcl ℂ Recs.r122)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 39) f 40 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 39) f 40) → τ = tstar)
    (hlo : 39 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 40 * f.natDegree) : False := by
  refine Data.excluded_40_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(40,5)`: 3 links. -/
theorem wired_40_5 (E0 : RankExcl ℂ Recs.r839)
    (E1 : RankExcl ℂ Recs.r840)
    (E2 : RankExcl ℂ Recs.r841)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 39) f 40 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 39) f 40) → τ = tstar)
    (hlo : 39 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 10 * f.natDegree) : False := by
  refine Data.excluded_40_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(41,3)`: 4 links. -/
theorem wired_41_3 (E0 : RankExcl ℂ Recs.r1147)
    (E1 : RankExcl ℂ Recs.r1148)
    (E2 : RankExcl ℂ Recs.r1149)
    (E3 : RankExcl ℂ Recs.r1150)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 40) f 41 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 40) f 41) → τ = tstar)
    (hlo : 40 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 41 * f.natDegree) : False := by
  refine Data.excluded_41_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(41,4)`: 7 links. -/
theorem wired_41_4 (E0 : RankExcl ℂ Recs.r123)
    (E1 : RankExcl ℂ Recs.r124)
    (E2 : RankExcl ℂ Recs.r125)
    (E3 : RankExcl ℂ Recs.r126)
    (E4 : RankExcl ℂ Recs.r127)
    (E5 : RankExcl ℂ Recs.r128)
    (E6 : RankExcl ℂ Recs.r129)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 40) f 41 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 40) f 41) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 41 * f.natDegree) : False := by
  refine Data.excluded_41_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(41,5)`: 2 links. -/
theorem wired_41_5 (E0 : RankExcl ℂ Recs.r842)
    (E1 : RankExcl ℂ Recs.r843)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 40) f 41 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 40) f 41) → τ = tstar)
    (hlo : 8 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 4 < 41 * f.natDegree) : False := by
  refine Data.excluded_41_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(42,3)`: 4 links. -/
theorem wired_42_3 (E0 : RankExcl ℂ Recs.r1151)
    (E1 : RankExcl ℂ Recs.r1152)
    (E2 : RankExcl ℂ Recs.r1153)
    (E3 : RankExcl ℂ Recs.r1154)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 41) f 42 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 41) f 42) → τ = tstar)
    (hlo : 41 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 21 * f.natDegree) : False := by
  refine Data.excluded_42_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(42,4)`: 7 links. -/
theorem wired_42_4 (E0 : RankExcl ℂ Recs.r130)
    (E1 : RankExcl ℂ Recs.r131)
    (E2 : RankExcl ℂ Recs.r132)
    (E3 : RankExcl ℂ Recs.r133)
    (E4 : RankExcl ℂ Recs.r134)
    (E5 : RankExcl ℂ Recs.r135)
    (E6 : RankExcl ℂ Recs.r136)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 41) f 42 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 41) f 42) → τ = tstar)
    (hlo : 41 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 14 * f.natDegree) : False := by
  refine Data.excluded_42_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(42,5)`: 2 links. -/
theorem wired_42_5 (E0 : RankExcl ℂ Recs.r844)
    (E1 : RankExcl ℂ Recs.r845)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 41) f 42 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 41) f 42) → τ = tstar)
    (hlo : 41 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 21 * f.natDegree) : False := by
  refine Data.excluded_42_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(43,3)`: 4 links. -/
theorem wired_43_3 (E0 : RankExcl ℂ Recs.r1155)
    (E1 : RankExcl ℂ Recs.r1156)
    (E2 : RankExcl ℂ Recs.r1157)
    (E3 : RankExcl ℂ Recs.r1158)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 42) f 43 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 42) f 43) → τ = tstar)
    (hlo : 14 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 43 * f.natDegree) : False := by
  refine Data.excluded_43_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(43,4)`: 7 links. -/
theorem wired_43_4 (E0 : RankExcl ℂ Recs.r137)
    (E1 : RankExcl ℂ Recs.r138)
    (E2 : RankExcl ℂ Recs.r139)
    (E3 : RankExcl ℂ Recs.r140)
    (E4 : RankExcl ℂ Recs.r141)
    (E5 : RankExcl ℂ Recs.r142)
    (E6 : RankExcl ℂ Recs.r143)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 42) f 43 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 42) f 43) → τ = tstar)
    (hlo : 21 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 43 * f.natDegree) : False := by
  refine Data.excluded_43_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(43,5)`: 2 links. -/
theorem wired_43_5 (E0 : RankExcl ℂ Recs.r846)
    (E1 : RankExcl ℂ Recs.r847)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 42) f 43 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 42) f 43) → τ = tstar)
    (hlo : 42 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 43 * f.natDegree) : False := by
  refine Data.excluded_43_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(44,3)`: 3 links. -/
theorem wired_44_3 (E0 : RankExcl ℂ Recs.r1159)
    (E1 : RankExcl ℂ Recs.r1160)
    (E2 : RankExcl ℂ Recs.r1161)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 43) f 44 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 43) f 44) → τ = tstar)
    (hlo : 43 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 22 * f.natDegree) : False := by
  refine Data.excluded_44_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(44,4)`: 8 links. -/
theorem wired_44_4 (E0 : RankExcl ℂ Recs.r144)
    (E1 : RankExcl ℂ Recs.r145)
    (E2 : RankExcl ℂ Recs.r146)
    (E3 : RankExcl ℂ Recs.r147)
    (E4 : RankExcl ℂ Recs.r148)
    (E5 : RankExcl ℂ Recs.r149)
    (E6 : RankExcl ℂ Recs.r150)
    (E7 : RankExcl ℂ Recs.r151)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 43) f 44 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 43) f 44) → τ = tstar)
    (hlo : 43 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 44 * f.natDegree) : False := by
  refine Data.excluded_44_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(44,5)`: 2 links. -/
theorem wired_44_5 (E0 : RankExcl ℂ Recs.r848)
    (E1 : RankExcl ℂ Recs.r849)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 43) f 44 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 43) f 44) → τ = tstar)
    (hlo : 43 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 11 * f.natDegree) : False := by
  refine Data.excluded_44_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(45,3)`: 4 links. -/
theorem wired_45_3 (E0 : RankExcl ℂ Recs.r1162)
    (E1 : RankExcl ℂ Recs.r1163)
    (E2 : RankExcl ℂ Recs.r1164)
    (E3 : RankExcl ℂ Recs.r1165)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 44) f 45 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 44) f 45) → τ = tstar)
    (hlo : 44 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 45 * f.natDegree) : False := by
  refine Data.excluded_45_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(45,4)`: 6 links. -/
theorem wired_45_4 (E0 : RankExcl ℂ Recs.r152)
    (E1 : RankExcl ℂ Recs.r153)
    (E2 : RankExcl ℂ Recs.r154)
    (E3 : RankExcl ℂ Recs.r155)
    (E4 : RankExcl ℂ Recs.r156)
    (E5 : RankExcl ℂ Recs.r157)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 44) f 45 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 44) f 45) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 15 * f.natDegree) : False := by
  refine Data.excluded_45_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(45,5)`: 2 links. -/
theorem wired_45_5 (E0 : RankExcl ℂ Recs.r850)
    (E1 : RankExcl ℂ Recs.r851)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 44) f 45 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 44) f 45) → τ = tstar)
    (hlo : 44 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 45 * f.natDegree) : False := by
  refine Data.excluded_45_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(46,3)`: 4 links. -/
theorem wired_46_3 (E0 : RankExcl ℂ Recs.r1166)
    (E1 : RankExcl ℂ Recs.r1167)
    (E2 : RankExcl ℂ Recs.r1168)
    (E3 : RankExcl ℂ Recs.r1169)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 45) f 46 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 45) f 46) → τ = tstar)
    (hlo : 15 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 23 * f.natDegree) : False := by
  refine Data.excluded_46_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(46,4)`: 7 links. -/
theorem wired_46_4 (E0 : RankExcl ℂ Recs.r158)
    (E1 : RankExcl ℂ Recs.r159)
    (E2 : RankExcl ℂ Recs.r160)
    (E3 : RankExcl ℂ Recs.r161)
    (E4 : RankExcl ℂ Recs.r162)
    (E5 : RankExcl ℂ Recs.r163)
    (E6 : RankExcl ℂ Recs.r164)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 45) f 46 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 45) f 46) → τ = tstar)
    (hlo : 45 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 46 * f.natDegree) : False := by
  refine Data.excluded_46_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(46,5)`: 2 links. -/
theorem wired_46_5 (E0 : RankExcl ℂ Recs.r852)
    (E1 : RankExcl ℂ Recs.r853)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 45) f 46 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 45) f 46) → τ = tstar)
    (hlo : 9 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 23 * f.natDegree) : False := by
  refine Data.excluded_46_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(47,3)`: 4 links. -/
theorem wired_47_3 (E0 : RankExcl ℂ Recs.r1170)
    (E1 : RankExcl ℂ Recs.r1171)
    (E2 : RankExcl ℂ Recs.r1172)
    (E3 : RankExcl ℂ Recs.r1173)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 46) f 47 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 46) f 47) → τ = tstar)
    (hlo : 46 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 47 * f.natDegree) : False := by
  refine Data.excluded_47_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(47,4)`: 8 links. -/
theorem wired_47_4 (E0 : RankExcl ℂ Recs.r165)
    (E1 : RankExcl ℂ Recs.r166)
    (E2 : RankExcl ℂ Recs.r167)
    (E3 : RankExcl ℂ Recs.r168)
    (E4 : RankExcl ℂ Recs.r169)
    (E5 : RankExcl ℂ Recs.r170)
    (E6 : RankExcl ℂ Recs.r171)
    (E7 : RankExcl ℂ Recs.r172)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 46) f 47 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 46) f 47) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 47 * f.natDegree) : False := by
  refine Data.excluded_47_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(47,5)`: 2 links. -/
theorem wired_47_5 (E0 : RankExcl ℂ Recs.r854)
    (E1 : RankExcl ℂ Recs.r855)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 46) f 47 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 46) f 47) → τ = tstar)
    (hlo : 46 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 47 * f.natDegree) : False := by
  refine Data.excluded_47_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(48,3)`: 4 links. -/
theorem wired_48_3 (E0 : RankExcl ℂ Recs.r1174)
    (E1 : RankExcl ℂ Recs.r1175)
    (E2 : RankExcl ℂ Recs.r1176)
    (E3 : RankExcl ℂ Recs.r1177)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 47) f 48 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 47) f 48) → τ = tstar)
    (hlo : 47 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 24 * f.natDegree) : False := by
  refine Data.excluded_48_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(48,4)`: 7 links. -/
theorem wired_48_4 (E0 : RankExcl ℂ Recs.r173)
    (E1 : RankExcl ℂ Recs.r174)
    (E2 : RankExcl ℂ Recs.r175)
    (E3 : RankExcl ℂ Recs.r176)
    (E4 : RankExcl ℂ Recs.r177)
    (E5 : RankExcl ℂ Recs.r178)
    (E6 : RankExcl ℂ Recs.r179)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 47) f 48 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 47) f 48) → τ = tstar)
    (hlo : 47 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 16 * f.natDegree) : False := by
  refine Data.excluded_48_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(48,5)`: 2 links. -/
theorem wired_48_5 (E0 : RankExcl ℂ Recs.r856)
    (E1 : RankExcl ℂ Recs.r857)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 47) f 48 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 47) f 48) → τ = tstar)
    (hlo : 47 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 12 * f.natDegree) : False := by
  refine Data.excluded_48_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(49,3)`: 4 links. -/
theorem wired_49_3 (E0 : RankExcl ℂ Recs.r1178)
    (E1 : RankExcl ℂ Recs.r1179)
    (E2 : RankExcl ℂ Recs.r1180)
    (E3 : RankExcl ℂ Recs.r1181)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 48) f 49 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 48) f 49) → τ = tstar)
    (hlo : 16 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 49 * f.natDegree) : False := by
  refine Data.excluded_49_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(49,4)`: 6 links. -/
theorem wired_49_4 (E0 : RankExcl ℂ Recs.r180)
    (E1 : RankExcl ℂ Recs.r181)
    (E2 : RankExcl ℂ Recs.r182)
    (E3 : RankExcl ℂ Recs.r183)
    (E4 : RankExcl ℂ Recs.r184)
    (E5 : RankExcl ℂ Recs.r185)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 48) f 49 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 48) f 49) → τ = tstar)
    (hlo : 12 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 49 * f.natDegree) : False := by
  refine Data.excluded_49_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(49,5)`: 2 links. -/
theorem wired_49_5 (E0 : RankExcl ℂ Recs.r858)
    (E1 : RankExcl ℂ Recs.r859)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 48) f 49 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 48) f 49) → τ = tstar)
    (hlo : 48 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 49 * f.natDegree) : False := by
  refine Data.excluded_49_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(50,3)`: 3 links. -/
theorem wired_50_3 (E0 : RankExcl ℂ Recs.r1182)
    (E1 : RankExcl ℂ Recs.r1183)
    (E2 : RankExcl ℂ Recs.r1184)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 49) f 50 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 49) f 50) → τ = tstar)
    (hlo : 49 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 25 * f.natDegree) : False := by
  refine Data.excluded_50_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(50,4)`: 7 links. -/
theorem wired_50_4 (E0 : RankExcl ℂ Recs.r186)
    (E1 : RankExcl ℂ Recs.r187)
    (E2 : RankExcl ℂ Recs.r188)
    (E3 : RankExcl ℂ Recs.r189)
    (E4 : RankExcl ℂ Recs.r190)
    (E5 : RankExcl ℂ Recs.r191)
    (E6 : RankExcl ℂ Recs.r192)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 49) f 50 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 49) f 50) → τ = tstar)
    (hlo : 49 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 50 * f.natDegree) : False := by
  refine Data.excluded_50_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(50,5)`: 2 links. -/
theorem wired_50_5 (E0 : RankExcl ℂ Recs.r860)
    (E1 : RankExcl ℂ Recs.r861)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 49) f 50 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 49) f 50) → τ = tstar)
    (hlo : 49 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 25 * f.natDegree) : False := by
  refine Data.excluded_50_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(51,3)`: 4 links. -/
theorem wired_51_3 (E0 : RankExcl ℂ Recs.r1185)
    (E1 : RankExcl ℂ Recs.r1186)
    (E2 : RankExcl ℂ Recs.r1187)
    (E3 : RankExcl ℂ Recs.r1188)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 50) f 51 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 50) f 51) → τ = tstar)
    (hlo : 50 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 51 * f.natDegree) : False := by
  refine Data.excluded_51_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc

/-- `(51,4)`: 6 links. -/
theorem wired_51_4 (E0 : RankExcl ℂ Recs.r193)
    (E1 : RankExcl ℂ Recs.r194)
    (E2 : RankExcl ℂ Recs.r195)
    (E3 : RankExcl ℂ Recs.r196)
    (E4 : RankExcl ℂ Recs.r197)
    (E5 : RankExcl ℂ Recs.r198)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 50) f 51 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 50) f 51) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 17 * f.natDegree) : False := by
  refine Data.excluded_51_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(51,5)`: 2 links. -/
theorem wired_51_5 (E0 : RankExcl ℂ Recs.r862)
    (E1 : RankExcl ℂ Recs.r863)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 50) f 51 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 50) f 51) → τ = tstar)
    (hlo : 10 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 4 < 51 * f.natDegree) : False := by
  refine Data.excluded_51_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(52,3)`: 3 links. -/
theorem wired_52_3 (E0 : RankExcl ℂ Recs.r1189)
    (E1 : RankExcl ℂ Recs.r1190)
    (E2 : RankExcl ℂ Recs.r1191)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 51) f 52 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 51) f 52) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 26 * f.natDegree) : False := by
  refine Data.excluded_52_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(52,4)`: 6 links. -/
theorem wired_52_4 (E0 : RankExcl ℂ Recs.r199)
    (E1 : RankExcl ℂ Recs.r200)
    (E2 : RankExcl ℂ Recs.r201)
    (E3 : RankExcl ℂ Recs.r202)
    (E4 : RankExcl ℂ Recs.r203)
    (E5 : RankExcl ℂ Recs.r204)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 51) f 52 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 51) f 52) → τ = tstar)
    (hlo : 51 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 52 * f.natDegree) : False := by
  refine Data.excluded_52_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(52,5)`: 2 links. -/
theorem wired_52_5 (E0 : RankExcl ℂ Recs.r864)
    (E1 : RankExcl ℂ Recs.r865)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 51) f 52 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 51) f 52) → τ = tstar)
    (hlo : 51 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 13 * f.natDegree) : False := by
  refine Data.excluded_52_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(53,3)`: 3 links. -/
theorem wired_53_3 (E0 : RankExcl ℂ Recs.r1192)
    (E1 : RankExcl ℂ Recs.r1193)
    (E2 : RankExcl ℂ Recs.r1194)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 52) f 53 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 52) f 53) → τ = tstar)
    (hlo : 52 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 53 * f.natDegree) : False := by
  refine Data.excluded_53_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(53,4)`: 8 links. -/
theorem wired_53_4 (E0 : RankExcl ℂ Recs.r205)
    (E1 : RankExcl ℂ Recs.r206)
    (E2 : RankExcl ℂ Recs.r207)
    (E3 : RankExcl ℂ Recs.r208)
    (E4 : RankExcl ℂ Recs.r209)
    (E5 : RankExcl ℂ Recs.r210)
    (E6 : RankExcl ℂ Recs.r211)
    (E7 : RankExcl ℂ Recs.r212)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 52) f 53 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 52) f 53) → τ = tstar)
    (hlo : 13 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 53 * f.natDegree) : False := by
  refine Data.excluded_53_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(53,5)`: 2 links. -/
theorem wired_53_5 (E0 : RankExcl ℂ Recs.r866)
    (E1 : RankExcl ℂ Recs.r867)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 52) f 53 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 52) f 53) → τ = tstar)
    (hlo : 52 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 53 * f.natDegree) : False := by
  refine Data.excluded_53_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(54,3)`: 3 links. -/
theorem wired_54_3 (E0 : RankExcl ℂ Recs.r1195)
    (E1 : RankExcl ℂ Recs.r1196)
    (E2 : RankExcl ℂ Recs.r1197)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 53) f 54 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 53) f 54) → τ = tstar)
    (hlo : 53 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 27 * f.natDegree) : False := by
  refine Data.excluded_54_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(54,4)`: 6 links. -/
theorem wired_54_4 (E0 : RankExcl ℂ Recs.r213)
    (E1 : RankExcl ℂ Recs.r214)
    (E2 : RankExcl ℂ Recs.r215)
    (E3 : RankExcl ℂ Recs.r216)
    (E4 : RankExcl ℂ Recs.r217)
    (E5 : RankExcl ℂ Recs.r218)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 53) f 54 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 53) f 54) → τ = tstar)
    (hlo : 53 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 18 * f.natDegree) : False := by
  refine Data.excluded_54_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(54,5)`: 2 links. -/
theorem wired_54_5 (E0 : RankExcl ℂ Recs.r868)
    (E1 : RankExcl ℂ Recs.r869)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 53) f 54 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 53) f 54) → τ = tstar)
    (hlo : 53 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 2 < 27 * f.natDegree) : False := by
  refine Data.excluded_54_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(55,3)`: 3 links. -/
theorem wired_55_3 (E0 : RankExcl ℂ Recs.r1198)
    (E1 : RankExcl ℂ Recs.r1199)
    (E2 : RankExcl ℂ Recs.r1200)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 54) f 55 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 54) f 55) → τ = tstar)
    (hlo : 18 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 55 * f.natDegree) : False := by
  refine Data.excluded_55_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(55,4)`: 7 links. -/
theorem wired_55_4 (E0 : RankExcl ℂ Recs.r219)
    (E1 : RankExcl ℂ Recs.r220)
    (E2 : RankExcl ℂ Recs.r221)
    (E3 : RankExcl ℂ Recs.r222)
    (E4 : RankExcl ℂ Recs.r223)
    (E5 : RankExcl ℂ Recs.r224)
    (E6 : RankExcl ℂ Recs.r225)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 54) f 55 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 54) f 55) → τ = tstar)
    (hlo : 27 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 55 * f.natDegree) : False := by
  refine Data.excluded_55_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(55,5)`: 2 links. -/
theorem wired_55_5 (E0 : RankExcl ℂ Recs.r870)
    (E1 : RankExcl ℂ Recs.r871)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 54) f 55 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 54) f 55) → τ = tstar)
    (hlo : 54 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 4 < 55 * f.natDegree) : False := by
  refine Data.excluded_55_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(56,3)`: 3 links. -/
theorem wired_56_3 (E0 : RankExcl ℂ Recs.r1201)
    (E1 : RankExcl ℂ Recs.r1202)
    (E2 : RankExcl ℂ Recs.r1203)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 55) f 56 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 55) f 56) → τ = tstar)
    (hlo : 55 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 28 * f.natDegree) : False := by
  refine Data.excluded_56_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(56,4)`: 8 links. -/
theorem wired_56_4 (E0 : RankExcl ℂ Recs.r226)
    (E1 : RankExcl ℂ Recs.r227)
    (E2 : RankExcl ℂ Recs.r228)
    (E3 : RankExcl ℂ Recs.r229)
    (E4 : RankExcl ℂ Recs.r230)
    (E5 : RankExcl ℂ Recs.r231)
    (E6 : RankExcl ℂ Recs.r232)
    (E7 : RankExcl ℂ Recs.r233)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 55) f 56 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 55) f 56) → τ = tstar)
    (hlo : 55 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 56 * f.natDegree) : False := by
  refine Data.excluded_56_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(56,5)`: 2 links. -/
theorem wired_56_5 (E0 : RankExcl ℂ Recs.r872)
    (E1 : RankExcl ℂ Recs.r873)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 55) f 56 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 55) f 56) → τ = tstar)
    (hlo : 11 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 14 * f.natDegree) : False := by
  refine Data.excluded_56_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(57,3)`: 3 links. -/
theorem wired_57_3 (E0 : RankExcl ℂ Recs.r1204)
    (E1 : RankExcl ℂ Recs.r1205)
    (E2 : RankExcl ℂ Recs.r1206)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 56) f 57 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 56) f 57) → τ = tstar)
    (hlo : 56 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 57 * f.natDegree) : False := by
  refine Data.excluded_57_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(57,4)`: 6 links. -/
theorem wired_57_4 (E0 : RankExcl ℂ Recs.r234)
    (E1 : RankExcl ℂ Recs.r235)
    (E2 : RankExcl ℂ Recs.r236)
    (E3 : RankExcl ℂ Recs.r237)
    (E4 : RankExcl ℂ Recs.r238)
    (E5 : RankExcl ℂ Recs.r239)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 56) f 57 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 56) f 57) → τ = tstar)
    (hlo : 14 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 19 * f.natDegree) : False := by
  refine Data.excluded_57_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(58,3)`: 3 links. -/
theorem wired_58_3 (E0 : RankExcl ℂ Recs.r1207)
    (E1 : RankExcl ℂ Recs.r1208)
    (E2 : RankExcl ℂ Recs.r1209)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 57) f 58 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 57) f 58) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 29 * f.natDegree) : False := by
  refine Data.excluded_58_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(58,4)`: 6 links. -/
theorem wired_58_4 (E0 : RankExcl ℂ Recs.r240)
    (E1 : RankExcl ℂ Recs.r241)
    (E2 : RankExcl ℂ Recs.r242)
    (E3 : RankExcl ℂ Recs.r243)
    (E4 : RankExcl ℂ Recs.r244)
    (E5 : RankExcl ℂ Recs.r245)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 57) f 58 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 57) f 58) → τ = tstar)
    (hlo : 57 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 58 * f.natDegree) : False := by
  refine Data.excluded_58_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(59,3)`: 3 links. -/
theorem wired_59_3 (E0 : RankExcl ℂ Recs.r1210)
    (E1 : RankExcl ℂ Recs.r1211)
    (E2 : RankExcl ℂ Recs.r1212)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 58) f 59 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 58) f 59) → τ = tstar)
    (hlo : 58 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 59 * f.natDegree) : False := by
  refine Data.excluded_59_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(59,4)`: 8 links. -/
theorem wired_59_4 (E0 : RankExcl ℂ Recs.r246)
    (E1 : RankExcl ℂ Recs.r247)
    (E2 : RankExcl ℂ Recs.r248)
    (E3 : RankExcl ℂ Recs.r249)
    (E4 : RankExcl ℂ Recs.r250)
    (E5 : RankExcl ℂ Recs.r251)
    (E6 : RankExcl ℂ Recs.r252)
    (E7 : RankExcl ℂ Recs.r253)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 58) f 59 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 58) f 59) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 59 * f.natDegree) : False := by
  refine Data.excluded_59_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(60,3)`: 3 links. -/
theorem wired_60_3 (E0 : RankExcl ℂ Recs.r1213)
    (E1 : RankExcl ℂ Recs.r1214)
    (E2 : RankExcl ℂ Recs.r1215)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 59) f 60 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 59) f 60) → τ = tstar)
    (hlo : 59 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 30 * f.natDegree) : False := by
  refine Data.excluded_60_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(60,4)`: 6 links. -/
theorem wired_60_4 (E0 : RankExcl ℂ Recs.r254)
    (E1 : RankExcl ℂ Recs.r255)
    (E2 : RankExcl ℂ Recs.r256)
    (E3 : RankExcl ℂ Recs.r257)
    (E4 : RankExcl ℂ Recs.r258)
    (E5 : RankExcl ℂ Recs.r259)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 59) f 60 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 59) f 60) → τ = tstar)
    (hlo : 59 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 20 * f.natDegree) : False := by
  refine Data.excluded_60_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(60,5)`: 2 links. -/
theorem wired_60_5 (E0 : RankExcl ℂ Recs.r874)
    (E1 : RankExcl ℂ Recs.r875)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 59) f 60 ∧ τ ∉ marksP (pg 4) g 5) ∨
      (τ ∈ marksP (pg 4) g 5 ∧ τ ∉ marksP (pg 59) f 60) → τ = tstar)
    (hlo : 59 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 5) (hhi : (g.natDegree : Int) * 1 < 15 * f.natDegree) : False := by
  refine Data.excluded_60_5 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc

/-- `(61,3)`: 3 links. -/
theorem wired_61_3 (E0 : RankExcl ℂ Recs.r1216)
    (E1 : RankExcl ℂ Recs.r1217)
    (E2 : RankExcl ℂ Recs.r1218)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 60) f 61 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 60) f 61) → τ = tstar)
    (hlo : 20 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 61 * f.natDegree) : False := by
  refine Data.excluded_61_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(61,4)`: 6 links. -/
theorem wired_61_4 (E0 : RankExcl ℂ Recs.r260)
    (E1 : RankExcl ℂ Recs.r261)
    (E2 : RankExcl ℂ Recs.r262)
    (E3 : RankExcl ℂ Recs.r263)
    (E4 : RankExcl ℂ Recs.r264)
    (E5 : RankExcl ℂ Recs.r265)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 60) f 61 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 60) f 61) → τ = tstar)
    (hlo : 15 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 61 * f.natDegree) : False := by
  refine Data.excluded_61_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(62,3)`: 3 links. -/
theorem wired_62_3 (E0 : RankExcl ℂ Recs.r1219)
    (E1 : RankExcl ℂ Recs.r1220)
    (E2 : RankExcl ℂ Recs.r1221)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 61) f 62 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 61) f 62) → τ = tstar)
    (hlo : 61 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 31 * f.natDegree) : False := by
  refine Data.excluded_62_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(62,4)`: 8 links. -/
theorem wired_62_4 (E0 : RankExcl ℂ Recs.r266)
    (E1 : RankExcl ℂ Recs.r267)
    (E2 : RankExcl ℂ Recs.r268)
    (E3 : RankExcl ℂ Recs.r269)
    (E4 : RankExcl ℂ Recs.r270)
    (E5 : RankExcl ℂ Recs.r271)
    (E6 : RankExcl ℂ Recs.r272)
    (E7 : RankExcl ℂ Recs.r273)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 61) f 62 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 61) f 62) → τ = tstar)
    (hlo : 61 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 62 * f.natDegree) : False := by
  refine Data.excluded_62_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(63,3)`: 3 links. -/
theorem wired_63_3 (E0 : RankExcl ℂ Recs.r1222)
    (E1 : RankExcl ℂ Recs.r1223)
    (E2 : RankExcl ℂ Recs.r1224)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 62) f 63 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 62) f 63) → τ = tstar)
    (hlo : 62 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 63 * f.natDegree) : False := by
  refine Data.excluded_63_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(63,4)`: 7 links. -/
theorem wired_63_4 (E0 : RankExcl ℂ Recs.r274)
    (E1 : RankExcl ℂ Recs.r275)
    (E2 : RankExcl ℂ Recs.r276)
    (E3 : RankExcl ℂ Recs.r277)
    (E4 : RankExcl ℂ Recs.r278)
    (E5 : RankExcl ℂ Recs.r279)
    (E6 : RankExcl ℂ Recs.r280)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 62) f 63 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 62) f 63) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 21 * f.natDegree) : False := by
  refine Data.excluded_63_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(64,3)`: 3 links. -/
theorem wired_64_3 (E0 : RankExcl ℂ Recs.r1225)
    (E1 : RankExcl ℂ Recs.r1226)
    (E2 : RankExcl ℂ Recs.r1227)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 63) f 64 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 63) f 64) → τ = tstar)
    (hlo : 21 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 32 * f.natDegree) : False := by
  refine Data.excluded_64_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(64,4)`: 6 links. -/
theorem wired_64_4 (E0 : RankExcl ℂ Recs.r281)
    (E1 : RankExcl ℂ Recs.r282)
    (E2 : RankExcl ℂ Recs.r283)
    (E3 : RankExcl ℂ Recs.r284)
    (E4 : RankExcl ℂ Recs.r285)
    (E5 : RankExcl ℂ Recs.r286)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 63) f 64 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 63) f 64) → τ = tstar)
    (hlo : 63 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 64 * f.natDegree) : False := by
  refine Data.excluded_64_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(65,3)`: 3 links. -/
theorem wired_65_3 (E0 : RankExcl ℂ Recs.r1228)
    (E1 : RankExcl ℂ Recs.r1229)
    (E2 : RankExcl ℂ Recs.r1230)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 64) f 65 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 64) f 65) → τ = tstar)
    (hlo : 64 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 65 * f.natDegree) : False := by
  refine Data.excluded_65_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(65,4)`: 8 links. -/
theorem wired_65_4 (E0 : RankExcl ℂ Recs.r287)
    (E1 : RankExcl ℂ Recs.r288)
    (E2 : RankExcl ℂ Recs.r289)
    (E3 : RankExcl ℂ Recs.r290)
    (E4 : RankExcl ℂ Recs.r291)
    (E5 : RankExcl ℂ Recs.r292)
    (E6 : RankExcl ℂ Recs.r293)
    (E7 : RankExcl ℂ Recs.r294)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 64) f 65 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 64) f 65) → τ = tstar)
    (hlo : 16 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 65 * f.natDegree) : False := by
  refine Data.excluded_65_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(66,3)`: 3 links. -/
theorem wired_66_3 (E0 : RankExcl ℂ Recs.r1231)
    (E1 : RankExcl ℂ Recs.r1232)
    (E2 : RankExcl ℂ Recs.r1233)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 65) f 66 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 65) f 66) → τ = tstar)
    (hlo : 65 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 33 * f.natDegree) : False := by
  refine Data.excluded_66_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(66,4)`: 7 links. -/
theorem wired_66_4 (E0 : RankExcl ℂ Recs.r295)
    (E1 : RankExcl ℂ Recs.r296)
    (E2 : RankExcl ℂ Recs.r297)
    (E3 : RankExcl ℂ Recs.r298)
    (E4 : RankExcl ℂ Recs.r299)
    (E5 : RankExcl ℂ Recs.r300)
    (E6 : RankExcl ℂ Recs.r301)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 65) f 66 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 65) f 66) → τ = tstar)
    (hlo : 65 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 22 * f.natDegree) : False := by
  refine Data.excluded_66_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(67,3)`: 3 links. -/
theorem wired_67_3 (E0 : RankExcl ℂ Recs.r1234)
    (E1 : RankExcl ℂ Recs.r1235)
    (E2 : RankExcl ℂ Recs.r1236)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 66) f 67 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 66) f 67) → τ = tstar)
    (hlo : 22 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 67 * f.natDegree) : False := by
  refine Data.excluded_67_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(67,4)`: 6 links. -/
theorem wired_67_4 (E0 : RankExcl ℂ Recs.r302)
    (E1 : RankExcl ℂ Recs.r303)
    (E2 : RankExcl ℂ Recs.r304)
    (E3 : RankExcl ℂ Recs.r305)
    (E4 : RankExcl ℂ Recs.r306)
    (E5 : RankExcl ℂ Recs.r307)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 66) f 67 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 66) f 67) → τ = tstar)
    (hlo : 33 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 67 * f.natDegree) : False := by
  refine Data.excluded_67_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(68,3)`: 3 links. -/
theorem wired_68_3 (E0 : RankExcl ℂ Recs.r1237)
    (E1 : RankExcl ℂ Recs.r1238)
    (E2 : RankExcl ℂ Recs.r1239)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 67) f 68 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 67) f 68) → τ = tstar)
    (hlo : 67 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 34 * f.natDegree) : False := by
  refine Data.excluded_68_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(68,4)`: 7 links. -/
theorem wired_68_4 (E0 : RankExcl ℂ Recs.r308)
    (E1 : RankExcl ℂ Recs.r309)
    (E2 : RankExcl ℂ Recs.r310)
    (E3 : RankExcl ℂ Recs.r311)
    (E4 : RankExcl ℂ Recs.r312)
    (E5 : RankExcl ℂ Recs.r313)
    (E6 : RankExcl ℂ Recs.r314)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 67) f 68 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 67) f 68) → τ = tstar)
    (hlo : 67 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 68 * f.natDegree) : False := by
  refine Data.excluded_68_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(69,3)`: 3 links. -/
theorem wired_69_3 (E0 : RankExcl ℂ Recs.r1240)
    (E1 : RankExcl ℂ Recs.r1241)
    (E2 : RankExcl ℂ Recs.r1242)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 68) f 69 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 68) f 69) → τ = tstar)
    (hlo : 68 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 69 * f.natDegree) : False := by
  refine Data.excluded_69_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(69,4)`: 7 links. -/
theorem wired_69_4 (E0 : RankExcl ℂ Recs.r315)
    (E1 : RankExcl ℂ Recs.r316)
    (E2 : RankExcl ℂ Recs.r317)
    (E3 : RankExcl ℂ Recs.r318)
    (E4 : RankExcl ℂ Recs.r319)
    (E5 : RankExcl ℂ Recs.r320)
    (E6 : RankExcl ℂ Recs.r321)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 68) f 69 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 68) f 69) → τ = tstar)
    (hlo : 17 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 23 * f.natDegree) : False := by
  refine Data.excluded_69_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(70,3)`: 3 links. -/
theorem wired_70_3 (E0 : RankExcl ℂ Recs.r1243)
    (E1 : RankExcl ℂ Recs.r1244)
    (E2 : RankExcl ℂ Recs.r1245)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 69) f 70 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 69) f 70) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 35 * f.natDegree) : False := by
  refine Data.excluded_70_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(70,4)`: 6 links. -/
theorem wired_70_4 (E0 : RankExcl ℂ Recs.r322)
    (E1 : RankExcl ℂ Recs.r323)
    (E2 : RankExcl ℂ Recs.r324)
    (E3 : RankExcl ℂ Recs.r325)
    (E4 : RankExcl ℂ Recs.r326)
    (E5 : RankExcl ℂ Recs.r327)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 69) f 70 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 69) f 70) → τ = tstar)
    (hlo : 69 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 70 * f.natDegree) : False := by
  refine Data.excluded_70_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(71,3)`: 3 links. -/
theorem wired_71_3 (E0 : RankExcl ℂ Recs.r1246)
    (E1 : RankExcl ℂ Recs.r1247)
    (E2 : RankExcl ℂ Recs.r1248)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 70) f 71 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 70) f 71) → τ = tstar)
    (hlo : 70 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 71 * f.natDegree) : False := by
  refine Data.excluded_71_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(71,4)`: 8 links. -/
theorem wired_71_4 (E0 : RankExcl ℂ Recs.r328)
    (E1 : RankExcl ℂ Recs.r329)
    (E2 : RankExcl ℂ Recs.r330)
    (E3 : RankExcl ℂ Recs.r331)
    (E4 : RankExcl ℂ Recs.r332)
    (E5 : RankExcl ℂ Recs.r333)
    (E6 : RankExcl ℂ Recs.r334)
    (E7 : RankExcl ℂ Recs.r335)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 70) f 71 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 70) f 71) → τ = tstar)
    (hlo : 35 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 71 * f.natDegree) : False := by
  refine Data.excluded_71_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(72,3)`: 3 links. -/
theorem wired_72_3 (E0 : RankExcl ℂ Recs.r1249)
    (E1 : RankExcl ℂ Recs.r1250)
    (E2 : RankExcl ℂ Recs.r1251)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 71) f 72 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 71) f 72) → τ = tstar)
    (hlo : 71 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 36 * f.natDegree) : False := by
  refine Data.excluded_72_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(72,4)`: 7 links. -/
theorem wired_72_4 (E0 : RankExcl ℂ Recs.r336)
    (E1 : RankExcl ℂ Recs.r337)
    (E2 : RankExcl ℂ Recs.r338)
    (E3 : RankExcl ℂ Recs.r339)
    (E4 : RankExcl ℂ Recs.r340)
    (E5 : RankExcl ℂ Recs.r341)
    (E6 : RankExcl ℂ Recs.r342)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 71) f 72 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 71) f 72) → τ = tstar)
    (hlo : 71 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 24 * f.natDegree) : False := by
  refine Data.excluded_72_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(73,3)`: 3 links. -/
theorem wired_73_3 (E0 : RankExcl ℂ Recs.r1252)
    (E1 : RankExcl ℂ Recs.r1253)
    (E2 : RankExcl ℂ Recs.r1254)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 72) f 73 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 72) f 73) → τ = tstar)
    (hlo : 24 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 73 * f.natDegree) : False := by
  refine Data.excluded_73_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(73,4)`: 7 links. -/
theorem wired_73_4 (E0 : RankExcl ℂ Recs.r343)
    (E1 : RankExcl ℂ Recs.r344)
    (E2 : RankExcl ℂ Recs.r345)
    (E3 : RankExcl ℂ Recs.r346)
    (E4 : RankExcl ℂ Recs.r347)
    (E5 : RankExcl ℂ Recs.r348)
    (E6 : RankExcl ℂ Recs.r349)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 72) f 73 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 72) f 73) → τ = tstar)
    (hlo : 18 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 73 * f.natDegree) : False := by
  refine Data.excluded_73_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(74,3)`: 3 links. -/
theorem wired_74_3 (E0 : RankExcl ℂ Recs.r1255)
    (E1 : RankExcl ℂ Recs.r1256)
    (E2 : RankExcl ℂ Recs.r1257)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 73) f 74 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 73) f 74) → τ = tstar)
    (hlo : 73 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 37 * f.natDegree) : False := by
  refine Data.excluded_74_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(74,4)`: 8 links. -/
theorem wired_74_4 (E0 : RankExcl ℂ Recs.r350)
    (E1 : RankExcl ℂ Recs.r351)
    (E2 : RankExcl ℂ Recs.r352)
    (E3 : RankExcl ℂ Recs.r353)
    (E4 : RankExcl ℂ Recs.r354)
    (E5 : RankExcl ℂ Recs.r355)
    (E6 : RankExcl ℂ Recs.r356)
    (E7 : RankExcl ℂ Recs.r357)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 73) f 74 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 73) f 74) → τ = tstar)
    (hlo : 73 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 74 * f.natDegree) : False := by
  refine Data.excluded_74_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(75,3)`: 3 links. -/
theorem wired_75_3 (E0 : RankExcl ℂ Recs.r1258)
    (E1 : RankExcl ℂ Recs.r1259)
    (E2 : RankExcl ℂ Recs.r1260)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 74) f 75 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 74) f 75) → τ = tstar)
    (hlo : 74 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 75 * f.natDegree) : False := by
  refine Data.excluded_75_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(75,4)`: 6 links. -/
theorem wired_75_4 (E0 : RankExcl ℂ Recs.r358)
    (E1 : RankExcl ℂ Recs.r359)
    (E2 : RankExcl ℂ Recs.r360)
    (E3 : RankExcl ℂ Recs.r361)
    (E4 : RankExcl ℂ Recs.r362)
    (E5 : RankExcl ℂ Recs.r363)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 74) f 75 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 74) f 75) → τ = tstar)
    (hlo : 37 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 25 * f.natDegree) : False := by
  refine Data.excluded_75_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(76,3)`: 3 links. -/
theorem wired_76_3 (E0 : RankExcl ℂ Recs.r1261)
    (E1 : RankExcl ℂ Recs.r1262)
    (E2 : RankExcl ℂ Recs.r1263)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 75) f 76 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 75) f 76) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 38 * f.natDegree) : False := by
  refine Data.excluded_76_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(76,4)`: 7 links. -/
theorem wired_76_4 (E0 : RankExcl ℂ Recs.r364)
    (E1 : RankExcl ℂ Recs.r365)
    (E2 : RankExcl ℂ Recs.r366)
    (E3 : RankExcl ℂ Recs.r367)
    (E4 : RankExcl ℂ Recs.r368)
    (E5 : RankExcl ℂ Recs.r369)
    (E6 : RankExcl ℂ Recs.r370)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 75) f 76 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 75) f 76) → τ = tstar)
    (hlo : 75 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 76 * f.natDegree) : False := by
  refine Data.excluded_76_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(77,3)`: 3 links. -/
theorem wired_77_3 (E0 : RankExcl ℂ Recs.r1264)
    (E1 : RankExcl ℂ Recs.r1265)
    (E2 : RankExcl ℂ Recs.r1266)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 76) f 77 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 76) f 77) → τ = tstar)
    (hlo : 76 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 77 * f.natDegree) : False := by
  refine Data.excluded_77_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(77,4)`: 8 links. -/
theorem wired_77_4 (E0 : RankExcl ℂ Recs.r371)
    (E1 : RankExcl ℂ Recs.r372)
    (E2 : RankExcl ℂ Recs.r373)
    (E3 : RankExcl ℂ Recs.r374)
    (E4 : RankExcl ℂ Recs.r375)
    (E5 : RankExcl ℂ Recs.r376)
    (E6 : RankExcl ℂ Recs.r377)
    (E7 : RankExcl ℂ Recs.r378)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 76) f 77 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 76) f 77) → τ = tstar)
    (hlo : 19 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 77 * f.natDegree) : False := by
  refine Data.excluded_77_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(78,3)`: 3 links. -/
theorem wired_78_3 (E0 : RankExcl ℂ Recs.r1267)
    (E1 : RankExcl ℂ Recs.r1268)
    (E2 : RankExcl ℂ Recs.r1269)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 77) f 78 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 77) f 78) → τ = tstar)
    (hlo : 77 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 39 * f.natDegree) : False := by
  refine Data.excluded_78_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(78,4)`: 6 links. -/
theorem wired_78_4 (E0 : RankExcl ℂ Recs.r379)
    (E1 : RankExcl ℂ Recs.r380)
    (E2 : RankExcl ℂ Recs.r381)
    (E3 : RankExcl ℂ Recs.r382)
    (E4 : RankExcl ℂ Recs.r383)
    (E5 : RankExcl ℂ Recs.r384)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 77) f 78 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 77) f 78) → τ = tstar)
    (hlo : 77 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 26 * f.natDegree) : False := by
  refine Data.excluded_78_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(79,3)`: 3 links. -/
theorem wired_79_3 (E0 : RankExcl ℂ Recs.r1270)
    (E1 : RankExcl ℂ Recs.r1271)
    (E2 : RankExcl ℂ Recs.r1272)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 78) f 79 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 78) f 79) → τ = tstar)
    (hlo : 26 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 79 * f.natDegree) : False := by
  refine Data.excluded_79_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(79,4)`: 7 links. -/
theorem wired_79_4 (E0 : RankExcl ℂ Recs.r385)
    (E1 : RankExcl ℂ Recs.r386)
    (E2 : RankExcl ℂ Recs.r387)
    (E3 : RankExcl ℂ Recs.r388)
    (E4 : RankExcl ℂ Recs.r389)
    (E5 : RankExcl ℂ Recs.r390)
    (E6 : RankExcl ℂ Recs.r391)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 78) f 79 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 78) f 79) → τ = tstar)
    (hlo : 39 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 79 * f.natDegree) : False := by
  refine Data.excluded_79_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(80,3)`: 3 links. -/
theorem wired_80_3 (E0 : RankExcl ℂ Recs.r1273)
    (E1 : RankExcl ℂ Recs.r1274)
    (E2 : RankExcl ℂ Recs.r1275)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 79) f 80 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 79) f 80) → τ = tstar)
    (hlo : 79 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 40 * f.natDegree) : False := by
  refine Data.excluded_80_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(80,4)`: 8 links. -/
theorem wired_80_4 (E0 : RankExcl ℂ Recs.r392)
    (E1 : RankExcl ℂ Recs.r393)
    (E2 : RankExcl ℂ Recs.r394)
    (E3 : RankExcl ℂ Recs.r395)
    (E4 : RankExcl ℂ Recs.r396)
    (E5 : RankExcl ℂ Recs.r397)
    (E6 : RankExcl ℂ Recs.r398)
    (E7 : RankExcl ℂ Recs.r399)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 79) f 80 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 79) f 80) → τ = tstar)
    (hlo : 79 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 80 * f.natDegree) : False := by
  refine Data.excluded_80_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(81,3)`: 3 links. -/
theorem wired_81_3 (E0 : RankExcl ℂ Recs.r1276)
    (E1 : RankExcl ℂ Recs.r1277)
    (E2 : RankExcl ℂ Recs.r1278)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 80) f 81 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 80) f 81) → τ = tstar)
    (hlo : 80 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 81 * f.natDegree) : False := by
  refine Data.excluded_81_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(81,4)`: 6 links. -/
theorem wired_81_4 (E0 : RankExcl ℂ Recs.r400)
    (E1 : RankExcl ℂ Recs.r401)
    (E2 : RankExcl ℂ Recs.r402)
    (E3 : RankExcl ℂ Recs.r403)
    (E4 : RankExcl ℂ Recs.r404)
    (E5 : RankExcl ℂ Recs.r405)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 80) f 81 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 80) f 81) → τ = tstar)
    (hlo : 20 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 27 * f.natDegree) : False := by
  refine Data.excluded_81_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(82,3)`: 3 links. -/
theorem wired_82_3 (E0 : RankExcl ℂ Recs.r1279)
    (E1 : RankExcl ℂ Recs.r1280)
    (E2 : RankExcl ℂ Recs.r1281)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 81) f 82 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 81) f 82) → τ = tstar)
    (hlo : 27 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 41 * f.natDegree) : False := by
  refine Data.excluded_82_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(82,4)`: 7 links. -/
theorem wired_82_4 (E0 : RankExcl ℂ Recs.r406)
    (E1 : RankExcl ℂ Recs.r407)
    (E2 : RankExcl ℂ Recs.r408)
    (E3 : RankExcl ℂ Recs.r409)
    (E4 : RankExcl ℂ Recs.r410)
    (E5 : RankExcl ℂ Recs.r411)
    (E6 : RankExcl ℂ Recs.r412)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 81) f 82 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 81) f 82) → τ = tstar)
    (hlo : 81 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 82 * f.natDegree) : False := by
  refine Data.excluded_82_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(83,3)`: 3 links. -/
theorem wired_83_3 (E0 : RankExcl ℂ Recs.r1282)
    (E1 : RankExcl ℂ Recs.r1283)
    (E2 : RankExcl ℂ Recs.r1284)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 82) f 83 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 82) f 83) → τ = tstar)
    (hlo : 82 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 83 * f.natDegree) : False := by
  refine Data.excluded_83_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(83,4)`: 8 links. -/
theorem wired_83_4 (E0 : RankExcl ℂ Recs.r413)
    (E1 : RankExcl ℂ Recs.r414)
    (E2 : RankExcl ℂ Recs.r415)
    (E3 : RankExcl ℂ Recs.r416)
    (E4 : RankExcl ℂ Recs.r417)
    (E5 : RankExcl ℂ Recs.r418)
    (E6 : RankExcl ℂ Recs.r419)
    (E7 : RankExcl ℂ Recs.r420)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 82) f 83 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 82) f 83) → τ = tstar)
    (hlo : 41 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 83 * f.natDegree) : False := by
  refine Data.excluded_83_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(84,3)`: 3 links. -/
theorem wired_84_3 (E0 : RankExcl ℂ Recs.r1285)
    (E1 : RankExcl ℂ Recs.r1286)
    (E2 : RankExcl ℂ Recs.r1287)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 83) f 84 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 83) f 84) → τ = tstar)
    (hlo : 83 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 42 * f.natDegree) : False := by
  refine Data.excluded_84_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(84,4)`: 6 links. -/
theorem wired_84_4 (E0 : RankExcl ℂ Recs.r421)
    (E1 : RankExcl ℂ Recs.r422)
    (E2 : RankExcl ℂ Recs.r423)
    (E3 : RankExcl ℂ Recs.r424)
    (E4 : RankExcl ℂ Recs.r425)
    (E5 : RankExcl ℂ Recs.r426)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 83) f 84 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 83) f 84) → τ = tstar)
    (hlo : 83 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 28 * f.natDegree) : False := by
  refine Data.excluded_84_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(85,3)`: 3 links. -/
theorem wired_85_3 (E0 : RankExcl ℂ Recs.r1288)
    (E1 : RankExcl ℂ Recs.r1289)
    (E2 : RankExcl ℂ Recs.r1290)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 84) f 85 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 84) f 85) → τ = tstar)
    (hlo : 28 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 85 * f.natDegree) : False := by
  refine Data.excluded_85_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(85,4)`: 6 links. -/
theorem wired_85_4 (E0 : RankExcl ℂ Recs.r427)
    (E1 : RankExcl ℂ Recs.r428)
    (E2 : RankExcl ℂ Recs.r429)
    (E3 : RankExcl ℂ Recs.r430)
    (E4 : RankExcl ℂ Recs.r431)
    (E5 : RankExcl ℂ Recs.r432)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 84) f 85 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 84) f 85) → τ = tstar)
    (hlo : 21 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 85 * f.natDegree) : False := by
  refine Data.excluded_85_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(86,3)`: 3 links. -/
theorem wired_86_3 (E0 : RankExcl ℂ Recs.r1291)
    (E1 : RankExcl ℂ Recs.r1292)
    (E2 : RankExcl ℂ Recs.r1293)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 85) f 86 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 85) f 86) → τ = tstar)
    (hlo : 85 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 43 * f.natDegree) : False := by
  refine Data.excluded_86_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(86,4)`: 8 links. -/
theorem wired_86_4 (E0 : RankExcl ℂ Recs.r433)
    (E1 : RankExcl ℂ Recs.r434)
    (E2 : RankExcl ℂ Recs.r435)
    (E3 : RankExcl ℂ Recs.r436)
    (E4 : RankExcl ℂ Recs.r437)
    (E5 : RankExcl ℂ Recs.r438)
    (E6 : RankExcl ℂ Recs.r439)
    (E7 : RankExcl ℂ Recs.r440)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 85) f 86 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 85) f 86) → τ = tstar)
    (hlo : 85 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 86 * f.natDegree) : False := by
  refine Data.excluded_86_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(87,3)`: 3 links. -/
theorem wired_87_3 (E0 : RankExcl ℂ Recs.r1294)
    (E1 : RankExcl ℂ Recs.r1295)
    (E2 : RankExcl ℂ Recs.r1296)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 86) f 87 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 86) f 87) → τ = tstar)
    (hlo : 86 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 87 * f.natDegree) : False := by
  refine Data.excluded_87_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(87,4)`: 7 links. -/
theorem wired_87_4 (E0 : RankExcl ℂ Recs.r441)
    (E1 : RankExcl ℂ Recs.r442)
    (E2 : RankExcl ℂ Recs.r443)
    (E3 : RankExcl ℂ Recs.r444)
    (E4 : RankExcl ℂ Recs.r445)
    (E5 : RankExcl ℂ Recs.r446)
    (E6 : RankExcl ℂ Recs.r447)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 86) f 87 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 86) f 87) → τ = tstar)
    (hlo : 43 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 29 * f.natDegree) : False := by
  refine Data.excluded_87_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(88,3)`: 3 links. -/
theorem wired_88_3 (E0 : RankExcl ℂ Recs.r1297)
    (E1 : RankExcl ℂ Recs.r1298)
    (E2 : RankExcl ℂ Recs.r1299)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 87) f 88 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 87) f 88) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 44 * f.natDegree) : False := by
  refine Data.excluded_88_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(88,4)`: 6 links. -/
theorem wired_88_4 (E0 : RankExcl ℂ Recs.r448)
    (E1 : RankExcl ℂ Recs.r449)
    (E2 : RankExcl ℂ Recs.r450)
    (E3 : RankExcl ℂ Recs.r451)
    (E4 : RankExcl ℂ Recs.r452)
    (E5 : RankExcl ℂ Recs.r453)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 87) f 88 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 87) f 88) → τ = tstar)
    (hlo : 87 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 88 * f.natDegree) : False := by
  refine Data.excluded_88_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(89,3)`: 3 links. -/
theorem wired_89_3 (E0 : RankExcl ℂ Recs.r1300)
    (E1 : RankExcl ℂ Recs.r1301)
    (E2 : RankExcl ℂ Recs.r1302)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 88) f 89 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 88) f 89) → τ = tstar)
    (hlo : 88 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 89 * f.natDegree) : False := by
  refine Data.excluded_89_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(89,4)`: 8 links. -/
theorem wired_89_4 (E0 : RankExcl ℂ Recs.r454)
    (E1 : RankExcl ℂ Recs.r455)
    (E2 : RankExcl ℂ Recs.r456)
    (E3 : RankExcl ℂ Recs.r457)
    (E4 : RankExcl ℂ Recs.r458)
    (E5 : RankExcl ℂ Recs.r459)
    (E6 : RankExcl ℂ Recs.r460)
    (E7 : RankExcl ℂ Recs.r461)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 88) f 89 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 88) f 89) → τ = tstar)
    (hlo : 22 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 89 * f.natDegree) : False := by
  refine Data.excluded_89_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(90,3)`: 3 links. -/
theorem wired_90_3 (E0 : RankExcl ℂ Recs.r1303)
    (E1 : RankExcl ℂ Recs.r1304)
    (E2 : RankExcl ℂ Recs.r1305)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 89) f 90 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 89) f 90) → τ = tstar)
    (hlo : 89 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 45 * f.natDegree) : False := by
  refine Data.excluded_90_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(90,4)`: 7 links. -/
theorem wired_90_4 (E0 : RankExcl ℂ Recs.r462)
    (E1 : RankExcl ℂ Recs.r463)
    (E2 : RankExcl ℂ Recs.r464)
    (E3 : RankExcl ℂ Recs.r465)
    (E4 : RankExcl ℂ Recs.r466)
    (E5 : RankExcl ℂ Recs.r467)
    (E6 : RankExcl ℂ Recs.r468)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 89) f 90 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 89) f 90) → τ = tstar)
    (hlo : 89 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 30 * f.natDegree) : False := by
  refine Data.excluded_90_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(91,3)`: 3 links. -/
theorem wired_91_3 (E0 : RankExcl ℂ Recs.r1306)
    (E1 : RankExcl ℂ Recs.r1307)
    (E2 : RankExcl ℂ Recs.r1308)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 90) f 91 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 90) f 91) → τ = tstar)
    (hlo : 30 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 91 * f.natDegree) : False := by
  refine Data.excluded_91_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(91,4)`: 6 links. -/
theorem wired_91_4 (E0 : RankExcl ℂ Recs.r469)
    (E1 : RankExcl ℂ Recs.r470)
    (E2 : RankExcl ℂ Recs.r471)
    (E3 : RankExcl ℂ Recs.r472)
    (E4 : RankExcl ℂ Recs.r473)
    (E5 : RankExcl ℂ Recs.r474)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 90) f 91 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 90) f 91) → τ = tstar)
    (hlo : 45 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 91 * f.natDegree) : False := by
  refine Data.excluded_91_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(92,3)`: 3 links. -/
theorem wired_92_3 (E0 : RankExcl ℂ Recs.r1309)
    (E1 : RankExcl ℂ Recs.r1310)
    (E2 : RankExcl ℂ Recs.r1311)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 91) f 92 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 91) f 92) → τ = tstar)
    (hlo : 91 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 46 * f.natDegree) : False := by
  refine Data.excluded_92_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(92,4)`: 8 links. -/
theorem wired_92_4 (E0 : RankExcl ℂ Recs.r475)
    (E1 : RankExcl ℂ Recs.r476)
    (E2 : RankExcl ℂ Recs.r477)
    (E3 : RankExcl ℂ Recs.r478)
    (E4 : RankExcl ℂ Recs.r479)
    (E5 : RankExcl ℂ Recs.r480)
    (E6 : RankExcl ℂ Recs.r481)
    (E7 : RankExcl ℂ Recs.r482)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 91) f 92 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 91) f 92) → τ = tstar)
    (hlo : 91 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 92 * f.natDegree) : False := by
  refine Data.excluded_92_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(93,3)`: 3 links. -/
theorem wired_93_3 (E0 : RankExcl ℂ Recs.r1312)
    (E1 : RankExcl ℂ Recs.r1313)
    (E2 : RankExcl ℂ Recs.r1314)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 92) f 93 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 92) f 93) → τ = tstar)
    (hlo : 92 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 93 * f.natDegree) : False := by
  refine Data.excluded_93_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(93,4)`: 7 links. -/
theorem wired_93_4 (E0 : RankExcl ℂ Recs.r483)
    (E1 : RankExcl ℂ Recs.r484)
    (E2 : RankExcl ℂ Recs.r485)
    (E3 : RankExcl ℂ Recs.r486)
    (E4 : RankExcl ℂ Recs.r487)
    (E5 : RankExcl ℂ Recs.r488)
    (E6 : RankExcl ℂ Recs.r489)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 92) f 93 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 92) f 93) → τ = tstar)
    (hlo : 23 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 31 * f.natDegree) : False := by
  refine Data.excluded_93_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(94,3)`: 3 links. -/
theorem wired_94_3 (E0 : RankExcl ℂ Recs.r1315)
    (E1 : RankExcl ℂ Recs.r1316)
    (E2 : RankExcl ℂ Recs.r1317)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 93) f 94 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 93) f 94) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 47 * f.natDegree) : False := by
  refine Data.excluded_94_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(94,4)`: 6 links. -/
theorem wired_94_4 (E0 : RankExcl ℂ Recs.r490)
    (E1 : RankExcl ℂ Recs.r491)
    (E2 : RankExcl ℂ Recs.r492)
    (E3 : RankExcl ℂ Recs.r493)
    (E4 : RankExcl ℂ Recs.r494)
    (E5 : RankExcl ℂ Recs.r495)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 93) f 94 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 93) f 94) → τ = tstar)
    (hlo : 93 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 94 * f.natDegree) : False := by
  refine Data.excluded_94_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(95,3)`: 3 links. -/
theorem wired_95_3 (E0 : RankExcl ℂ Recs.r1318)
    (E1 : RankExcl ℂ Recs.r1319)
    (E2 : RankExcl ℂ Recs.r1320)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 94) f 95 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 94) f 95) → τ = tstar)
    (hlo : 94 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 95 * f.natDegree) : False := by
  refine Data.excluded_95_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(95,4)`: 8 links. -/
theorem wired_95_4 (E0 : RankExcl ℂ Recs.r496)
    (E1 : RankExcl ℂ Recs.r497)
    (E2 : RankExcl ℂ Recs.r498)
    (E3 : RankExcl ℂ Recs.r499)
    (E4 : RankExcl ℂ Recs.r500)
    (E5 : RankExcl ℂ Recs.r501)
    (E6 : RankExcl ℂ Recs.r502)
    (E7 : RankExcl ℂ Recs.r503)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 94) f 95 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 94) f 95) → τ = tstar)
    (hlo : 47 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 95 * f.natDegree) : False := by
  refine Data.excluded_95_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(96,3)`: 3 links. -/
theorem wired_96_3 (E0 : RankExcl ℂ Recs.r1321)
    (E1 : RankExcl ℂ Recs.r1322)
    (E2 : RankExcl ℂ Recs.r1323)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 95) f 96 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 95) f 96) → τ = tstar)
    (hlo : 95 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 48 * f.natDegree) : False := by
  refine Data.excluded_96_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(96,4)`: 7 links. -/
theorem wired_96_4 (E0 : RankExcl ℂ Recs.r504)
    (E1 : RankExcl ℂ Recs.r505)
    (E2 : RankExcl ℂ Recs.r506)
    (E3 : RankExcl ℂ Recs.r507)
    (E4 : RankExcl ℂ Recs.r508)
    (E5 : RankExcl ℂ Recs.r509)
    (E6 : RankExcl ℂ Recs.r510)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 95) f 96 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 95) f 96) → τ = tstar)
    (hlo : 95 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 32 * f.natDegree) : False := by
  refine Data.excluded_96_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(97,3)`: 3 links. -/
theorem wired_97_3 (E0 : RankExcl ℂ Recs.r1324)
    (E1 : RankExcl ℂ Recs.r1325)
    (E2 : RankExcl ℂ Recs.r1326)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 96) f 97 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 96) f 97) → τ = tstar)
    (hlo : 32 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 97 * f.natDegree) : False := by
  refine Data.excluded_97_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(97,4)`: 6 links. -/
theorem wired_97_4 (E0 : RankExcl ℂ Recs.r511)
    (E1 : RankExcl ℂ Recs.r512)
    (E2 : RankExcl ℂ Recs.r513)
    (E3 : RankExcl ℂ Recs.r514)
    (E4 : RankExcl ℂ Recs.r515)
    (E5 : RankExcl ℂ Recs.r516)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 96) f 97 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 96) f 97) → τ = tstar)
    (hlo : 24 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 97 * f.natDegree) : False := by
  refine Data.excluded_97_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(98,3)`: 3 links. -/
theorem wired_98_3 (E0 : RankExcl ℂ Recs.r1327)
    (E1 : RankExcl ℂ Recs.r1328)
    (E2 : RankExcl ℂ Recs.r1329)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 97) f 98 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 97) f 98) → τ = tstar)
    (hlo : 97 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 49 * f.natDegree) : False := by
  refine Data.excluded_98_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(98,4)`: 9 links. -/
theorem wired_98_4 (E0 : RankExcl ℂ Recs.r517)
    (E1 : RankExcl ℂ Recs.r518)
    (E2 : RankExcl ℂ Recs.r519)
    (E3 : RankExcl ℂ Recs.r520)
    (E4 : RankExcl ℂ Recs.r521)
    (E5 : RankExcl ℂ Recs.r522)
    (E6 : RankExcl ℂ Recs.r523)
    (E7 : RankExcl ℂ Recs.r524)
    (E8 : RankExcl ℂ Recs.r525)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 97) f 98 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 97) f 98) → τ = tstar)
    (hlo : 97 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 98 * f.natDegree) : False := by
  refine Data.excluded_98_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(99,3)`: 3 links. -/
theorem wired_99_3 (E0 : RankExcl ℂ Recs.r1330)
    (E1 : RankExcl ℂ Recs.r1331)
    (E2 : RankExcl ℂ Recs.r1332)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 98) f 99 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 98) f 99) → τ = tstar)
    (hlo : 98 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 99 * f.natDegree) : False := by
  refine Data.excluded_99_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(99,4)`: 7 links. -/
theorem wired_99_4 (E0 : RankExcl ℂ Recs.r526)
    (E1 : RankExcl ℂ Recs.r527)
    (E2 : RankExcl ℂ Recs.r528)
    (E3 : RankExcl ℂ Recs.r529)
    (E4 : RankExcl ℂ Recs.r530)
    (E5 : RankExcl ℂ Recs.r531)
    (E6 : RankExcl ℂ Recs.r532)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 98) f 99 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 98) f 99) → τ = tstar)
    (hlo : 49 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 33 * f.natDegree) : False := by
  refine Data.excluded_99_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(100,3)`: 3 links. -/
theorem wired_100_3 (E0 : RankExcl ℂ Recs.r1333)
    (E1 : RankExcl ℂ Recs.r1334)
    (E2 : RankExcl ℂ Recs.r1335)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 99) f 100 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 99) f 100) → τ = tstar)
    (hlo : 33 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 50 * f.natDegree) : False := by
  refine Data.excluded_100_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(100,4)`: 6 links. -/
theorem wired_100_4 (E0 : RankExcl ℂ Recs.r533)
    (E1 : RankExcl ℂ Recs.r534)
    (E2 : RankExcl ℂ Recs.r535)
    (E3 : RankExcl ℂ Recs.r536)
    (E4 : RankExcl ℂ Recs.r537)
    (E5 : RankExcl ℂ Recs.r538)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 99) f 100 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 99) f 100) → τ = tstar)
    (hlo : 99 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 100 * f.natDegree) : False := by
  refine Data.excluded_100_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc

/-- `(101,3)`: 3 links. -/
theorem wired_101_3 (E0 : RankExcl ℂ Recs.r1336)
    (E1 : RankExcl ℂ Recs.r1337)
    (E2 : RankExcl ℂ Recs.r1338)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 100) f 101 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 100) f 101) → τ = tstar)
    (hlo : 100 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 101 * f.natDegree) : False := by
  refine Data.excluded_101_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(101,4)`: 9 links. -/
theorem wired_101_4 (E0 : RankExcl ℂ Recs.r539)
    (E1 : RankExcl ℂ Recs.r540)
    (E2 : RankExcl ℂ Recs.r541)
    (E3 : RankExcl ℂ Recs.r542)
    (E4 : RankExcl ℂ Recs.r543)
    (E5 : RankExcl ℂ Recs.r544)
    (E6 : RankExcl ℂ Recs.r545)
    (E7 : RankExcl ℂ Recs.r546)
    (E8 : RankExcl ℂ Recs.r547)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 100) f 101 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 100) f 101) → τ = tstar)
    (hlo : 25 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 101 * f.natDegree) : False := by
  refine Data.excluded_101_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(102,3)`: 3 links. -/
theorem wired_102_3 (E0 : RankExcl ℂ Recs.r1339)
    (E1 : RankExcl ℂ Recs.r1340)
    (E2 : RankExcl ℂ Recs.r1341)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 101) f 102 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 101) f 102) → τ = tstar)
    (hlo : 101 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 51 * f.natDegree) : False := by
  refine Data.excluded_102_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(102,4)`: 7 links. -/
theorem wired_102_4 (E0 : RankExcl ℂ Recs.r548)
    (E1 : RankExcl ℂ Recs.r549)
    (E2 : RankExcl ℂ Recs.r550)
    (E3 : RankExcl ℂ Recs.r551)
    (E4 : RankExcl ℂ Recs.r552)
    (E5 : RankExcl ℂ Recs.r553)
    (E6 : RankExcl ℂ Recs.r554)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 101) f 102 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 101) f 102) → τ = tstar)
    (hlo : 101 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 34 * f.natDegree) : False := by
  refine Data.excluded_102_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(103,3)`: 3 links. -/
theorem wired_103_3 (E0 : RankExcl ℂ Recs.r1342)
    (E1 : RankExcl ℂ Recs.r1343)
    (E2 : RankExcl ℂ Recs.r1344)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 102) f 103 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 102) f 103) → τ = tstar)
    (hlo : 34 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 103 * f.natDegree) : False := by
  refine Data.excluded_103_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(103,4)`: 7 links. -/
theorem wired_103_4 (E0 : RankExcl ℂ Recs.r555)
    (E1 : RankExcl ℂ Recs.r556)
    (E2 : RankExcl ℂ Recs.r557)
    (E3 : RankExcl ℂ Recs.r558)
    (E4 : RankExcl ℂ Recs.r559)
    (E5 : RankExcl ℂ Recs.r560)
    (E6 : RankExcl ℂ Recs.r561)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 102) f 103 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 102) f 103) → τ = tstar)
    (hlo : 51 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 103 * f.natDegree) : False := by
  refine Data.excluded_103_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(104,3)`: 3 links. -/
theorem wired_104_3 (E0 : RankExcl ℂ Recs.r1345)
    (E1 : RankExcl ℂ Recs.r1346)
    (E2 : RankExcl ℂ Recs.r1347)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 103) f 104 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 103) f 104) → τ = tstar)
    (hlo : 103 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 52 * f.natDegree) : False := by
  refine Data.excluded_104_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(104,4)`: 9 links. -/
theorem wired_104_4 (E0 : RankExcl ℂ Recs.r562)
    (E1 : RankExcl ℂ Recs.r563)
    (E2 : RankExcl ℂ Recs.r564)
    (E3 : RankExcl ℂ Recs.r565)
    (E4 : RankExcl ℂ Recs.r566)
    (E5 : RankExcl ℂ Recs.r567)
    (E6 : RankExcl ℂ Recs.r568)
    (E7 : RankExcl ℂ Recs.r569)
    (E8 : RankExcl ℂ Recs.r570)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 103) f 104 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 103) f 104) → τ = tstar)
    (hlo : 103 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 104 * f.natDegree) : False := by
  refine Data.excluded_104_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(105,3)`: 3 links. -/
theorem wired_105_3 (E0 : RankExcl ℂ Recs.r1348)
    (E1 : RankExcl ℂ Recs.r1349)
    (E2 : RankExcl ℂ Recs.r1350)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 104) f 105 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 104) f 105) → τ = tstar)
    (hlo : 104 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 105 * f.natDegree) : False := by
  refine Data.excluded_105_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(105,4)`: 7 links. -/
theorem wired_105_4 (E0 : RankExcl ℂ Recs.r571)
    (E1 : RankExcl ℂ Recs.r572)
    (E2 : RankExcl ℂ Recs.r573)
    (E3 : RankExcl ℂ Recs.r574)
    (E4 : RankExcl ℂ Recs.r575)
    (E5 : RankExcl ℂ Recs.r576)
    (E6 : RankExcl ℂ Recs.r577)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 104) f 105 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 104) f 105) → τ = tstar)
    (hlo : 26 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 35 * f.natDegree) : False := by
  refine Data.excluded_105_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(106,3)`: 3 links. -/
theorem wired_106_3 (E0 : RankExcl ℂ Recs.r1351)
    (E1 : RankExcl ℂ Recs.r1352)
    (E2 : RankExcl ℂ Recs.r1353)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 105) f 106 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 105) f 106) → τ = tstar)
    (hlo : 35 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 53 * f.natDegree) : False := by
  refine Data.excluded_106_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(106,4)`: 7 links. -/
theorem wired_106_4 (E0 : RankExcl ℂ Recs.r578)
    (E1 : RankExcl ℂ Recs.r579)
    (E2 : RankExcl ℂ Recs.r580)
    (E3 : RankExcl ℂ Recs.r581)
    (E4 : RankExcl ℂ Recs.r582)
    (E5 : RankExcl ℂ Recs.r583)
    (E6 : RankExcl ℂ Recs.r584)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 105) f 106 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 105) f 106) → τ = tstar)
    (hlo : 105 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 106 * f.natDegree) : False := by
  refine Data.excluded_106_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(107,3)`: 3 links. -/
theorem wired_107_3 (E0 : RankExcl ℂ Recs.r1354)
    (E1 : RankExcl ℂ Recs.r1355)
    (E2 : RankExcl ℂ Recs.r1356)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 106) f 107 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 106) f 107) → τ = tstar)
    (hlo : 106 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 107 * f.natDegree) : False := by
  refine Data.excluded_107_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(107,4)`: 9 links. -/
theorem wired_107_4 (E0 : RankExcl ℂ Recs.r585)
    (E1 : RankExcl ℂ Recs.r586)
    (E2 : RankExcl ℂ Recs.r587)
    (E3 : RankExcl ℂ Recs.r588)
    (E4 : RankExcl ℂ Recs.r589)
    (E5 : RankExcl ℂ Recs.r590)
    (E6 : RankExcl ℂ Recs.r591)
    (E7 : RankExcl ℂ Recs.r592)
    (E8 : RankExcl ℂ Recs.r593)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 106) f 107 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 106) f 107) → τ = tstar)
    (hlo : 53 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 107 * f.natDegree) : False := by
  refine Data.excluded_107_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(108,3)`: 3 links. -/
theorem wired_108_3 (E0 : RankExcl ℂ Recs.r1357)
    (E1 : RankExcl ℂ Recs.r1358)
    (E2 : RankExcl ℂ Recs.r1359)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 107) f 108 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 107) f 108) → τ = tstar)
    (hlo : 107 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 54 * f.natDegree) : False := by
  refine Data.excluded_108_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(108,4)`: 7 links. -/
theorem wired_108_4 (E0 : RankExcl ℂ Recs.r594)
    (E1 : RankExcl ℂ Recs.r595)
    (E2 : RankExcl ℂ Recs.r596)
    (E3 : RankExcl ℂ Recs.r597)
    (E4 : RankExcl ℂ Recs.r598)
    (E5 : RankExcl ℂ Recs.r599)
    (E6 : RankExcl ℂ Recs.r600)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 107) f 108 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 107) f 108) → τ = tstar)
    (hlo : 107 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 36 * f.natDegree) : False := by
  refine Data.excluded_108_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(109,3)`: 3 links. -/
theorem wired_109_3 (E0 : RankExcl ℂ Recs.r1360)
    (E1 : RankExcl ℂ Recs.r1361)
    (E2 : RankExcl ℂ Recs.r1362)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 108) f 109 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 108) f 109) → τ = tstar)
    (hlo : 36 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 109 * f.natDegree) : False := by
  refine Data.excluded_109_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(109,4)`: 7 links. -/
theorem wired_109_4 (E0 : RankExcl ℂ Recs.r601)
    (E1 : RankExcl ℂ Recs.r602)
    (E2 : RankExcl ℂ Recs.r603)
    (E3 : RankExcl ℂ Recs.r604)
    (E4 : RankExcl ℂ Recs.r605)
    (E5 : RankExcl ℂ Recs.r606)
    (E6 : RankExcl ℂ Recs.r607)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 108) f 109 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 108) f 109) → τ = tstar)
    (hlo : 27 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 109 * f.natDegree) : False := by
  refine Data.excluded_109_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(110,3)`: 3 links. -/
theorem wired_110_3 (E0 : RankExcl ℂ Recs.r1363)
    (E1 : RankExcl ℂ Recs.r1364)
    (E2 : RankExcl ℂ Recs.r1365)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 109) f 110 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 109) f 110) → τ = tstar)
    (hlo : 109 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 55 * f.natDegree) : False := by
  refine Data.excluded_110_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(110,4)`: 9 links. -/
theorem wired_110_4 (E0 : RankExcl ℂ Recs.r608)
    (E1 : RankExcl ℂ Recs.r609)
    (E2 : RankExcl ℂ Recs.r610)
    (E3 : RankExcl ℂ Recs.r611)
    (E4 : RankExcl ℂ Recs.r612)
    (E5 : RankExcl ℂ Recs.r613)
    (E6 : RankExcl ℂ Recs.r614)
    (E7 : RankExcl ℂ Recs.r615)
    (E8 : RankExcl ℂ Recs.r616)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 109) f 110 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 109) f 110) → τ = tstar)
    (hlo : 109 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 110 * f.natDegree) : False := by
  refine Data.excluded_110_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(111,3)`: 3 links. -/
theorem wired_111_3 (E0 : RankExcl ℂ Recs.r1366)
    (E1 : RankExcl ℂ Recs.r1367)
    (E2 : RankExcl ℂ Recs.r1368)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 110) f 111 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 110) f 111) → τ = tstar)
    (hlo : 110 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 111 * f.natDegree) : False := by
  refine Data.excluded_111_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(111,4)`: 7 links. -/
theorem wired_111_4 (E0 : RankExcl ℂ Recs.r617)
    (E1 : RankExcl ℂ Recs.r618)
    (E2 : RankExcl ℂ Recs.r619)
    (E3 : RankExcl ℂ Recs.r620)
    (E4 : RankExcl ℂ Recs.r621)
    (E5 : RankExcl ℂ Recs.r622)
    (E6 : RankExcl ℂ Recs.r623)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 110) f 111 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 110) f 111) → τ = tstar)
    (hlo : 55 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 37 * f.natDegree) : False := by
  refine Data.excluded_111_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(112,3)`: 3 links. -/
theorem wired_112_3 (E0 : RankExcl ℂ Recs.r1369)
    (E1 : RankExcl ℂ Recs.r1370)
    (E2 : RankExcl ℂ Recs.r1371)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 111) f 112 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 111) f 112) → τ = tstar)
    (hlo : 37 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 56 * f.natDegree) : False := by
  refine Data.excluded_112_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(112,4)`: 7 links. -/
theorem wired_112_4 (E0 : RankExcl ℂ Recs.r624)
    (E1 : RankExcl ℂ Recs.r625)
    (E2 : RankExcl ℂ Recs.r626)
    (E3 : RankExcl ℂ Recs.r627)
    (E4 : RankExcl ℂ Recs.r628)
    (E5 : RankExcl ℂ Recs.r629)
    (E6 : RankExcl ℂ Recs.r630)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 111) f 112 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 111) f 112) → τ = tstar)
    (hlo : 111 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 112 * f.natDegree) : False := by
  refine Data.excluded_112_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(113,3)`: 3 links. -/
theorem wired_113_3 (E0 : RankExcl ℂ Recs.r1372)
    (E1 : RankExcl ℂ Recs.r1373)
    (E2 : RankExcl ℂ Recs.r1374)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 112) f 113 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 112) f 113) → τ = tstar)
    (hlo : 112 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 113 * f.natDegree) : False := by
  refine Data.excluded_113_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(113,4)`: 9 links. -/
theorem wired_113_4 (E0 : RankExcl ℂ Recs.r631)
    (E1 : RankExcl ℂ Recs.r632)
    (E2 : RankExcl ℂ Recs.r633)
    (E3 : RankExcl ℂ Recs.r634)
    (E4 : RankExcl ℂ Recs.r635)
    (E5 : RankExcl ℂ Recs.r636)
    (E6 : RankExcl ℂ Recs.r637)
    (E7 : RankExcl ℂ Recs.r638)
    (E8 : RankExcl ℂ Recs.r639)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 112) f 113 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 112) f 113) → τ = tstar)
    (hlo : 28 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 113 * f.natDegree) : False := by
  refine Data.excluded_113_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(114,3)`: 3 links. -/
theorem wired_114_3 (E0 : RankExcl ℂ Recs.r1375)
    (E1 : RankExcl ℂ Recs.r1376)
    (E2 : RankExcl ℂ Recs.r1377)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 113) f 114 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 113) f 114) → τ = tstar)
    (hlo : 113 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 57 * f.natDegree) : False := by
  refine Data.excluded_114_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(114,4)`: 7 links. -/
theorem wired_114_4 (E0 : RankExcl ℂ Recs.r640)
    (E1 : RankExcl ℂ Recs.r641)
    (E2 : RankExcl ℂ Recs.r642)
    (E3 : RankExcl ℂ Recs.r643)
    (E4 : RankExcl ℂ Recs.r644)
    (E5 : RankExcl ℂ Recs.r645)
    (E6 : RankExcl ℂ Recs.r646)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 113) f 114 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 113) f 114) → τ = tstar)
    (hlo : 113 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 38 * f.natDegree) : False := by
  refine Data.excluded_114_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(115,3)`: 3 links. -/
theorem wired_115_3 (E0 : RankExcl ℂ Recs.r1378)
    (E1 : RankExcl ℂ Recs.r1379)
    (E2 : RankExcl ℂ Recs.r1380)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 114) f 115 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 114) f 115) → τ = tstar)
    (hlo : 38 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 115 * f.natDegree) : False := by
  refine Data.excluded_115_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(115,4)`: 7 links. -/
theorem wired_115_4 (E0 : RankExcl ℂ Recs.r647)
    (E1 : RankExcl ℂ Recs.r648)
    (E2 : RankExcl ℂ Recs.r649)
    (E3 : RankExcl ℂ Recs.r650)
    (E4 : RankExcl ℂ Recs.r651)
    (E5 : RankExcl ℂ Recs.r652)
    (E6 : RankExcl ℂ Recs.r653)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 114) f 115 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 114) f 115) → τ = tstar)
    (hlo : 57 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 115 * f.natDegree) : False := by
  refine Data.excluded_115_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(116,3)`: 3 links. -/
theorem wired_116_3 (E0 : RankExcl ℂ Recs.r1381)
    (E1 : RankExcl ℂ Recs.r1382)
    (E2 : RankExcl ℂ Recs.r1383)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 115) f 116 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 115) f 116) → τ = tstar)
    (hlo : 115 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 58 * f.natDegree) : False := by
  refine Data.excluded_116_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(116,4)`: 9 links. -/
theorem wired_116_4 (E0 : RankExcl ℂ Recs.r654)
    (E1 : RankExcl ℂ Recs.r655)
    (E2 : RankExcl ℂ Recs.r656)
    (E3 : RankExcl ℂ Recs.r657)
    (E4 : RankExcl ℂ Recs.r658)
    (E5 : RankExcl ℂ Recs.r659)
    (E6 : RankExcl ℂ Recs.r660)
    (E7 : RankExcl ℂ Recs.r661)
    (E8 : RankExcl ℂ Recs.r662)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 115) f 116 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 115) f 116) → τ = tstar)
    (hlo : 115 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 116 * f.natDegree) : False := by
  refine Data.excluded_116_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(117,3)`: 3 links. -/
theorem wired_117_3 (E0 : RankExcl ℂ Recs.r1384)
    (E1 : RankExcl ℂ Recs.r1385)
    (E2 : RankExcl ℂ Recs.r1386)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 116) f 117 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 116) f 117) → τ = tstar)
    (hlo : 116 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 117 * f.natDegree) : False := by
  refine Data.excluded_117_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(117,4)`: 7 links. -/
theorem wired_117_4 (E0 : RankExcl ℂ Recs.r663)
    (E1 : RankExcl ℂ Recs.r664)
    (E2 : RankExcl ℂ Recs.r665)
    (E3 : RankExcl ℂ Recs.r666)
    (E4 : RankExcl ℂ Recs.r667)
    (E5 : RankExcl ℂ Recs.r668)
    (E6 : RankExcl ℂ Recs.r669)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 116) f 117 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 116) f 117) → τ = tstar)
    (hlo : 29 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 39 * f.natDegree) : False := by
  refine Data.excluded_117_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(118,3)`: 3 links. -/
theorem wired_118_3 (E0 : RankExcl ℂ Recs.r1387)
    (E1 : RankExcl ℂ Recs.r1388)
    (E2 : RankExcl ℂ Recs.r1389)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 117) f 118 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 117) f 118) → τ = tstar)
    (hlo : 39 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 59 * f.natDegree) : False := by
  refine Data.excluded_118_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(118,4)`: 7 links. -/
theorem wired_118_4 (E0 : RankExcl ℂ Recs.r670)
    (E1 : RankExcl ℂ Recs.r671)
    (E2 : RankExcl ℂ Recs.r672)
    (E3 : RankExcl ℂ Recs.r673)
    (E4 : RankExcl ℂ Recs.r674)
    (E5 : RankExcl ℂ Recs.r675)
    (E6 : RankExcl ℂ Recs.r676)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 117) f 118 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 117) f 118) → τ = tstar)
    (hlo : 117 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 118 * f.natDegree) : False := by
  refine Data.excluded_118_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(119,3)`: 3 links. -/
theorem wired_119_3 (E0 : RankExcl ℂ Recs.r1390)
    (E1 : RankExcl ℂ Recs.r1391)
    (E2 : RankExcl ℂ Recs.r1392)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 118) f 119 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 118) f 119) → τ = tstar)
    (hlo : 118 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 119 * f.natDegree) : False := by
  refine Data.excluded_119_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(119,4)`: 9 links. -/
theorem wired_119_4 (E0 : RankExcl ℂ Recs.r677)
    (E1 : RankExcl ℂ Recs.r678)
    (E2 : RankExcl ℂ Recs.r679)
    (E3 : RankExcl ℂ Recs.r680)
    (E4 : RankExcl ℂ Recs.r681)
    (E5 : RankExcl ℂ Recs.r682)
    (E6 : RankExcl ℂ Recs.r683)
    (E7 : RankExcl ℂ Recs.r684)
    (E8 : RankExcl ℂ Recs.r685)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 118) f 119 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 118) f 119) → τ = tstar)
    (hlo : 59 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 119 * f.natDegree) : False := by
  refine Data.excluded_119_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(120,3)`: 3 links. -/
theorem wired_120_3 (E0 : RankExcl ℂ Recs.r1393)
    (E1 : RankExcl ℂ Recs.r1394)
    (E2 : RankExcl ℂ Recs.r1395)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 119) f 120 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 119) f 120) → τ = tstar)
    (hlo : 119 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 60 * f.natDegree) : False := by
  refine Data.excluded_120_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(120,4)`: 7 links. -/
theorem wired_120_4 (E0 : RankExcl ℂ Recs.r686)
    (E1 : RankExcl ℂ Recs.r687)
    (E2 : RankExcl ℂ Recs.r688)
    (E3 : RankExcl ℂ Recs.r689)
    (E4 : RankExcl ℂ Recs.r690)
    (E5 : RankExcl ℂ Recs.r691)
    (E6 : RankExcl ℂ Recs.r692)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 119) f 120 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 119) f 120) → τ = tstar)
    (hlo : 119 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 40 * f.natDegree) : False := by
  refine Data.excluded_120_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(121,3)`: 3 links. -/
theorem wired_121_3 (E0 : RankExcl ℂ Recs.r1396)
    (E1 : RankExcl ℂ Recs.r1397)
    (E2 : RankExcl ℂ Recs.r1398)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 120) f 121 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 120) f 121) → τ = tstar)
    (hlo : 40 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 121 * f.natDegree) : False := by
  refine Data.excluded_121_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(121,4)`: 7 links. -/
theorem wired_121_4 (E0 : RankExcl ℂ Recs.r693)
    (E1 : RankExcl ℂ Recs.r694)
    (E2 : RankExcl ℂ Recs.r695)
    (E3 : RankExcl ℂ Recs.r696)
    (E4 : RankExcl ℂ Recs.r697)
    (E5 : RankExcl ℂ Recs.r698)
    (E6 : RankExcl ℂ Recs.r699)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 120) f 121 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 120) f 121) → τ = tstar)
    (hlo : 30 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 121 * f.natDegree) : False := by
  refine Data.excluded_121_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(122,3)`: 3 links. -/
theorem wired_122_3 (E0 : RankExcl ℂ Recs.r1399)
    (E1 : RankExcl ℂ Recs.r1400)
    (E2 : RankExcl ℂ Recs.r1401)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 121) f 122 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 121) f 122) → τ = tstar)
    (hlo : 121 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 61 * f.natDegree) : False := by
  refine Data.excluded_122_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(122,4)`: 9 links. -/
theorem wired_122_4 (E0 : RankExcl ℂ Recs.r700)
    (E1 : RankExcl ℂ Recs.r701)
    (E2 : RankExcl ℂ Recs.r702)
    (E3 : RankExcl ℂ Recs.r703)
    (E4 : RankExcl ℂ Recs.r704)
    (E5 : RankExcl ℂ Recs.r705)
    (E6 : RankExcl ℂ Recs.r706)
    (E7 : RankExcl ℂ Recs.r707)
    (E8 : RankExcl ℂ Recs.r708)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 121) f 122 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 121) f 122) → τ = tstar)
    (hlo : 121 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 122 * f.natDegree) : False := by
  refine Data.excluded_122_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(123,3)`: 3 links. -/
theorem wired_123_3 (E0 : RankExcl ℂ Recs.r1402)
    (E1 : RankExcl ℂ Recs.r1403)
    (E2 : RankExcl ℂ Recs.r1404)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 122) f 123 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 122) f 123) → τ = tstar)
    (hlo : 122 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 123 * f.natDegree) : False := by
  refine Data.excluded_123_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(123,4)`: 8 links. -/
theorem wired_123_4 (E0 : RankExcl ℂ Recs.r709)
    (E1 : RankExcl ℂ Recs.r710)
    (E2 : RankExcl ℂ Recs.r711)
    (E3 : RankExcl ℂ Recs.r712)
    (E4 : RankExcl ℂ Recs.r713)
    (E5 : RankExcl ℂ Recs.r714)
    (E6 : RankExcl ℂ Recs.r715)
    (E7 : RankExcl ℂ Recs.r716)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 122) f 123 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 122) f 123) → τ = tstar)
    (hlo : 61 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 1 < 41 * f.natDegree) : False := by
  refine Data.excluded_123_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(124,3)`: 3 links. -/
theorem wired_124_3 (E0 : RankExcl ℂ Recs.r1405)
    (E1 : RankExcl ℂ Recs.r1406)
    (E2 : RankExcl ℂ Recs.r1407)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 123) f 124 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 123) f 124) → τ = tstar)
    (hlo : 41 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 62 * f.natDegree) : False := by
  refine Data.excluded_124_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(124,4)`: 7 links. -/
theorem wired_124_4 (E0 : RankExcl ℂ Recs.r717)
    (E1 : RankExcl ℂ Recs.r718)
    (E2 : RankExcl ℂ Recs.r719)
    (E3 : RankExcl ℂ Recs.r720)
    (E4 : RankExcl ℂ Recs.r721)
    (E5 : RankExcl ℂ Recs.r722)
    (E6 : RankExcl ℂ Recs.r723)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 123) f 124 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 123) f 124) → τ = tstar)
    (hlo : 123 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 3 < 124 * f.natDegree) : False := by
  refine Data.excluded_124_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(125,3)`: 3 links. -/
theorem wired_125_3 (E0 : RankExcl ℂ Recs.r1408)
    (E1 : RankExcl ℂ Recs.r1409)
    (E2 : RankExcl ℂ Recs.r1410)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 124) f 125 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 124) f 125) → τ = tstar)
    (hlo : 124 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 125 * f.natDegree) : False := by
  refine Data.excluded_125_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(125,4)`: 9 links. -/
theorem wired_125_4 (E0 : RankExcl ℂ Recs.r724)
    (E1 : RankExcl ℂ Recs.r725)
    (E2 : RankExcl ℂ Recs.r726)
    (E3 : RankExcl ℂ Recs.r727)
    (E4 : RankExcl ℂ Recs.r728)
    (E5 : RankExcl ℂ Recs.r729)
    (E6 : RankExcl ℂ Recs.r730)
    (E7 : RankExcl ℂ Recs.r731)
    (E8 : RankExcl ℂ Recs.r732)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 124) f 125 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 124) f 125) → τ = tstar)
    (hlo : 31 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 3 < 125 * f.natDegree) : False := by
  refine Data.excluded_125_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc
  · exact fun hc => rank_no_relation E8 hf hg hlone hc

/-- `(126,3)`: 3 links. -/
theorem wired_126_3 (E0 : RankExcl ℂ Recs.r1411)
    (E1 : RankExcl ℂ Recs.r1412)
    (E2 : RankExcl ℂ Recs.r1413)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 125) f 126 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 125) f 126) → τ = tstar)
    (hlo : 125 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 63 * f.natDegree) : False := by
  refine Data.excluded_126_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(126,4)`: 8 links. -/
theorem wired_126_4 (E0 : RankExcl ℂ Recs.r733)
    (E1 : RankExcl ℂ Recs.r734)
    (E2 : RankExcl ℂ Recs.r735)
    (E3 : RankExcl ℂ Recs.r736)
    (E4 : RankExcl ℂ Recs.r737)
    (E5 : RankExcl ℂ Recs.r738)
    (E6 : RankExcl ℂ Recs.r739)
    (E7 : RankExcl ℂ Recs.r740)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 125) f 126 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 125) f 126) → τ = tstar)
    (hlo : 125 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 4) (hhi : (g.natDegree : Int) * 1 < 42 * f.natDegree) : False := by
  refine Data.excluded_126_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc
  · exact fun hc => rank_no_relation E7 hf hg hlone hc

/-- `(127,3)`: 3 links. -/
theorem wired_127_3 (E0 : RankExcl ℂ Recs.r1414)
    (E1 : RankExcl ℂ Recs.r1415)
    (E2 : RankExcl ℂ Recs.r1416)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 126) f 127 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 126) f 127) → τ = tstar)
    (hlo : 42 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 127 * f.natDegree) : False := by
  refine Data.excluded_127_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(127,4)`: 7 links. -/
theorem wired_127_4 (E0 : RankExcl ℂ Recs.r741)
    (E1 : RankExcl ℂ Recs.r742)
    (E2 : RankExcl ℂ Recs.r743)
    (E3 : RankExcl ℂ Recs.r744)
    (E4 : RankExcl ℂ Recs.r745)
    (E5 : RankExcl ℂ Recs.r746)
    (E6 : RankExcl ℂ Recs.r747)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 126) f 127 ∧ τ ∉ marksP (pg 3) g 4) ∨
      (τ ∈ marksP (pg 3) g 4 ∧ τ ∉ marksP (pg 126) f 127) → τ = tstar)
    (hlo : 63 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 2) (hhi : (g.natDegree : Int) * 3 < 127 * f.natDegree) : False := by
  refine Data.excluded_127_4 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc
  · exact fun hc => rank_no_relation E3 hf hg hlone hc
  · exact fun hc => rank_no_relation E4 hf hg hlone hc
  · exact fun hc => rank_no_relation E5 hf hg hlone hc
  · exact fun hc => rank_no_relation E6 hf hg hlone hc

/-- `(128,3)`: 3 links. -/
theorem wired_128_3 (E0 : RankExcl ℂ Recs.r1417)
    (E1 : RankExcl ℂ Recs.r1418)
    (E2 : RankExcl ℂ Recs.r1419)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 127) f 128 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 127) f 128) → τ = tstar)
    (hlo : 127 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 64 * f.natDegree) : False := by
  refine Data.excluded_128_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(129,3)`: 3 links. -/
theorem wired_129_3 (E0 : RankExcl ℂ Recs.r1420)
    (E1 : RankExcl ℂ Recs.r1421)
    (E2 : RankExcl ℂ Recs.r1422)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 128) f 129 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 128) f 129) → τ = tstar)
    (hlo : 128 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 129 * f.natDegree) : False := by
  refine Data.excluded_129_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(130,3)`: 3 links. -/
theorem wired_130_3 (E0 : RankExcl ℂ Recs.r1423)
    (E1 : RankExcl ℂ Recs.r1424)
    (E2 : RankExcl ℂ Recs.r1425)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 129) f 130 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 129) f 130) → τ = tstar)
    (hlo : 43 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 65 * f.natDegree) : False := by
  refine Data.excluded_130_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(131,3)`: 3 links. -/
theorem wired_131_3 (E0 : RankExcl ℂ Recs.r1426)
    (E1 : RankExcl ℂ Recs.r1427)
    (E2 : RankExcl ℂ Recs.r1428)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 130) f 131 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 130) f 131) → τ = tstar)
    (hlo : 130 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 131 * f.natDegree) : False := by
  refine Data.excluded_131_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(132,3)`: 3 links. -/
theorem wired_132_3 (E0 : RankExcl ℂ Recs.r1429)
    (E1 : RankExcl ℂ Recs.r1430)
    (E2 : RankExcl ℂ Recs.r1431)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 131) f 132 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 131) f 132) → τ = tstar)
    (hlo : 131 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 66 * f.natDegree) : False := by
  refine Data.excluded_132_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(133,3)`: 3 links. -/
theorem wired_133_3 (E0 : RankExcl ℂ Recs.r1432)
    (E1 : RankExcl ℂ Recs.r1433)
    (E2 : RankExcl ℂ Recs.r1434)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 132) f 133 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 132) f 133) → τ = tstar)
    (hlo : 44 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 133 * f.natDegree) : False := by
  refine Data.excluded_133_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(134,3)`: 3 links. -/
theorem wired_134_3 (E0 : RankExcl ℂ Recs.r1435)
    (E1 : RankExcl ℂ Recs.r1436)
    (E2 : RankExcl ℂ Recs.r1437)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 133) f 134 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 133) f 134) → τ = tstar)
    (hlo : 133 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 67 * f.natDegree) : False := by
  refine Data.excluded_134_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(135,3)`: 3 links. -/
theorem wired_135_3 (E0 : RankExcl ℂ Recs.r1438)
    (E1 : RankExcl ℂ Recs.r1439)
    (E2 : RankExcl ℂ Recs.r1440)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 134) f 135 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 134) f 135) → τ = tstar)
    (hlo : 134 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 135 * f.natDegree) : False := by
  refine Data.excluded_135_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(136,3)`: 3 links. -/
theorem wired_136_3 (E0 : RankExcl ℂ Recs.r1441)
    (E1 : RankExcl ℂ Recs.r1442)
    (E2 : RankExcl ℂ Recs.r1443)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 135) f 136 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 135) f 136) → τ = tstar)
    (hlo : 45 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 68 * f.natDegree) : False := by
  refine Data.excluded_136_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(137,3)`: 3 links. -/
theorem wired_137_3 (E0 : RankExcl ℂ Recs.r1444)
    (E1 : RankExcl ℂ Recs.r1445)
    (E2 : RankExcl ℂ Recs.r1446)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 136) f 137 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 136) f 137) → τ = tstar)
    (hlo : 136 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 137 * f.natDegree) : False := by
  refine Data.excluded_137_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(138,3)`: 3 links. -/
theorem wired_138_3 (E0 : RankExcl ℂ Recs.r1447)
    (E1 : RankExcl ℂ Recs.r1448)
    (E2 : RankExcl ℂ Recs.r1449)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 137) f 138 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 137) f 138) → τ = tstar)
    (hlo : 137 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 69 * f.natDegree) : False := by
  refine Data.excluded_138_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(139,3)`: 3 links. -/
theorem wired_139_3 (E0 : RankExcl ℂ Recs.r1450)
    (E1 : RankExcl ℂ Recs.r1451)
    (E2 : RankExcl ℂ Recs.r1452)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 138) f 139 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 138) f 139) → τ = tstar)
    (hlo : 46 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 139 * f.natDegree) : False := by
  refine Data.excluded_139_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(140,3)`: 3 links. -/
theorem wired_140_3 (E0 : RankExcl ℂ Recs.r1453)
    (E1 : RankExcl ℂ Recs.r1454)
    (E2 : RankExcl ℂ Recs.r1455)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 139) f 140 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 139) f 140) → τ = tstar)
    (hlo : 139 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 70 * f.natDegree) : False := by
  refine Data.excluded_140_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(141,3)`: 3 links. -/
theorem wired_141_3 (E0 : RankExcl ℂ Recs.r1456)
    (E1 : RankExcl ℂ Recs.r1457)
    (E2 : RankExcl ℂ Recs.r1458)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 140) f 141 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 140) f 141) → τ = tstar)
    (hlo : 140 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 141 * f.natDegree) : False := by
  refine Data.excluded_141_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(142,3)`: 3 links. -/
theorem wired_142_3 (E0 : RankExcl ℂ Recs.r1459)
    (E1 : RankExcl ℂ Recs.r1460)
    (E2 : RankExcl ℂ Recs.r1461)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 141) f 142 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 141) f 142) → τ = tstar)
    (hlo : 47 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 71 * f.natDegree) : False := by
  refine Data.excluded_142_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(143,3)`: 3 links. -/
theorem wired_143_3 (E0 : RankExcl ℂ Recs.r1462)
    (E1 : RankExcl ℂ Recs.r1463)
    (E2 : RankExcl ℂ Recs.r1464)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 142) f 143 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 142) f 143) → τ = tstar)
    (hlo : 142 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 143 * f.natDegree) : False := by
  refine Data.excluded_143_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(144,3)`: 3 links. -/
theorem wired_144_3 (E0 : RankExcl ℂ Recs.r1465)
    (E1 : RankExcl ℂ Recs.r1466)
    (E2 : RankExcl ℂ Recs.r1467)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 143) f 144 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 143) f 144) → τ = tstar)
    (hlo : 143 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 72 * f.natDegree) : False := by
  refine Data.excluded_144_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(145,3)`: 3 links. -/
theorem wired_145_3 (E0 : RankExcl ℂ Recs.r1468)
    (E1 : RankExcl ℂ Recs.r1469)
    (E2 : RankExcl ℂ Recs.r1470)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 144) f 145 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 144) f 145) → τ = tstar)
    (hlo : 48 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 145 * f.natDegree) : False := by
  refine Data.excluded_145_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(146,3)`: 3 links. -/
theorem wired_146_3 (E0 : RankExcl ℂ Recs.r1471)
    (E1 : RankExcl ℂ Recs.r1472)
    (E2 : RankExcl ℂ Recs.r1473)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 145) f 146 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 145) f 146) → τ = tstar)
    (hlo : 145 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 73 * f.natDegree) : False := by
  refine Data.excluded_146_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(147,3)`: 3 links. -/
theorem wired_147_3 (E0 : RankExcl ℂ Recs.r1474)
    (E1 : RankExcl ℂ Recs.r1475)
    (E2 : RankExcl ℂ Recs.r1476)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 146) f 147 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 146) f 147) → τ = tstar)
    (hlo : 146 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 147 * f.natDegree) : False := by
  refine Data.excluded_147_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(148,3)`: 3 links. -/
theorem wired_148_3 (E0 : RankExcl ℂ Recs.r1477)
    (E1 : RankExcl ℂ Recs.r1478)
    (E2 : RankExcl ℂ Recs.r1479)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 147) f 148 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 147) f 148) → τ = tstar)
    (hlo : 49 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 74 * f.natDegree) : False := by
  refine Data.excluded_148_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(149,3)`: 3 links. -/
theorem wired_149_3 (E0 : RankExcl ℂ Recs.r1480)
    (E1 : RankExcl ℂ Recs.r1481)
    (E2 : RankExcl ℂ Recs.r1482)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 148) f 149 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 148) f 149) → τ = tstar)
    (hlo : 148 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 149 * f.natDegree) : False := by
  refine Data.excluded_149_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(150,3)`: 3 links. -/
theorem wired_150_3 (E0 : RankExcl ℂ Recs.r1483)
    (E1 : RankExcl ℂ Recs.r1484)
    (E2 : RankExcl ℂ Recs.r1485)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 149) f 150 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 149) f 150) → τ = tstar)
    (hlo : 149 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 75 * f.natDegree) : False := by
  refine Data.excluded_150_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(151,3)`: 3 links. -/
theorem wired_151_3 (E0 : RankExcl ℂ Recs.r1486)
    (E1 : RankExcl ℂ Recs.r1487)
    (E2 : RankExcl ℂ Recs.r1488)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 150) f 151 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 150) f 151) → τ = tstar)
    (hlo : 50 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 151 * f.natDegree) : False := by
  refine Data.excluded_151_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(152,3)`: 3 links. -/
theorem wired_152_3 (E0 : RankExcl ℂ Recs.r1489)
    (E1 : RankExcl ℂ Recs.r1490)
    (E2 : RankExcl ℂ Recs.r1491)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 151) f 152 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 151) f 152) → τ = tstar)
    (hlo : 151 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 76 * f.natDegree) : False := by
  refine Data.excluded_152_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(153,3)`: 3 links. -/
theorem wired_153_3 (E0 : RankExcl ℂ Recs.r1492)
    (E1 : RankExcl ℂ Recs.r1493)
    (E2 : RankExcl ℂ Recs.r1494)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 152) f 153 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 152) f 153) → τ = tstar)
    (hlo : 152 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 153 * f.natDegree) : False := by
  refine Data.excluded_153_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(154,3)`: 3 links. -/
theorem wired_154_3 (E0 : RankExcl ℂ Recs.r1495)
    (E1 : RankExcl ℂ Recs.r1496)
    (E2 : RankExcl ℂ Recs.r1497)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 153) f 154 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 153) f 154) → τ = tstar)
    (hlo : 51 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 77 * f.natDegree) : False := by
  refine Data.excluded_154_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(155,3)`: 3 links. -/
theorem wired_155_3 (E0 : RankExcl ℂ Recs.r1498)
    (E1 : RankExcl ℂ Recs.r1499)
    (E2 : RankExcl ℂ Recs.r1500)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 154) f 155 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 154) f 155) → τ = tstar)
    (hlo : 154 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 155 * f.natDegree) : False := by
  refine Data.excluded_155_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(156,3)`: 3 links. -/
theorem wired_156_3 (E0 : RankExcl ℂ Recs.r1501)
    (E1 : RankExcl ℂ Recs.r1502)
    (E2 : RankExcl ℂ Recs.r1503)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 155) f 156 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 155) f 156) → τ = tstar)
    (hlo : 155 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 78 * f.natDegree) : False := by
  refine Data.excluded_156_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(157,3)`: 3 links. -/
theorem wired_157_3 (E0 : RankExcl ℂ Recs.r1504)
    (E1 : RankExcl ℂ Recs.r1505)
    (E2 : RankExcl ℂ Recs.r1506)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 156) f 157 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 156) f 157) → τ = tstar)
    (hlo : 52 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 157 * f.natDegree) : False := by
  refine Data.excluded_157_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(158,3)`: 3 links. -/
theorem wired_158_3 (E0 : RankExcl ℂ Recs.r1507)
    (E1 : RankExcl ℂ Recs.r1508)
    (E2 : RankExcl ℂ Recs.r1509)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 157) f 158 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 157) f 158) → τ = tstar)
    (hlo : 157 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 79 * f.natDegree) : False := by
  refine Data.excluded_158_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(159,3)`: 3 links. -/
theorem wired_159_3 (E0 : RankExcl ℂ Recs.r1510)
    (E1 : RankExcl ℂ Recs.r1511)
    (E2 : RankExcl ℂ Recs.r1512)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 158) f 159 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 158) f 159) → τ = tstar)
    (hlo : 158 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 159 * f.natDegree) : False := by
  refine Data.excluded_159_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(160,3)`: 3 links. -/
theorem wired_160_3 (E0 : RankExcl ℂ Recs.r1513)
    (E1 : RankExcl ℂ Recs.r1514)
    (E2 : RankExcl ℂ Recs.r1515)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 159) f 160 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 159) f 160) → τ = tstar)
    (hlo : 53 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 80 * f.natDegree) : False := by
  refine Data.excluded_160_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(161,3)`: 3 links. -/
theorem wired_161_3 (E0 : RankExcl ℂ Recs.r1516)
    (E1 : RankExcl ℂ Recs.r1517)
    (E2 : RankExcl ℂ Recs.r1518)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 160) f 161 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 160) f 161) → τ = tstar)
    (hlo : 160 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 161 * f.natDegree) : False := by
  refine Data.excluded_161_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(162,3)`: 3 links. -/
theorem wired_162_3 (E0 : RankExcl ℂ Recs.r1519)
    (E1 : RankExcl ℂ Recs.r1520)
    (E2 : RankExcl ℂ Recs.r1521)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 161) f 162 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 161) f 162) → τ = tstar)
    (hlo : 161 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 81 * f.natDegree) : False := by
  refine Data.excluded_162_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(163,3)`: 3 links. -/
theorem wired_163_3 (E0 : RankExcl ℂ Recs.r1522)
    (E1 : RankExcl ℂ Recs.r1523)
    (E2 : RankExcl ℂ Recs.r1524)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 162) f 163 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 162) f 163) → τ = tstar)
    (hlo : 54 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 163 * f.natDegree) : False := by
  refine Data.excluded_163_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(164,3)`: 3 links. -/
theorem wired_164_3 (E0 : RankExcl ℂ Recs.r1525)
    (E1 : RankExcl ℂ Recs.r1526)
    (E2 : RankExcl ℂ Recs.r1527)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 163) f 164 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 163) f 164) → τ = tstar)
    (hlo : 163 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 82 * f.natDegree) : False := by
  refine Data.excluded_164_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(165,3)`: 3 links. -/
theorem wired_165_3 (E0 : RankExcl ℂ Recs.r1528)
    (E1 : RankExcl ℂ Recs.r1529)
    (E2 : RankExcl ℂ Recs.r1530)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 164) f 165 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 164) f 165) → τ = tstar)
    (hlo : 164 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 165 * f.natDegree) : False := by
  refine Data.excluded_165_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(166,3)`: 3 links. -/
theorem wired_166_3 (E0 : RankExcl ℂ Recs.r1531)
    (E1 : RankExcl ℂ Recs.r1532)
    (E2 : RankExcl ℂ Recs.r1533)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 165) f 166 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 165) f 166) → τ = tstar)
    (hlo : 55 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 83 * f.natDegree) : False := by
  refine Data.excluded_166_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(167,3)`: 3 links. -/
theorem wired_167_3 (E0 : RankExcl ℂ Recs.r1534)
    (E1 : RankExcl ℂ Recs.r1535)
    (E2 : RankExcl ℂ Recs.r1536)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 166) f 167 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 166) f 167) → τ = tstar)
    (hlo : 166 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 167 * f.natDegree) : False := by
  refine Data.excluded_167_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(168,3)`: 3 links. -/
theorem wired_168_3 (E0 : RankExcl ℂ Recs.r1537)
    (E1 : RankExcl ℂ Recs.r1538)
    (E2 : RankExcl ℂ Recs.r1539)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 167) f 168 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 167) f 168) → τ = tstar)
    (hlo : 167 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 84 * f.natDegree) : False := by
  refine Data.excluded_168_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(169,3)`: 3 links. -/
theorem wired_169_3 (E0 : RankExcl ℂ Recs.r1540)
    (E1 : RankExcl ℂ Recs.r1541)
    (E2 : RankExcl ℂ Recs.r1542)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 168) f 169 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 168) f 169) → τ = tstar)
    (hlo : 56 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 169 * f.natDegree) : False := by
  refine Data.excluded_169_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(170,3)`: 3 links. -/
theorem wired_170_3 (E0 : RankExcl ℂ Recs.r1543)
    (E1 : RankExcl ℂ Recs.r1544)
    (E2 : RankExcl ℂ Recs.r1545)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 169) f 170 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 169) f 170) → τ = tstar)
    (hlo : 169 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 85 * f.natDegree) : False := by
  refine Data.excluded_170_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(171,3)`: 3 links. -/
theorem wired_171_3 (E0 : RankExcl ℂ Recs.r1546)
    (E1 : RankExcl ℂ Recs.r1547)
    (E2 : RankExcl ℂ Recs.r1548)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 170) f 171 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 170) f 171) → τ = tstar)
    (hlo : 170 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 171 * f.natDegree) : False := by
  refine Data.excluded_171_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(172,3)`: 3 links. -/
theorem wired_172_3 (E0 : RankExcl ℂ Recs.r1549)
    (E1 : RankExcl ℂ Recs.r1550)
    (E2 : RankExcl ℂ Recs.r1551)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 171) f 172 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 171) f 172) → τ = tstar)
    (hlo : 57 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 86 * f.natDegree) : False := by
  refine Data.excluded_172_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(173,3)`: 3 links. -/
theorem wired_173_3 (E0 : RankExcl ℂ Recs.r1552)
    (E1 : RankExcl ℂ Recs.r1553)
    (E2 : RankExcl ℂ Recs.r1554)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 172) f 173 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 172) f 173) → τ = tstar)
    (hlo : 172 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 173 * f.natDegree) : False := by
  refine Data.excluded_173_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(174,3)`: 3 links. -/
theorem wired_174_3 (E0 : RankExcl ℂ Recs.r1555)
    (E1 : RankExcl ℂ Recs.r1556)
    (E2 : RankExcl ℂ Recs.r1557)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 173) f 174 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 173) f 174) → τ = tstar)
    (hlo : 173 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 87 * f.natDegree) : False := by
  refine Data.excluded_174_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(175,3)`: 3 links. -/
theorem wired_175_3 (E0 : RankExcl ℂ Recs.r1558)
    (E1 : RankExcl ℂ Recs.r1559)
    (E2 : RankExcl ℂ Recs.r1560)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 174) f 175 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 174) f 175) → τ = tstar)
    (hlo : 58 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 175 * f.natDegree) : False := by
  refine Data.excluded_175_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(176,3)`: 3 links. -/
theorem wired_176_3 (E0 : RankExcl ℂ Recs.r1561)
    (E1 : RankExcl ℂ Recs.r1562)
    (E2 : RankExcl ℂ Recs.r1563)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 175) f 176 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 175) f 176) → τ = tstar)
    (hlo : 175 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 88 * f.natDegree) : False := by
  refine Data.excluded_176_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(177,3)`: 3 links. -/
theorem wired_177_3 (E0 : RankExcl ℂ Recs.r1564)
    (E1 : RankExcl ℂ Recs.r1565)
    (E2 : RankExcl ℂ Recs.r1566)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 176) f 177 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 176) f 177) → τ = tstar)
    (hlo : 176 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 177 * f.natDegree) : False := by
  refine Data.excluded_177_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(178,3)`: 3 links. -/
theorem wired_178_3 (E0 : RankExcl ℂ Recs.r1567)
    (E1 : RankExcl ℂ Recs.r1568)
    (E2 : RankExcl ℂ Recs.r1569)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 177) f 178 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 177) f 178) → τ = tstar)
    (hlo : 59 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 89 * f.natDegree) : False := by
  refine Data.excluded_178_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(179,3)`: 3 links. -/
theorem wired_179_3 (E0 : RankExcl ℂ Recs.r1570)
    (E1 : RankExcl ℂ Recs.r1571)
    (E2 : RankExcl ℂ Recs.r1572)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 178) f 179 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 178) f 179) → τ = tstar)
    (hlo : 178 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 179 * f.natDegree) : False := by
  refine Data.excluded_179_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(180,3)`: 3 links. -/
theorem wired_180_3 (E0 : RankExcl ℂ Recs.r1573)
    (E1 : RankExcl ℂ Recs.r1574)
    (E2 : RankExcl ℂ Recs.r1575)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 179) f 180 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 179) f 180) → τ = tstar)
    (hlo : 179 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 90 * f.natDegree) : False := by
  refine Data.excluded_180_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(181,3)`: 3 links. -/
theorem wired_181_3 (E0 : RankExcl ℂ Recs.r1576)
    (E1 : RankExcl ℂ Recs.r1577)
    (E2 : RankExcl ℂ Recs.r1578)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 180) f 181 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 180) f 181) → τ = tstar)
    (hlo : 60 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 181 * f.natDegree) : False := by
  refine Data.excluded_181_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(182,3)`: 3 links. -/
theorem wired_182_3 (E0 : RankExcl ℂ Recs.r1579)
    (E1 : RankExcl ℂ Recs.r1580)
    (E2 : RankExcl ℂ Recs.r1581)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 181) f 182 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 181) f 182) → τ = tstar)
    (hlo : 181 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 91 * f.natDegree) : False := by
  refine Data.excluded_182_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(183,3)`: 3 links. -/
theorem wired_183_3 (E0 : RankExcl ℂ Recs.r1582)
    (E1 : RankExcl ℂ Recs.r1583)
    (E2 : RankExcl ℂ Recs.r1584)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 182) f 183 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 182) f 183) → τ = tstar)
    (hlo : 182 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 183 * f.natDegree) : False := by
  refine Data.excluded_183_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(184,3)`: 3 links. -/
theorem wired_184_3 (E0 : RankExcl ℂ Recs.r1585)
    (E1 : RankExcl ℂ Recs.r1586)
    (E2 : RankExcl ℂ Recs.r1587)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 183) f 184 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 183) f 184) → τ = tstar)
    (hlo : 61 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 92 * f.natDegree) : False := by
  refine Data.excluded_184_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(185,3)`: 3 links. -/
theorem wired_185_3 (E0 : RankExcl ℂ Recs.r1588)
    (E1 : RankExcl ℂ Recs.r1589)
    (E2 : RankExcl ℂ Recs.r1590)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 184) f 185 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 184) f 185) → τ = tstar)
    (hlo : 184 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 185 * f.natDegree) : False := by
  refine Data.excluded_185_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(186,3)`: 3 links. -/
theorem wired_186_3 (E0 : RankExcl ℂ Recs.r1591)
    (E1 : RankExcl ℂ Recs.r1592)
    (E2 : RankExcl ℂ Recs.r1593)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 185) f 186 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 185) f 186) → τ = tstar)
    (hlo : 185 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 93 * f.natDegree) : False := by
  refine Data.excluded_186_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(187,3)`: 3 links. -/
theorem wired_187_3 (E0 : RankExcl ℂ Recs.r1594)
    (E1 : RankExcl ℂ Recs.r1595)
    (E2 : RankExcl ℂ Recs.r1596)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 186) f 187 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 186) f 187) → τ = tstar)
    (hlo : 62 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 187 * f.natDegree) : False := by
  refine Data.excluded_187_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(188,3)`: 3 links. -/
theorem wired_188_3 (E0 : RankExcl ℂ Recs.r1597)
    (E1 : RankExcl ℂ Recs.r1598)
    (E2 : RankExcl ℂ Recs.r1599)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 187) f 188 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 187) f 188) → τ = tstar)
    (hlo : 187 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 94 * f.natDegree) : False := by
  refine Data.excluded_188_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(189,3)`: 3 links. -/
theorem wired_189_3 (E0 : RankExcl ℂ Recs.r1600)
    (E1 : RankExcl ℂ Recs.r1601)
    (E2 : RankExcl ℂ Recs.r1602)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 188) f 189 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 188) f 189) → τ = tstar)
    (hlo : 188 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 189 * f.natDegree) : False := by
  refine Data.excluded_189_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(190,3)`: 3 links. -/
theorem wired_190_3 (E0 : RankExcl ℂ Recs.r1603)
    (E1 : RankExcl ℂ Recs.r1604)
    (E2 : RankExcl ℂ Recs.r1605)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 189) f 190 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 189) f 190) → τ = tstar)
    (hlo : 63 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 95 * f.natDegree) : False := by
  refine Data.excluded_190_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(191,3)`: 3 links. -/
theorem wired_191_3 (E0 : RankExcl ℂ Recs.r1606)
    (E1 : RankExcl ℂ Recs.r1607)
    (E2 : RankExcl ℂ Recs.r1608)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 190) f 191 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 190) f 191) → τ = tstar)
    (hlo : 190 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 191 * f.natDegree) : False := by
  refine Data.excluded_191_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(192,3)`: 3 links. -/
theorem wired_192_3 (E0 : RankExcl ℂ Recs.r1609)
    (E1 : RankExcl ℂ Recs.r1610)
    (E2 : RankExcl ℂ Recs.r1611)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 191) f 192 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 191) f 192) → τ = tstar)
    (hlo : 191 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 96 * f.natDegree) : False := by
  refine Data.excluded_192_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(193,3)`: 3 links. -/
theorem wired_193_3 (E0 : RankExcl ℂ Recs.r1612)
    (E1 : RankExcl ℂ Recs.r1613)
    (E2 : RankExcl ℂ Recs.r1614)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 192) f 193 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 192) f 193) → τ = tstar)
    (hlo : 64 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 2 < 193 * f.natDegree) : False := by
  refine Data.excluded_193_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(194,3)`: 3 links. -/
theorem wired_194_3 (E0 : RankExcl ℂ Recs.r1615)
    (E1 : RankExcl ℂ Recs.r1616)
    (E2 : RankExcl ℂ Recs.r1617)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 193) f 194 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 193) f 194) → τ = tstar)
    (hlo : 193 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 1 < 97 * f.natDegree) : False := by
  refine Data.excluded_194_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(195,3)`: 3 links. -/
theorem wired_195_3 (E0 : RankExcl ℂ Recs.r1618)
    (E1 : RankExcl ℂ Recs.r1619)
    (E2 : RankExcl ℂ Recs.r1620)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 194) f 195 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 194) f 195) → τ = tstar)
    (hlo : 194 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 3) (hhi : (g.natDegree : Int) * 2 < 195 * f.natDegree) : False := by
  refine Data.excluded_195_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

/-- `(196,3)`: 3 links. -/
theorem wired_196_3 (E0 : RankExcl ℂ Recs.r1621)
    (E1 : RankExcl ℂ Recs.r1622)
    (E2 : RankExcl ℂ Recs.r1623)
    {f g : ℂ[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {tstar : ℂ}
    (hlone : ∀ τ, (τ ∈ marksP (pg 195) f 196 ∧ τ ∉ marksP (pg 2) g 3) ∨
      (τ ∈ marksP (pg 2) g 3 ∧ τ ∉ marksP (pg 195) f 196) → τ = tstar)
    (hlo : 65 * (f.natDegree : Int) ≤ (g.natDegree : Int) * 1) (hhi : (g.natDegree : Int) * 1 < 98 * f.natDegree) : False := by
  refine Data.excluded_196_3 hlo hhi ?_
  intro L hL
  fin_cases hL
  · exact fun hc => rank_no_relation E0 hf hg hlone hc
  · exact fun hc => rank_no_relation E1 hf hg hlone hc
  · exact fun hc => rank_no_relation E2 hf hg hlone hc

-- 410 pairs, 1768 links.

end JSP773.DChain.Wire