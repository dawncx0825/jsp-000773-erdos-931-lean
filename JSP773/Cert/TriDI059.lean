import JSP773.TriD0

/-!
# §5 identity 59 of `src/data/small-identities.json`: `(k, ℓ) = (8, 3)`

`w = 5`, `o = 2`, `(x, y, s, t) = (2, 1, 1, 1)`, slope range `ρ ∈ (11/3, 4)`, main class
`(I, J) = (-11, 3)`; 37 certificate rows in 9 `B_k` blocks.  Emitted by
`jsp773/tools_c/gen_trid.py`; every literal below is recomputed from the manuscript's JSON by a
transcription of the Lean definitions and cross-checked against the independent arithmetic of
`src/data/verify_small.py:infinity` before emission.  Layout and conventions: exactly those of
`JSP773/Cert/TriDSmall.lean` (`cert.s`/`cert.A` are the centre/outer exponents of the `f` side,
`cert.t0`/`cert.B` those of the `g` side).  The consumer face is in `JSP773/TriG83.lean`.
-/

set_option maxRecDepth 1000000

namespace JSP773.Cert.TriDI059

open JSP773.TriC0 JSP773.TriC3 JSP773.TriC6 JSP773.TriD

/-- The certificate. -/
def cert : Cert :=
  { w := 5, o := 2, s := 1, t0 := 1, A := 2, B := 1,
    shF := [1, 6], shG := [36, 216],
    jets := [⟨0, 5, [⟨[], [1, 1, 1, 1, 1], 1, 0⟩]⟩, ⟨1, 4, [⟨[1], [1, 1, 1, 1], 1, 0⟩]⟩, ⟨2, 3, [⟨[1, 1], [1, 1, 1], 1, 0⟩]⟩, ⟨3, 2, [⟨[1, 1, 1], [1, 1], 1, 0⟩]⟩, ⟨4, 1, [⟨[1, 1, 1, 1], [1], 1, 0⟩]⟩, ⟨5, 0, [⟨[1, 1, 1, 1, 1], [], 1, 0⟩]⟩, ⟨1, 3, [⟨[1], [2, 1, 1], 1, 0⟩, ⟨[2], [1, 1, 1], 0, 1⟩]⟩, ⟨2, 2, [⟨[1, 1], [2, 1], 1, 0⟩, ⟨[2, 1], [1, 1], 0, 1⟩]⟩, ⟨3, 1, [⟨[1, 1, 1], [2], 1, 0⟩, ⟨[2, 1, 1], [1], 0, 1⟩]⟩],
    rows := [[⟨9, 0, 0, 429464884158855381389811124032320⟩, ⟨1, 2, 0, 584874176020626493554817325741568000⟩, ⟨7, 0, 45659688651185979927621123931407760, 0⟩, ⟨5, 0, 0, 1065802042388353713896561984959158320⟩, ⟨3, 0, 0, 16805030259834268627374344047966554960⟩, ⟨1, 0, 486411168714439477654054777094892609840, 0⟩], [⟨2, 2, 0, 165250164018526215639297593622220800⟩, ⟨8, 0, 0, 748553073641183611459981813452815⟩, ⟨0, 2, 4127540613631278397372567984519065600, 0⟩, ⟨6, 0, 50153168473895786736951457927565260, 0⟩, ⟨4, 0, 0, 217073131181606634546251012945579210⟩, ⟨2, 0, 0, 24902914422406222409387720763923117460⟩, ⟨0, 0, 150431145633186384556390046464585368225, 0⟩], [⟨9, 0, 0, 160420655754877415971549917767417⟩, ⟨1, 2, 17241188862286041760119331597824000, 0⟩, ⟨7, 0, 10631960148274601895064928335161028, 0⟩, ⟨5, 0, 0, 111929545279912910573634614998557878⟩, ⟨3, 0, 0, 1198616802345551841593594690048134908⟩, ⟨1, 0, 5306763156928171474637209782017213415, 0⟩], [⟨8, 0, 0, 35766655148363217303731152887226⟩, ⟨0, 2, 0, 3713486831876993609871856036454400⟩, ⟨6, 0, 1799413363303205793133061316563080, 0⟩, ⟨4, 0, 0, 6414625285817875711049279648630972⟩, ⟨2, 0, 12361945741209567143323230671888072, 0⟩, ⟨0, 0, 0, 728911827091542885239801554476255450⟩], [⟨7, 0, 0, 83970302688720519661734121374656⟩, ⟨5, 0, 1527554203714498226310828763709248, 0⟩, ⟨3, 0, 930160930226152204739971397758144, 0⟩, ⟨1, 0, 0, 21607337042901297133833558790301760⟩], [⟨6, 0, 0, 4275975072163132766818277518080⟩, ⟨4, 0, 92276254428970821061761381602560, 0⟩, ⟨2, 0, 0, 9470055504770098666019665660160⟩, ⟨0, 0, 873825298371494616965843599302400, 0⟩], [⟨2, 0, 24899998091640775085117721634136524800, 0⟩, ⟨0, 0, 0, 1189135844279290501070391907302904473600⟩], [⟨1, 0, 0, 4500516937949121784192143605600256000⟩], [⟨0, 0, 2359460757165730581525964022469427200, 0⟩]] }

def sideF : SideG := gridSideF cert 8
def sideG' : SideG := gridSideG cert 3

theorem sideOK_F : sideOK sideF = true := by decide +kernel
theorem sideOK_G : sideOK sideG' = true := by decide +kernel
theorem certWF : certWFG cert = true := by decide +kernel
theorem desc : certDescOK cert = true := by decide +kernel
theorem slack : slackOKG cert sideF sideG' 11 3 4 1 (-11) 3 = true := by decide +kernel
theorem pos : posOKGopen 11 3 4 1 (-11) 3 = true := by decide +kernel

/-- **The class polynomial**: `verify_small.py:infinity`'s `sums[I, J]`. -/
theorem classPolyG_eq : classPolyG cert sideF sideG' (-11) 3 =
    [0, 0, 0, -11010554641621785761843358874895029467969748992000, 2026280326610021173474595541197343523917004800000, 0] := by
  decide +kernel
theorem noroot : norootOKG cert sideF sideG' 11 3 4 1 (-11) 3 = true := by
  decide +kernel

#print axioms sideOK_F
#print axioms sideOK_G
#print axioms certWF
#print axioms desc
#print axioms slack
#print axioms pos
#print axioms classPolyG_eq
#print axioms noroot

end JSP773.Cert.TriDI059
