import JSP773.DShortReplay
import JSP773.Cert.DRank43S68_7_1_10
import JSP773.Cert.DRank43S68_7_1_11
import JSP773.Cert.DRank43S69_7_1_10
import JSP773.Cert.DRank43S69_7_1_11
import JSP773.Cert.DRank43S70_7_1_10
import JSP773.Cert.DRank43S70_7_1_11
import JSP773.Cert.DRank43S71_7_1_10
import JSP773.Cert.DRank43S71_7_1_11
import JSP773.Cert.DRank43S72_7_1_11
import JSP773.Cert.DRank43S73_7_1_11
import JSP773.Cert.DRank43S73_7_1_12
import JSP773.Cert.DRank43S74_7_1_11
import JSP773.Cert.DRank43S74_7_1_12
import JSP773.Cert.DRank43S75_7_1_11
import JSP773.Cert.DRank43S75_7_1_12
import JSP773.Cert.DRank43S76_7_1_11
import JSP773.Cert.DRank43S76_7_1_12
import JSP773.Cert.DRank43S77_7_1_11
import JSP773.Cert.DRank43S77_7_1_12
import JSP773.Cert.DRank43S78_7_1_12
import JSP773.Cert.DRank43S79_7_1_12

namespace JSP773.DFiniteSlope

theorem cell_68_7 : ShortNeed 68 7 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_7_1_10.witness
  · exact removeRank R43.S68_7_1_11.witness

theorem cell_69_7 : ShortNeed 69 7 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S69_7_1_10.witness
  · exact removeRank R43.S69_7_1_11.witness

theorem cell_70_7 : ShortNeed 70 7 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_7_1_10.witness
  · exact removeRank R43.S70_7_1_11.witness

theorem cell_71_7 : ShortNeed 71 7 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_7_1_10.witness
  · exact removeRank R43.S71_7_1_11.witness

theorem cell_72_7 : ShortNeed 72 7 := by
  refine replayCell (by decide) [(1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_7_1_11.witness

theorem cell_73_7 : ShortNeed 73 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_7_1_11.witness
  · exact removeRank R43.S73_7_1_12.witness

theorem cell_74_7 : ShortNeed 74 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S74_7_1_11.witness
  · exact removeRank R43.S74_7_1_12.witness

theorem cell_75_7 : ShortNeed 75 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S75_7_1_11.witness
  · exact removeRank R43.S75_7_1_12.witness

theorem cell_76_7 : ShortNeed 76 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S76_7_1_11.witness
  · exact removeRank R43.S76_7_1_12.witness

theorem cell_77_7 : ShortNeed 77 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S77_7_1_11.witness
  · exact removeRank R43.S77_7_1_12.witness

theorem cell_78_7 : ShortNeed 78 7 := by
  refine replayCell (by decide) [(1,11), (1,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S78_7_1_12.witness

theorem cell_79_7 : ShortNeed 79 7 := by
  refine replayCell (by decide) [(1,12), (1,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S79_7_1_12.witness
  · exact removeCount (A := 78) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
