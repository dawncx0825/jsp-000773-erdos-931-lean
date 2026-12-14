import JSP773.DShortReplay
import JSP773.Cert.DRank43S105_14_1_8
import JSP773.Cert.DRank43S106_14_1_8
import JSP773.Cert.DRank43S107_14_1_8
import JSP773.Cert.DRank43S108_14_1_8
import JSP773.Cert.DRank43S109_14_1_8
import JSP773.Cert.DRank43S110_14_1_8
import JSP773.Cert.DRank43S111_14_1_8
import JSP773.Cert.DRank43S112_14_1_8
import JSP773.Cert.DRank43S17_15_5_6
import JSP773.Cert.DRank43S17_15_6_7
import JSP773.Cert.DRank43S17_15_7_8
import JSP773.Cert.DRank43S18_15_4_5
import JSP773.Cert.DRank43S18_15_5_6
import JSP773.Cert.DRank43S18_15_6_7
import JSP773.Cert.DRank43S18_15_7_8

namespace JSP773.DFiniteSlope

theorem cell_100_14 : ShortNeed 100 14 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_14 : ShortNeed 101 14 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_14 : ShortNeed 105 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S105_14_1_8.witness

theorem cell_106_14 : ShortNeed 106 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S106_14_1_8.witness

theorem cell_107_14 : ShortNeed 107 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S107_14_1_8.witness

theorem cell_108_14 : ShortNeed 108 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S108_14_1_8.witness

theorem cell_109_14 : ShortNeed 109 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S109_14_1_8.witness

theorem cell_110_14 : ShortNeed 110 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S110_14_1_8.witness

theorem cell_111_14 : ShortNeed 111 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S111_14_1_8.witness

theorem cell_112_14 : ShortNeed 112 14 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S112_14_1_8.witness

theorem cell_16_15 : ShortNeed 16 15 := by
  refine replayCell (by decide) [(8,9), (9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 15) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_15 : ShortNeed 17 15 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (11,13), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_15_5_6.witness
  · exact removeRank R43.S17_15_6_7.witness
  · exact removeRank R43.S17_15_7_8.witness
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_15 : ShortNeed 18 15 := by
  refine replayCell (by decide) [(4,5), (5,6), (6,7), (7,8), (9,11), (11,13), (11,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_15_4_5.witness
  · exact removeRank R43.S18_15_5_6.witness
  · exact removeRank R43.S18_15_6_7.witness
  · exact removeRank R43.S18_15_7_8.witness
  · exact removeCount (A := 17) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
