import JSP773.DShortReplay
import JSP773.Cert.DRank43S82_6_1_15
import JSP773.Cert.DRank43S16_7_2_5
import JSP773.Cert.DRank43S16_7_3_7
import JSP773.Cert.DRank43S16_7_4_9
import JSP773.Cert.DRank43S17_7_2_5
import JSP773.Cert.DRank43S17_7_3_7
import JSP773.Cert.DRank43S17_7_3_8
import JSP773.Cert.DRank43S18_7_2_5
import JSP773.Cert.DRank43S18_7_3_8

namespace JSP773.DFiniteSlope

theorem cell_80_6 : ShortNeed 80 6 := by
  refine replayCell (by decide) [(1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 5) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 79) (B := 5) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_6 : ShortNeed 81 6 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 5) 4 2 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 5) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_6 : ShortNeed 82 6 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S82_6_1_15.witness
  · exact removeCount (A := 81) (B := 5) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_6 : ShortNeed 83 6 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 82) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 82) (B := 5) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_16_7 : ShortNeed 16 7 := by
  refine replayCell (by decide) [(2,5), (3,7), (4,9), (5,11), (5,12), (5,13), (6,13), (7,15), (7,16), (7,17), (7,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S16_7_2_5.witness
  · exact removeRank R43.S16_7_3_7.witness
  · exact removeRank R43.S16_7_4_9.witness
  · exact removeCount (A := 15) (B := 6) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 15) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_17_7 : ShortNeed 17 7 := by
  refine replayCell (by decide) [(2,5), (3,7), (3,8), (4,11), (5,12), (5,13), (5,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S17_7_2_5.witness
  · exact removeRank R43.S17_7_3_7.witness
  · exact removeRank R43.S17_7_3_8.witness
  · exact removeCount (A := 16) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 16) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_18_7 : ShortNeed 18 7 := by
  refine replayCell (by decide) [(2,5), (3,8), (4,11), (5,13), (5,14), (6,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S18_7_2_5.witness
  · exact removeRank R43.S18_7_3_8.witness
  · exact removeCount (A := 17) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 17) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
