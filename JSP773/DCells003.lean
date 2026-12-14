import JSP773.DShortReplay
import JSP773.Cert.DRank43S85_5_1_19
import JSP773.Cert.DRank43S33_6_1_6
import JSP773.Cert.DRank43S33_6_2_11
import JSP773.Cert.DRank43S33_6_2_13
import JSP773.Cert.DRank43S35_6_1_6
import JSP773.Cert.DRank43S35_6_2_13

namespace JSP773.DFiniteSlope

theorem cell_85_5 : ShortNeed 85 5 := by
  refine replayCell (by decide) [(1,17), (1,18), (1,19), (1,20), (1,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 84) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S85_5_1_19.witness
  · exact removeCount (A := 84) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 84) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_5 : ShortNeed 86 5 := by
  refine replayCell (by decide) [(1,17), (1,18), (1,19), (1,20), (1,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 85) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 85) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 85) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 85) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_5 : ShortNeed 87 5 := by
  refine replayCell (by decide) [(1,18), (1,19), (1,20), (1,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 86) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 86) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 86) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_5 : ShortNeed 88 5 := by
  refine replayCell (by decide) [(1,18), (1,19), (1,20), (1,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 87) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 87) (B := 4) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 87) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_6 : ShortNeed 33 6 := by
  refine replayCell (by decide) [(1,6), (2,11), (2,13), (3,16), (3,17), (3,19), (4,23), (4,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_6_1_6.witness
  · exact removeRank R43.S33_6_2_11.witness
  · exact removeRank R43.S33_6_2_13.witness
  · exact removeCount (A := 32) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_6 : ShortNeed 35 6 := by
  refine replayCell (by decide) [(1,6), (2,13), (3,17), (3,19), (3,20), (4,23), (4,25), (4,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_6_1_6.witness
  · exact removeRank R43.S35_6_2_13.witness
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
