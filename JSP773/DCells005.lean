import JSP773.DShortReplay
import JSP773.Cert.DRank43S40_6_1_7
import JSP773.Cert.DRank43S40_6_2_15
import JSP773.Cert.DRank43S41_6_1_7
import JSP773.Cert.DRank43S41_6_1_8
import JSP773.Cert.DRank43S41_6_2_15
import JSP773.Cert.DRank43S42_6_1_7
import JSP773.Cert.DRank43S42_6_1_8
import JSP773.Cert.DRank43S42_6_2_15
import JSP773.Cert.DRank43S43_6_1_7
import JSP773.Cert.DRank43S43_6_1_8
import JSP773.Cert.DRank43S44_6_1_8

namespace JSP773.DFiniteSlope

theorem cell_40_6 : ShortNeed 40 6 := by
  refine replayCell (by decide) [(1,7), (2,13), (2,15), (3,20), (3,22), (3,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_6_1_7.witness
  · exact removeCount (A := 39) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S40_6_2_15.witness
  · exact removeCount (A := 39) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_6 : ShortNeed 41 6 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15), (3,20), (3,22), (3,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_6_1_7.witness
  · exact removeRank R43.S41_6_1_8.witness
  · exact removeRank R43.S41_6_2_15.witness
  · exact removeCount (A := 40) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_6 : ShortNeed 42 6 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15), (3,22), (3,23), (3,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_6_1_7.witness
  · exact removeRank R43.S42_6_1_8.witness
  · exact removeRank R43.S42_6_2_15.witness
  · exact removeCount (A := 41) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_6 : ShortNeed 43 6 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15), (2,17), (3,22), (3,23), (3,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_6_1_7.witness
  · exact removeRank R43.S43_6_1_8.witness
  · exact removeCount (A := 42) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 5) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_6 : ShortNeed 44 6 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17), (3,22), (3,23), (3,25), (3,26)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_6_1_8.witness
  · exact removeCount (A := 43) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 5) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
