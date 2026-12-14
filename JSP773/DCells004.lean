import JSP773.DShortReplay
import JSP773.Cert.DRank43S36_6_1_6
import JSP773.Cert.DRank43S36_6_1_7
import JSP773.Cert.DRank43S36_6_2_13
import JSP773.Cert.DRank43S37_6_1_6
import JSP773.Cert.DRank43S37_6_1_7
import JSP773.Cert.DRank43S37_6_2_13
import JSP773.Cert.DRank43S38_6_1_7
import JSP773.Cert.DRank43S38_6_2_13
import JSP773.Cert.DRank43S39_6_1_7
import JSP773.Cert.DRank43S39_6_2_15

namespace JSP773.DFiniteSlope

theorem cell_36_6 : ShortNeed 36 6 := by
  refine replayCell (by decide) [(1,6), (1,7), (2,13), (3,19), (3,20), (4,25), (4,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_6_1_6.witness
  · exact removeRank R43.S36_6_1_7.witness
  · exact removeRank R43.S36_6_2_13.witness
  · exact removeCount (A := 35) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_6 : ShortNeed 37 6 := by
  refine replayCell (by decide) [(1,6), (1,7), (2,13), (3,19), (3,20), (3,22), (4,25), (4,27), (4,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_6_1_6.witness
  · exact removeRank R43.S37_6_1_7.witness
  · exact removeRank R43.S37_6_2_13.witness
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_6 : ShortNeed 38 6 := by
  refine replayCell (by decide) [(1,7), (2,13), (2,15), (3,19), (3,20), (3,22), (4,25), (4,27), (4,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_6_1_7.witness
  · exact removeRank R43.S38_6_2_13.witness
  · exact removeCount (A := 37) (B := 5) 4 2 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_6 : ShortNeed 39 6 := by
  refine replayCell (by decide) [(1,7), (2,13), (2,15), (3,19), (3,20), (3,22), (3,23)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_6_1_7.witness
  · exact removeCount (A := 38) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S39_6_2_15.witness
  · exact removeCount (A := 38) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
