import JSP773.DShortReplay
import JSP773.Cert.DRank43S45_6_1_8
import JSP773.Cert.DRank43S46_6_1_8
import JSP773.Cert.DRank43S46_6_1_9
import JSP773.Cert.DRank43S47_6_1_8
import JSP773.Cert.DRank43S47_6_1_9
import JSP773.Cert.DRank43S48_6_1_8
import JSP773.Cert.DRank43S48_6_1_9

namespace JSP773.DFiniteSlope

theorem cell_45_6 : ShortNeed 45 6 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17), (3,22), (3,23), (3,25), (3,26)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_6_1_8.witness
  · exact removeCount (A := 44) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 5) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_6 : ShortNeed 46 6 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,15), (2,17), (3,23), (3,25), (3,26)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S46_6_1_8.witness
  · exact removeRank R43.S46_6_1_9.witness
  · exact removeCount (A := 45) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_6 : ShortNeed 47 6 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,17), (3,23), (3,25), (3,26), (3,28)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_6_1_8.witness
  · exact removeRank R43.S47_6_1_9.witness
  · exact removeCount (A := 46) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_6 : ShortNeed 48 6 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,17), (2,19), (3,25), (3,26), (3,28)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_6_1_8.witness
  · exact removeRank R43.S48_6_1_9.witness
  · exact removeCount (A := 47) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 5) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
