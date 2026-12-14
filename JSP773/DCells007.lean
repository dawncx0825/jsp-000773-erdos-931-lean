import JSP773.DShortReplay
import JSP773.Cert.DRank43S49_6_1_8
import JSP773.Cert.DRank43S49_6_1_9
import JSP773.Cert.DRank43S50_6_1_9
import JSP773.Cert.DRank43S51_6_1_9
import JSP773.Cert.DRank43S51_6_1_10
import JSP773.Cert.DRank43S52_6_1_9
import JSP773.Cert.DRank43S52_6_1_10
import JSP773.Cert.DRank43S53_6_1_9
import JSP773.Cert.DRank43S53_6_1_10
import JSP773.Cert.DRank43S54_6_1_9
import JSP773.Cert.DRank43S54_6_1_10
import JSP773.Cert.DRank43S55_6_1_9
import JSP773.Cert.DRank43S55_6_1_10

namespace JSP773.DFiniteSlope

theorem cell_49_6 : ShortNeed 49 6 := by
  refine replayCell (by decide) [(1,8), (1,9), (2,17), (2,19), (3,25), (3,26), (3,28), (3,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_6_1_8.witness
  · exact removeRank R43.S49_6_1_9.witness
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_6 : ShortNeed 50 6 := by
  refine replayCell (by decide) [(1,9), (2,17), (2,19), (3,25), (3,26), (3,28), (3,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_6_1_9.witness
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_6 : ShortNeed 51 6 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,17), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_6_1_9.witness
  · exact removeRank R43.S51_6_1_10.witness
  · exact removeCount (A := 50) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_6 : ShortNeed 52 6 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,17), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_6_1_9.witness
  · exact removeRank R43.S52_6_1_10.witness
  · exact removeCount (A := 51) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_6 : ShortNeed 53 6 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19), (2,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_6_1_9.witness
  · exact removeRank R43.S53_6_1_10.witness
  · exact removeCount (A := 52) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_6 : ShortNeed 54 6 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19), (2,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_6_1_9.witness
  · exact removeRank R43.S54_6_1_10.witness
  · exact removeCount (A := 53) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_6 : ShortNeed 55 6 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19), (2,21)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_6_1_9.witness
  · exact removeRank R43.S55_6_1_10.witness
  · exact removeCount (A := 54) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
