import JSP773.DShortReplay
import JSP773.Cert.DRank43S64_6_1_11
import JSP773.Cert.DRank43S64_6_1_12
import JSP773.Cert.DRank43S65_6_1_11
import JSP773.Cert.DRank43S65_6_1_12
import JSP773.Cert.DRank43S66_6_1_11
import JSP773.Cert.DRank43S66_6_1_12
import JSP773.Cert.DRank43S66_6_1_13
import JSP773.Cert.DRank43S67_6_1_11
import JSP773.Cert.DRank43S67_6_1_12
import JSP773.Cert.DRank43S67_6_1_13
import JSP773.Cert.DRank43S68_6_1_12
import JSP773.Cert.DRank43S68_6_1_13
import JSP773.Cert.DRank43S69_6_1_12
import JSP773.Cert.DRank43S69_6_1_13
import JSP773.Cert.DRank43S70_6_1_12
import JSP773.Cert.DRank43S70_6_1_13

namespace JSP773.DFiniteSlope

theorem cell_64_6 : ShortNeed 64 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (2,21), (2,23), (2,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_6_1_11.witness
  · exact removeRank R43.S64_6_1_12.witness
  · exact removeCount (A := 63) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_6 : ShortNeed 65 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (2,23), (2,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S65_6_1_11.witness
  · exact removeRank R43.S65_6_1_12.witness
  · exact removeCount (A := 64) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 64) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_6 : ShortNeed 66 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (1,13), (2,23), (2,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_6_1_11.witness
  · exact removeRank R43.S66_6_1_12.witness
  · exact removeRank R43.S66_6_1_13.witness
  · exact removeCount (A := 65) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 65) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_6 : ShortNeed 67 6 := by
  refine replayCell (by decide) [(1,11), (1,12), (1,13), (2,23), (2,25)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_6_1_11.witness
  · exact removeRank R43.S67_6_1_12.witness
  · exact removeRank R43.S67_6_1_13.witness
  · exact removeCount (A := 66) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 66) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_6 : ShortNeed 68 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (2,23), (2,25), (2,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_6_1_12.witness
  · exact removeRank R43.S68_6_1_13.witness
  · exact removeCount (A := 67) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 67) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_6 : ShortNeed 69 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (2,23), (2,25), (2,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S69_6_1_12.witness
  · exact removeRank R43.S69_6_1_13.witness
  · exact removeCount (A := 68) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 68) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 68) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_6 : ShortNeed 70 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (2,23), (2,25), (2,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_6_1_12.witness
  · exact removeRank R43.S70_6_1_13.witness
  · exact removeCount (A := 69) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 69) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 69) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
