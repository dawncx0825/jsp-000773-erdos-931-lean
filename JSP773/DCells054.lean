import JSP773.DShortReplay
import JSP773.Cert.DRank43S79_12_1_7
import JSP773.Cert.DRank43S80_12_1_7
import JSP773.Cert.DRank43S81_12_1_7
import JSP773.Cert.DRank43S82_12_1_7
import JSP773.Cert.DRank43S83_12_1_7
import JSP773.Cert.DRank43S84_12_1_7
import JSP773.Cert.DRank43S85_12_1_7
import JSP773.Cert.DRank43S89_12_1_8
import JSP773.Cert.DRank43S90_12_1_8
import JSP773.Cert.DRank43S91_12_1_8
import JSP773.Cert.DRank43S92_12_1_8
import JSP773.Cert.DRank43S93_12_1_8
import JSP773.Cert.DRank43S94_12_1_8
import JSP773.Cert.DRank43S95_12_1_8
import JSP773.Cert.DRank43S96_12_1_8
import JSP773.Cert.DRank43S97_12_1_8
import JSP773.Cert.DRank43S14_13_7_8

namespace JSP773.DFiniteSlope

theorem cell_79_12 : ShortNeed 79 12 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S79_12_1_7.witness
  · exact removeCount (A := 78) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_12 : ShortNeed 80 12 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_12_1_7.witness

theorem cell_81_12 : ShortNeed 81 12 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_12_1_7.witness

theorem cell_82_12 : ShortNeed 82 12 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_12_1_7.witness

theorem cell_83_12 : ShortNeed 83 12 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S83_12_1_7.witness
  · exact removeCount (A := 82) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_12 : ShortNeed 84 12 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S84_12_1_7.witness
  · exact removeCount (A := 83) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_12 : ShortNeed 85 12 := by
  refine replayCell (by decide) [(1,7), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S85_12_1_7.witness
  · exact removeCount (A := 84) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_12 : ShortNeed 86 12 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_12 : ShortNeed 87 12 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_12 : ShortNeed 88 12 := by
  refine replayCell (by decide) [(2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_12 : ShortNeed 89 12 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S89_12_1_8.witness
  · exact removeCount (A := 88) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_12 : ShortNeed 90 12 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S90_12_1_8.witness
  · exact removeCount (A := 89) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_12 : ShortNeed 91 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_12_1_8.witness

theorem cell_92_12 : ShortNeed 92 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S92_12_1_8.witness

theorem cell_93_12 : ShortNeed 93 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S93_12_1_8.witness

theorem cell_94_12 : ShortNeed 94 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S94_12_1_8.witness

theorem cell_95_12 : ShortNeed 95 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S95_12_1_8.witness

theorem cell_96_12 : ShortNeed 96 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S96_12_1_8.witness

theorem cell_97_12 : ShortNeed 97 12 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_12_1_8.witness

theorem cell_100_12 : ShortNeed 100 12 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 11) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_12 : ShortNeed 101 12 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_14_13 : ShortNeed 14 13 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12), (12,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S14_13_7_8.witness
  · exact removeCount (A := 13) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 13) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
