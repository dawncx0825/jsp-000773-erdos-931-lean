import JSP773.DShortReplay
import JSP773.Cert.DRank43S76_13_1_6
import JSP773.Cert.DRank43S77_13_1_6
import JSP773.Cert.DRank43S78_13_1_6
import JSP773.Cert.DRank43S79_13_1_6
import JSP773.Cert.DRank43S85_13_1_7
import JSP773.Cert.DRank43S86_13_1_7
import JSP773.Cert.DRank43S87_13_1_7
import JSP773.Cert.DRank43S88_13_1_7
import JSP773.Cert.DRank43S89_13_1_7
import JSP773.Cert.DRank43S90_13_1_7
import JSP773.Cert.DRank43S91_13_1_7
import JSP773.Cert.DRank43S92_13_1_7
import JSP773.Cert.DRank43S97_13_1_8
import JSP773.Cert.DRank43S98_13_1_8
import JSP773.Cert.DRank43S99_13_1_8
import JSP773.Cert.DRank43S100_13_1_8
import JSP773.Cert.DRank43S101_13_1_8
import JSP773.Cert.DRank43S102_13_1_8
import JSP773.Cert.DRank43S103_13_1_8
import JSP773.Cert.DRank43S104_13_1_8
import JSP773.Cert.DRank43S105_13_1_8
import JSP773.Cert.DRank43S15_14_7_8

namespace JSP773.DFiniteSlope

theorem cell_76_13 : ShortNeed 76 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_13_1_6.witness

theorem cell_77_13 : ShortNeed 77 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_13_1_6.witness

theorem cell_78_13 : ShortNeed 78 13 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_13_1_6.witness

theorem cell_79_13 : ShortNeed 79 13 := by
  refine replayCell (by decide) [(1,6), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S79_13_1_6.witness
  · exact removeCount (A := 78) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_13 : ShortNeed 80 13 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_13 : ShortNeed 81 13 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_13 : ShortNeed 82 13 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_13 : ShortNeed 83 13 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_13 : ShortNeed 84 13 := by
  refine replayCell (by decide) [(2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_13 : ShortNeed 85 13 := by
  refine replayCell (by decide) [(1,7), (2,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S85_13_1_7.witness
  · exact removeCount (A := 84) (B := 12) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_13 : ShortNeed 86 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_13_1_7.witness

theorem cell_87_13 : ShortNeed 87 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S87_13_1_7.witness

theorem cell_88_13 : ShortNeed 88 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S88_13_1_7.witness

theorem cell_89_13 : ShortNeed 89 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_13_1_7.witness

theorem cell_90_13 : ShortNeed 90 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S90_13_1_7.witness

theorem cell_91_13 : ShortNeed 91 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_13_1_7.witness

theorem cell_92_13 : ShortNeed 92 13 := by
  refine replayCell (by decide) [(1,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S92_13_1_7.witness

theorem cell_97_13 : ShortNeed 97 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_13_1_8.witness

theorem cell_98_13 : ShortNeed 98 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S98_13_1_8.witness

theorem cell_99_13 : ShortNeed 99 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S99_13_1_8.witness

theorem cell_100_13 : ShortNeed 100 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S100_13_1_8.witness

theorem cell_101_13 : ShortNeed 101 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_13_1_8.witness

theorem cell_102_13 : ShortNeed 102 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S102_13_1_8.witness

theorem cell_103_13 : ShortNeed 103 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S103_13_1_8.witness

theorem cell_104_13 : ShortNeed 104 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S104_13_1_8.witness

theorem cell_105_13 : ShortNeed 105 13 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S105_13_1_8.witness

theorem cell_15_14 : ShortNeed 15 14 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11), (11,12), (12,13), (13,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S15_14_7_8.witness
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 14) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
