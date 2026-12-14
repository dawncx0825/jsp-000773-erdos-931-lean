import JSP773.DShortReplay
import JSP773.Cert.DRank43S75_10_1_8
import JSP773.Cert.DRank43S76_10_1_8
import JSP773.Cert.DRank43S77_10_1_8
import JSP773.Cert.DRank43S78_10_1_8
import JSP773.Cert.DRank43S79_10_1_8
import JSP773.Cert.DRank43S80_10_1_8
import JSP773.Cert.DRank43S81_10_1_8
import JSP773.Cert.DRank43S82_10_1_9
import JSP773.Cert.DRank43S83_10_1_9
import JSP773.Cert.DRank43S84_10_1_9
import JSP773.Cert.DRank43S85_10_1_9
import JSP773.Cert.DRank43S86_10_1_9
import JSP773.Cert.DRank43S87_10_1_9
import JSP773.Cert.DRank43S88_10_1_9
import JSP773.Cert.DRank43S89_10_1_9
import JSP773.Cert.DRank43S90_10_1_9
import JSP773.Cert.DRank43S12_11_6_7
import JSP773.Cert.DRank43S12_11_7_8

namespace JSP773.DFiniteSlope

theorem cell_75_10 : ShortNeed 75 10 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S75_10_1_8.witness
  · exact removeCount (A := 74) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_10 : ShortNeed 76 10 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S76_10_1_8.witness
  · exact removeCount (A := 75) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_10 : ShortNeed 77 10 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S77_10_1_8.witness
  · exact removeCount (A := 76) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_10 : ShortNeed 78 10 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S78_10_1_8.witness
  · exact removeCount (A := 77) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_10 : ShortNeed 79 10 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S79_10_1_8.witness
  · exact removeCount (A := 78) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_10 : ShortNeed 80 10 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S80_10_1_8.witness
  · exact removeCount (A := 79) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_10 : ShortNeed 81 10 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_10_1_8.witness

theorem cell_82_10 : ShortNeed 82 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_10_1_9.witness

theorem cell_83_10 : ShortNeed 83 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_10_1_9.witness

theorem cell_84_10 : ShortNeed 84 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S84_10_1_9.witness

theorem cell_85_10 : ShortNeed 85 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_10_1_9.witness

theorem cell_86_10 : ShortNeed 86 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_10_1_9.witness

theorem cell_87_10 : ShortNeed 87 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S87_10_1_9.witness

theorem cell_88_10 : ShortNeed 88 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S88_10_1_9.witness

theorem cell_89_10 : ShortNeed 89 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_10_1_9.witness

theorem cell_90_10 : ShortNeed 90 10 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S90_10_1_9.witness

theorem cell_91_10 : ShortNeed 91 10 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 9) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 90) (B := 9) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_12_11 : ShortNeed 12 11 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9), (9,10), (10,11), (11,12), (11,13), (12,13), (13,14), (13,15), (14,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S12_11_6_7.witness
  · exact removeRank R43.S12_11_7_8.witness
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 11) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
