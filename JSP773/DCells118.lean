import JSP773.DShortReplay
import JSP773.Cert.DRank43S73_25_1_3
import JSP773.Cert.DRank43S74_25_1_3
import JSP773.Cert.DRank43S75_25_1_3
import JSP773.Cert.DRank43S76_25_1_3
import JSP773.Cert.DRank43S97_25_1_4
import JSP773.Cert.DRank43S98_25_1_4
import JSP773.Cert.DRank43S99_25_1_4
import JSP773.Cert.DRank43S100_25_1_4
import JSP773.Cert.DRank43S101_25_1_4
import JSP773.Cert.DRank43S121_25_1_5
import JSP773.Cert.DRank43S122_25_1_5
import JSP773.Cert.DRank43S123_25_1_5
import JSP773.Cert.DRank43S124_25_1_5
import JSP773.Cert.DRank43S125_25_1_5
import JSP773.Cert.DRank43S126_25_1_5

namespace JSP773.DFiniteSlope

theorem cell_69_25 : ShortNeed 69 25 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_25 : ShortNeed 73 25 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_25_1_3.witness

theorem cell_74_25 : ShortNeed 74 25 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_25_1_3.witness

theorem cell_75_25 : ShortNeed 75 25 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_25_1_3.witness

theorem cell_76_25 : ShortNeed 76 25 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_25_1_3.witness

theorem cell_81_25 : ShortNeed 81 25 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_25 : ShortNeed 82 25 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_25 : ShortNeed 83 25 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_25 : ShortNeed 84 25 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_25 : ShortNeed 85 25 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 24) 3 1 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_25 : ShortNeed 86 25 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_25 : ShortNeed 87 25 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_25 : ShortNeed 88 25 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_25 : ShortNeed 89 25 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_25 : ShortNeed 90 25 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_25 : ShortNeed 91 25 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_92_25 : ShortNeed 92 25 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_25 : ShortNeed 97 25 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_25_1_4.witness

theorem cell_98_25 : ShortNeed 98 25 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S98_25_1_4.witness

theorem cell_99_25 : ShortNeed 99 25 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S99_25_1_4.witness

theorem cell_100_25 : ShortNeed 100 25 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S100_25_1_4.witness

theorem cell_101_25 : ShortNeed 101 25 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S101_25_1_4.witness

theorem cell_109_25 : ShortNeed 109 25 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 108) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_110_25 : ShortNeed 110 25 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 109) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_111_25 : ShortNeed 111 25 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 110) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_112_25 : ShortNeed 112 25 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 111) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_113_25 : ShortNeed 113 25 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 112) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_121_25 : ShortNeed 121 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S121_25_1_5.witness

theorem cell_122_25 : ShortNeed 122 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S122_25_1_5.witness

theorem cell_123_25 : ShortNeed 123 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S123_25_1_5.witness

theorem cell_124_25 : ShortNeed 124 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S124_25_1_5.witness

theorem cell_125_25 : ShortNeed 125 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S125_25_1_5.witness

theorem cell_126_25 : ShortNeed 126 25 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S126_25_1_5.witness

theorem cell_133_25 : ShortNeed 133 25 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 132) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_134_25 : ShortNeed 134 25 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 133) (B := 24) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
