import JSP773.DShortReplay
import JSP773.Cert.DRank43S59_17_2_7
import JSP773.Cert.DRank43S60_17_2_7
import JSP773.Cert.DRank43S65_17_1_4
import JSP773.Cert.DRank43S66_17_1_4
import JSP773.Cert.DRank43S67_17_1_4
import JSP773.Cert.DRank43S68_17_1_4
import JSP773.Cert.DRank43S69_17_1_4
import JSP773.Cert.DRank43S81_17_1_5
import JSP773.Cert.DRank43S82_17_1_5
import JSP773.Cert.DRank43S83_17_1_5
import JSP773.Cert.DRank43S84_17_1_5
import JSP773.Cert.DRank43S85_17_1_5
import JSP773.Cert.DRank43S86_17_1_5
import JSP773.Cert.DRank43S97_17_1_6
import JSP773.Cert.DRank43S98_17_1_6

namespace JSP773.DFiniteSlope

theorem cell_59_17 : ShortNeed 59 17 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_17_2_7.witness
  · exact removeCount (A := 58) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_17 : ShortNeed 60 17 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_17_2_7.witness
  · exact removeCount (A := 59) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_17 : ShortNeed 61 17 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_17 : ShortNeed 62 17 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_17 : ShortNeed 63 17 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_17 : ShortNeed 65 17 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_17_1_4.witness

theorem cell_66_17 : ShortNeed 66 17 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_17_1_4.witness

theorem cell_67_17 : ShortNeed 67 17 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_17_1_4.witness

theorem cell_68_17 : ShortNeed 68 17 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_17_1_4.witness

theorem cell_69_17 : ShortNeed 69 17 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_17_1_4.witness

theorem cell_70_17 : ShortNeed 70 17 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_17 : ShortNeed 71 17 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_17 : ShortNeed 72 17 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_17 : ShortNeed 73 17 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 72) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_17 : ShortNeed 74 17 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_17 : ShortNeed 75 17 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_17 : ShortNeed 76 17 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_17 : ShortNeed 77 17 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_17 : ShortNeed 81 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_17_1_5.witness

theorem cell_82_17 : ShortNeed 82 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_17_1_5.witness

theorem cell_83_17 : ShortNeed 83 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_17_1_5.witness

theorem cell_84_17 : ShortNeed 84 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S84_17_1_5.witness

theorem cell_85_17 : ShortNeed 85 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_17_1_5.witness

theorem cell_86_17 : ShortNeed 86 17 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_17_1_5.witness

theorem cell_89_17 : ShortNeed 89 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_17 : ShortNeed 90 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_17 : ShortNeed 91 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_92_17 : ShortNeed 92 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 91) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_93_17 : ShortNeed 93 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 92) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_94_17 : ShortNeed 94 17 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 93) (B := 16) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_97_17 : ShortNeed 97 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_17_1_6.witness

theorem cell_98_17 : ShortNeed 98 17 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S98_17_1_6.witness


end JSP773.DFiniteSlope
