import JSP773.DShortReplay
import JSP773.Cert.DRank43S67_20_2_7
import JSP773.Cert.DRank43S68_20_2_7
import JSP773.Cert.DRank43S69_20_2_7
import JSP773.Cert.DRank43S70_20_2_7
import JSP773.Cert.DRank43S71_20_2_7
import JSP773.Cert.DRank43S77_20_1_4
import JSP773.Cert.DRank43S78_20_1_4
import JSP773.Cert.DRank43S79_20_1_4
import JSP773.Cert.DRank43S80_20_1_4
import JSP773.Cert.DRank43S81_20_1_4
import JSP773.Cert.DRank43S96_20_1_5
import JSP773.Cert.DRank43S97_20_1_5

namespace JSP773.DFiniteSlope

theorem cell_65_20 : ShortNeed 65 20 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 64) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_20 : ShortNeed 66 20 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 65) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_20 : ShortNeed 67 20 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_20_2_7.witness
  · exact removeCount (A := 66) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_20 : ShortNeed 68 20 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_20_2_7.witness

theorem cell_69_20 : ShortNeed 69 20 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_20_2_7.witness

theorem cell_70_20 : ShortNeed 70 20 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_20_2_7.witness
  · exact removeCount (A := 69) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_20 : ShortNeed 71 20 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_20_2_7.witness
  · exact removeCount (A := 70) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_20 : ShortNeed 72 20 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 71) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_20 : ShortNeed 73 20 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_20 : ShortNeed 74 20 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_20 : ShortNeed 77 20 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_20_1_4.witness

theorem cell_78_20 : ShortNeed 78 20 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_20_1_4.witness

theorem cell_79_20 : ShortNeed 79 20 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_20_1_4.witness

theorem cell_80_20 : ShortNeed 80 20 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_20_1_4.witness

theorem cell_81_20 : ShortNeed 81 20 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S81_20_1_4.witness

theorem cell_83_20 : ShortNeed 83 20 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_20 : ShortNeed 84 20 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_20 : ShortNeed 85 20 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_20 : ShortNeed 86 20 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 85) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_87_20 : ShortNeed 87 20 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 86) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 86) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_88_20 : ShortNeed 88 20 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 87) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_89_20 : ShortNeed 89 20 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 88) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 88) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_90_20 : ShortNeed 90 20 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 89) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 89) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_20 : ShortNeed 91 20 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 90) (B := 19) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_96_20 : ShortNeed 96 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S96_20_1_5.witness

theorem cell_97_20 : ShortNeed 97 20 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S97_20_1_5.witness


end JSP773.DFiniteSlope
