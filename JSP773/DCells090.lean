import JSP773.DShortReplay
import JSP773.Cert.DRank43S64_19_2_7
import JSP773.Cert.DRank43S65_19_2_7
import JSP773.Cert.DRank43S66_19_2_7
import JSP773.Cert.DRank43S67_19_2_7
import JSP773.Cert.DRank43S73_19_1_4
import JSP773.Cert.DRank43S74_19_1_4
import JSP773.Cert.DRank43S75_19_1_4
import JSP773.Cert.DRank43S76_19_1_4
import JSP773.Cert.DRank43S77_19_1_4
import JSP773.Cert.DRank43S91_19_1_5
import JSP773.Cert.DRank43S92_19_1_5
import JSP773.Cert.DRank43S93_19_1_5
import JSP773.Cert.DRank43S94_19_1_5
import JSP773.Cert.DRank43S95_19_1_5
import JSP773.Cert.DRank43S96_19_1_5
import JSP773.Cert.DRank43S109_19_1_6

namespace JSP773.DFiniteSlope

theorem cell_64_19 : ShortNeed 64 19 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_19_2_7.witness
  · exact removeCount (A := 63) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_19 : ShortNeed 65 19 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_19_2_7.witness

theorem cell_66_19 : ShortNeed 66 19 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_19_2_7.witness

theorem cell_67_19 : ShortNeed 67 19 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_19_2_7.witness
  · exact removeCount (A := 66) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_19 : ShortNeed 68 19 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_69_19 : ShortNeed 69 19 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 68) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_19 : ShortNeed 70 19 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 69) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_19 : ShortNeed 73 19 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_19_1_4.witness

theorem cell_74_19 : ShortNeed 74 19 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_19_1_4.witness

theorem cell_75_19 : ShortNeed 75 19 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_19_1_4.witness

theorem cell_76_19 : ShortNeed 76 19 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_19_1_4.witness

theorem cell_77_19 : ShortNeed 77 19 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_19_1_4.witness

theorem cell_79_19 : ShortNeed 79 19 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_19 : ShortNeed 80 19 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_19 : ShortNeed 81 19 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_19 : ShortNeed 82 19 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_19 : ShortNeed 83 19 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_19 : ShortNeed 84 19 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_19 : ShortNeed 85 19 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 84) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_86_19 : ShortNeed 86 19 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 85) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_91_19 : ShortNeed 91 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_19_1_5.witness

theorem cell_92_19 : ShortNeed 92 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S92_19_1_5.witness

theorem cell_93_19 : ShortNeed 93 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S93_19_1_5.witness

theorem cell_94_19 : ShortNeed 94 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S94_19_1_5.witness

theorem cell_95_19 : ShortNeed 95 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S95_19_1_5.witness

theorem cell_96_19 : ShortNeed 96 19 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S96_19_1_5.witness

theorem cell_100_19 : ShortNeed 100 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 99) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_101_19 : ShortNeed 101 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 100) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_102_19 : ShortNeed 102 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 101) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_103_19 : ShortNeed 103 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 102) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_104_19 : ShortNeed 104 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 103) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_105_19 : ShortNeed 105 19 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 104) (B := 18) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_109_19 : ShortNeed 109 19 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S109_19_1_6.witness


end JSP773.DFiniteSlope
