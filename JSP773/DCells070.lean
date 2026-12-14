import JSP773.DShortReplay
import JSP773.Cert.DRank43S57_15_1_4
import JSP773.Cert.DRank43S58_15_1_4
import JSP773.Cert.DRank43S59_15_1_4
import JSP773.Cert.DRank43S60_15_1_4
import JSP773.Cert.DRank43S61_15_1_4
import JSP773.Cert.DRank43S71_15_1_5
import JSP773.Cert.DRank43S72_15_1_5
import JSP773.Cert.DRank43S73_15_1_5
import JSP773.Cert.DRank43S74_15_1_5
import JSP773.Cert.DRank43S75_15_1_5
import JSP773.Cert.DRank43S76_15_1_5
import JSP773.Cert.DRank43S85_15_1_6
import JSP773.Cert.DRank43S86_15_1_6
import JSP773.Cert.DRank43S87_15_1_6
import JSP773.Cert.DRank43S88_15_1_6
import JSP773.Cert.DRank43S89_15_1_6
import JSP773.Cert.DRank43S90_15_1_6
import JSP773.Cert.DRank43S91_15_1_6

namespace JSP773.DFiniteSlope

theorem cell_56_15 : ShortNeed 56 15 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 55) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_15 : ShortNeed 57 15 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S57_15_1_4.witness

theorem cell_58_15 : ShortNeed 58 15 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_15_1_4.witness

theorem cell_59_15 : ShortNeed 59 15 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S59_15_1_4.witness

theorem cell_60_15 : ShortNeed 60 15 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S60_15_1_4.witness

theorem cell_61_15 : ShortNeed 61 15 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_15_1_4.witness
  · exact removeCount (A := 60) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_15 : ShortNeed 62 15 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_15 : ShortNeed 63 15 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_15 : ShortNeed 64 15 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_15 : ShortNeed 65 15 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 64) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_15 : ShortNeed 66 15 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_15 : ShortNeed 67 15 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_68_15 : ShortNeed 68 15 := by
  refine replayCell (by decide) [(2,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 67) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_71_15 : ShortNeed 71 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_15_1_5.witness

theorem cell_72_15 : ShortNeed 72 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_15_1_5.witness

theorem cell_73_15 : ShortNeed 73 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_15_1_5.witness

theorem cell_74_15 : ShortNeed 74 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_15_1_5.witness

theorem cell_75_15 : ShortNeed 75 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_15_1_5.witness

theorem cell_76_15 : ShortNeed 76 15 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_15_1_5.witness

theorem cell_78_15 : ShortNeed 78 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_15 : ShortNeed 79 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_15 : ShortNeed 80 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_15 : ShortNeed 81 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_15 : ShortNeed 82 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_15 : ShortNeed 83 15 := by
  refine replayCell (by decide) [(2,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 14) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_85_15 : ShortNeed 85 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_15_1_6.witness

theorem cell_86_15 : ShortNeed 86 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_15_1_6.witness

theorem cell_87_15 : ShortNeed 87 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S87_15_1_6.witness

theorem cell_88_15 : ShortNeed 88 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S88_15_1_6.witness

theorem cell_89_15 : ShortNeed 89 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S89_15_1_6.witness

theorem cell_90_15 : ShortNeed 90 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S90_15_1_6.witness

theorem cell_91_15 : ShortNeed 91 15 := by
  refine replayCell (by decide) [(1,6)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S91_15_1_6.witness


end JSP773.DFiniteSlope
