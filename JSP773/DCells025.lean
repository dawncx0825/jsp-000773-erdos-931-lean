import JSP773.DShortReplay
import JSP773.Cert.DRank43S71_8_1_9
import JSP773.Cert.DRank43S71_8_1_10
import JSP773.Cert.DRank43S72_8_1_9
import JSP773.Cert.DRank43S72_8_1_10
import JSP773.Cert.DRank43S73_8_1_9
import JSP773.Cert.DRank43S73_8_1_10
import JSP773.Cert.DRank43S74_8_1_10
import JSP773.Cert.DRank43S75_8_1_10
import JSP773.Cert.DRank43S76_8_1_10
import JSP773.Cert.DRank43S77_8_1_10
import JSP773.Cert.DRank43S78_8_1_10
import JSP773.Cert.DRank43S79_8_1_10
import JSP773.Cert.DRank43S79_8_1_11
import JSP773.Cert.DRank43S80_8_1_11
import JSP773.Cert.DRank43S81_8_1_11
import JSP773.Cert.DRank43S82_8_1_11
import JSP773.Cert.DRank43S83_8_1_11

namespace JSP773.DFiniteSlope

theorem cell_71_8 : ShortNeed 71 8 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_8_1_9.witness
  · exact removeRank R43.S71_8_1_10.witness
  · exact removeCount (A := 70) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_8 : ShortNeed 72 8 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S72_8_1_9.witness
  · exact removeRank R43.S72_8_1_10.witness
  · exact removeCount (A := 71) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_8 : ShortNeed 73 8 := by
  refine replayCell (by decide) [(1,9), (1,10), (2,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_8_1_9.witness
  · exact removeRank R43.S73_8_1_10.witness
  · exact removeCount (A := 72) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_8 : ShortNeed 74 8 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_8_1_10.witness

theorem cell_75_8 : ShortNeed 75 8 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_8_1_10.witness

theorem cell_76_8 : ShortNeed 76 8 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_8_1_10.witness

theorem cell_77_8 : ShortNeed 77 8 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_8_1_10.witness

theorem cell_78_8 : ShortNeed 78 8 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S78_8_1_10.witness
  · exact removeCount (A := 77) (B := 7) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_8 : ShortNeed 79 8 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S79_8_1_10.witness
  · exact removeRank R43.S79_8_1_11.witness

theorem cell_80_8 : ShortNeed 80 8 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 7) 3 1 1 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S80_8_1_11.witness

theorem cell_81_8 : ShortNeed 81 8 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 7) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S81_8_1_11.witness

theorem cell_82_8 : ShortNeed 82 8 := by
  refine replayCell (by decide) [(1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_8_1_11.witness

theorem cell_83_8 : ShortNeed 83 8 := by
  refine replayCell (by decide) [(1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_8_1_11.witness

theorem cell_84_8 : ShortNeed 84 8 := by
  refine replayCell (by decide) [(1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 7) 3 1 1 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
