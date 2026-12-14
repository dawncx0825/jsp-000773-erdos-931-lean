import JSP773.DShortReplay
import JSP773.Cert.DRank43S77_5_1_17
import JSP773.Cert.DRank43S77_5_1_18
import JSP773.Cert.DRank43S78_5_1_17
import JSP773.Cert.DRank43S78_5_1_18
import JSP773.Cert.DRank43S79_5_1_17
import JSP773.Cert.DRank43S79_5_1_18
import JSP773.Cert.DRank43S80_5_1_18
import JSP773.Cert.DRank43S81_5_1_18
import JSP773.Cert.DRank43S81_5_1_19
import JSP773.Cert.DRank43S82_5_1_18
import JSP773.Cert.DRank43S82_5_1_19
import JSP773.Cert.DRank43S83_5_1_19
import JSP773.Cert.DRank43S84_5_1_19

namespace JSP773.DFiniteSlope

theorem cell_77_5 : ShortNeed 77 5 := by
  refine replayCell (by decide) [(1,16), (1,17), (1,18), (1,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S77_5_1_17.witness
  · exact removeRank R43.S77_5_1_18.witness
  · exact removeCount (A := 76) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_5 : ShortNeed 78 5 := by
  refine replayCell (by decide) [(1,16), (1,17), (1,18), (1,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S78_5_1_17.witness
  · exact removeRank R43.S78_5_1_18.witness
  · exact removeCount (A := 77) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_5 : ShortNeed 79 5 := by
  refine replayCell (by decide) [(1,16), (1,17), (1,18), (1,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S79_5_1_17.witness
  · exact removeRank R43.S79_5_1_18.witness
  · exact removeCount (A := 78) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_5 : ShortNeed 80 5 := by
  refine replayCell (by decide) [(1,16), (1,17), (1,18), (1,19)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 79) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S80_5_1_18.witness
  · exact removeCount (A := 79) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_5 : ShortNeed 81 5 := by
  refine replayCell (by decide) [(1,16), (1,17), (1,18), (1,19), (1,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 80) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 80) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S81_5_1_18.witness
  · exact removeRank R43.S81_5_1_19.witness
  · exact removeCount (A := 80) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_5 : ShortNeed 82 5 := by
  refine replayCell (by decide) [(1,17), (1,18), (1,19), (1,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 81) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S82_5_1_18.witness
  · exact removeRank R43.S82_5_1_19.witness
  · exact removeCount (A := 81) (B := 4) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_83_5 : ShortNeed 83 5 := by
  refine replayCell (by decide) [(1,17), (1,18), (1,19), (1,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 82) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 82) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S83_5_1_19.witness
  · exact removeCount (A := 82) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_84_5 : ShortNeed 84 5 := by
  refine replayCell (by decide) [(1,17), (1,18), (1,19), (1,20)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 83) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S84_5_1_19.witness
  · exact removeCount (A := 83) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
