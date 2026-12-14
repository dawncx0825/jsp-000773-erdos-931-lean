import JSP773.DShortReplay
import JSP773.Cert.DRank43S50_7_1_7
import JSP773.Cert.DRank43S50_7_1_8
import JSP773.Cert.DRank43S51_7_1_8
import JSP773.Cert.DRank43S52_7_1_8
import JSP773.Cert.DRank43S53_7_1_8
import JSP773.Cert.DRank43S54_7_1_8
import JSP773.Cert.DRank43S55_7_1_8
import JSP773.Cert.DRank43S55_7_1_9
import JSP773.Cert.DRank43S56_7_1_8
import JSP773.Cert.DRank43S56_7_1_9
import JSP773.Cert.DRank43S57_7_1_8
import JSP773.Cert.DRank43S57_7_1_9
import JSP773.Cert.DRank43S58_7_1_9
import JSP773.Cert.DRank43S59_7_1_9
import JSP773.Cert.DRank43S60_7_1_9
import JSP773.Cert.DRank43S61_7_1_9
import JSP773.Cert.DRank43S61_7_1_10
import JSP773.Cert.DRank43S62_7_1_9
import JSP773.Cert.DRank43S62_7_1_10
import JSP773.Cert.DRank43S63_7_1_9
import JSP773.Cert.DRank43S63_7_1_10
import JSP773.Cert.DRank43S64_7_1_9
import JSP773.Cert.DRank43S64_7_1_10
import JSP773.Cert.DRank43S65_7_1_10
import JSP773.Cert.DRank43S66_7_1_10
import JSP773.Cert.DRank43S67_7_1_10
import JSP773.Cert.DRank43S67_7_1_11

namespace JSP773.DFiniteSlope

theorem cell_50_7 : ShortNeed 50 7 := by
  refine replayCell (by decide) [(1,7), (1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_7_1_7.witness
  · exact removeRank R43.S50_7_1_8.witness
  · exact removeCount (A := 49) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_7 : ShortNeed 51 7 := by
  refine replayCell (by decide) [(1,8), (2,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S51_7_1_8.witness
  · exact removeCount (A := 50) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_7 : ShortNeed 52 7 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_7_1_8.witness
  · exact removeCount (A := 51) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_7 : ShortNeed 53 7 := by
  refine replayCell (by decide) [(1,8), (2,15), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S53_7_1_8.witness
  · exact removeCount (A := 52) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_7 : ShortNeed 54 7 := by
  refine replayCell (by decide) [(1,8), (2,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S54_7_1_8.witness
  · exact removeCount (A := 53) (B := 6) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_7 : ShortNeed 55 7 := by
  refine replayCell (by decide) [(1,8), (1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S55_7_1_8.witness
  · exact removeRank R43.S55_7_1_9.witness

theorem cell_56_7 : ShortNeed 56 7 := by
  refine replayCell (by decide) [(1,8), (1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S56_7_1_8.witness
  · exact removeRank R43.S56_7_1_9.witness

theorem cell_57_7 : ShortNeed 57 7 := by
  refine replayCell (by decide) [(1,8), (1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_7_1_8.witness
  · exact removeRank R43.S57_7_1_9.witness

theorem cell_58_7 : ShortNeed 58 7 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S58_7_1_9.witness

theorem cell_59_7 : ShortNeed 59 7 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S59_7_1_9.witness

theorem cell_60_7 : ShortNeed 60 7 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S60_7_1_9.witness

theorem cell_61_7 : ShortNeed 61 7 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_7_1_9.witness
  · exact removeRank R43.S61_7_1_10.witness

theorem cell_62_7 : ShortNeed 62 7 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S62_7_1_9.witness
  · exact removeRank R43.S62_7_1_10.witness

theorem cell_63_7 : ShortNeed 63 7 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_7_1_9.witness
  · exact removeRank R43.S63_7_1_10.witness

theorem cell_64_7 : ShortNeed 64 7 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_7_1_9.witness
  · exact removeRank R43.S64_7_1_10.witness

theorem cell_65_7 : ShortNeed 65 7 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_7_1_10.witness

theorem cell_66_7 : ShortNeed 66 7 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_7_1_10.witness

theorem cell_67_7 : ShortNeed 67 7 := by
  refine replayCell (by decide) [(1,10), (1,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_7_1_10.witness
  · exact removeRank R43.S67_7_1_11.witness


end JSP773.DFiniteSlope
