import JSP773.DShortReplay
import JSP773.Cert.DRank43S48_14_2_7
import JSP773.Cert.DRank43S49_14_2_7
import JSP773.Cert.DRank43S50_14_2_7
import JSP773.Cert.DRank43S53_14_1_4
import JSP773.Cert.DRank43S54_14_1_4
import JSP773.Cert.DRank43S55_14_1_4
import JSP773.Cert.DRank43S56_14_1_4
import JSP773.Cert.DRank43S57_14_1_4
import JSP773.Cert.DRank43S66_14_1_5
import JSP773.Cert.DRank43S67_14_1_5
import JSP773.Cert.DRank43S68_14_1_5

namespace JSP773.DFiniteSlope

theorem cell_48_14 : ShortNeed 48 14 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_14_2_7.witness
  · exact removeCount (A := 47) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_14 : ShortNeed 49 14 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_14_2_7.witness
  · exact removeCount (A := 48) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_14 : ShortNeed 50 14 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S50_14_2_7.witness
  · exact removeCount (A := 49) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_14 : ShortNeed 51 14 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_14 : ShortNeed 52 14 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_14 : ShortNeed 53 14 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S53_14_1_4.witness

theorem cell_54_14 : ShortNeed 54 14 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S54_14_1_4.witness

theorem cell_55_14 : ShortNeed 55 14 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S55_14_1_4.witness

theorem cell_56_14 : ShortNeed 56 14 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S56_14_1_4.witness

theorem cell_57_14 : ShortNeed 57 14 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_14_1_4.witness
  · exact removeCount (A := 56) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_14 : ShortNeed 58 14 := by
  refine replayCell (by decide) [(3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_14 : ShortNeed 59 14 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 58) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 58) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_60_14 : ShortNeed 60 14 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 59) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 59) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_14 : ShortNeed 61 14 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 60) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 60) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_14 : ShortNeed 62 14 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 61) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_14 : ShortNeed 63 14 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 62) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_14 : ShortNeed 64 14 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_14 : ShortNeed 65 14 := by
  refine replayCell (by decide) [(3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_14 : ShortNeed 66 14 := by
  refine replayCell (by decide) [(1,5), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_14_1_5.witness
  · exact removeCount (A := 65) (B := 13) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_14 : ShortNeed 67 14 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_14_1_5.witness

theorem cell_68_14 : ShortNeed 68 14 := by
  refine replayCell (by decide) [(1,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_14_1_5.witness


end JSP773.DFiniteSlope
