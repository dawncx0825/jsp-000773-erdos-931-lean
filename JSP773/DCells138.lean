import JSP773.DShortReplay
import JSP773.Cert.DRank43S37_31_5_6
import JSP773.Cert.DRank43S38_31_4_5
import JSP773.Cert.DRank43S38_31_5_6
import JSP773.Cert.DRank43S39_31_4_5
import JSP773.Cert.DRank43S41_31_3_4
import JSP773.Cert.DRank43S42_31_3_4
import JSP773.Cert.DRank43S46_31_2_3
import JSP773.Cert.DRank43S47_31_2_3
import JSP773.Cert.DRank43S51_31_3_5
import JSP773.Cert.DRank43S52_31_3_5

namespace JSP773.DFiniteSlope

theorem cell_36_31 : ShortNeed 36 31 := by
  refine replayCell (by decide) [(6,7), (7,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 35) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_31 : ShortNeed 37 31 := by
  refine replayCell (by decide) [(5,6), (6,7), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_31_5_6.witness
  · exact removeCount (A := 36) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_31 : ShortNeed 38 31 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_31_4_5.witness
  · exact removeRank R43.S38_31_5_6.witness
  · exact removeCount (A := 37) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_31 : ShortNeed 39 31 := by
  refine replayCell (by decide) [(4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_31_4_5.witness
  · exact removeCount (A := 38) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_31 : ShortNeed 40 31 := by
  refine replayCell (by decide) [(7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_31 : ShortNeed 41 31 := by
  refine replayCell (by decide) [(3,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S41_31_3_4.witness

theorem cell_42_31 : ShortNeed 42 31 := by
  refine replayCell (by decide) [(3,4), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_31_3_4.witness
  · exact removeCount (A := 41) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_31 : ShortNeed 43 31 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 42) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_31 : ShortNeed 44 31 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_31 : ShortNeed 45 31 := by
  refine replayCell (by decide) [(7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_31 : ShortNeed 46 31 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S46_31_2_3.witness

theorem cell_47_31 : ShortNeed 47 31 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S47_31_2_3.witness

theorem cell_48_31 : ShortNeed 48 31 := by
  refine replayCell (by decide) [(7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_31 : ShortNeed 49 31 := by
  refine replayCell (by decide) [(5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_31 : ShortNeed 50 31 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_31 : ShortNeed 51 31 := by
  refine replayCell (by decide) [(3,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S51_31_3_5.witness

theorem cell_52_31 : ShortNeed 52 31 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S52_31_3_5.witness
  · exact removeCount (A := 51) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_31 : ShortNeed 53 31 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_31 : ShortNeed 54 31 := by
  refine replayCell (by decide) [(4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_55_31 : ShortNeed 55 31 := by
  refine replayCell (by decide) [(4,7), (5,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 54) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 54) (B := 30) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
