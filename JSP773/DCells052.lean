import JSP773.DShortReplay
import JSP773.Cert.DRank43S40_12_2_7
import JSP773.Cert.DRank43S41_12_2_7
import JSP773.Cert.DRank43S42_12_2_7
import JSP773.Cert.DRank43S43_12_2_7
import JSP773.Cert.DRank43S45_12_1_4
import JSP773.Cert.DRank43S46_12_1_4
import JSP773.Cert.DRank43S47_12_1_4
import JSP773.Cert.DRank43S48_12_1_4
import JSP773.Cert.DRank43S49_12_1_4

namespace JSP773.DFiniteSlope

theorem cell_40_12 : ShortNeed 40 12 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_12_2_7.witness
  · exact removeCount (A := 39) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_12 : ShortNeed 41 12 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_12_2_7.witness
  · exact removeCount (A := 40) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 40) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_12 : ShortNeed 42 12 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_12_2_7.witness
  · exact removeCount (A := 41) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 41) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_12 : ShortNeed 43 12 := by
  refine replayCell (by decide) [(2,7), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_12_2_7.witness
  · exact removeCount (A := 42) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 42) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_12 : ShortNeed 44 12 := by
  refine replayCell (by decide) [(3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_12 : ShortNeed 45 12 := by
  refine replayCell (by decide) [(1,4), (3,11), (4,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_12_1_4.witness
  · exact removeCount (A := 44) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_12 : ShortNeed 46 12 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S46_12_1_4.witness

theorem cell_47_12 : ShortNeed 47 12 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S47_12_1_4.witness

theorem cell_48_12 : ShortNeed 48 12 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_12_1_4.witness
  · exact removeCount (A := 47) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_12 : ShortNeed 49 12 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S49_12_1_4.witness
  · exact removeCount (A := 48) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_50_12 : ShortNeed 50 12 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 49) (B := 11) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 49) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_51_12 : ShortNeed 51 12 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 50) (B := 11) 3 1 0 1 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 50) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_12 : ShortNeed 52 12 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 51) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_12 : ShortNeed 53 12 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 52) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_54_12 : ShortNeed 54 12 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 53) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 53) (B := 11) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
