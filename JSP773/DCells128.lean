import JSP773.DShortReplay
import JSP773.Cert.DRank43S33_28_5_6
import JSP773.Cert.DRank43S34_28_4_5
import JSP773.Cert.DRank43S34_28_5_6
import JSP773.Cert.DRank43S35_28_4_5
import JSP773.Cert.DRank43S36_28_4_5
import JSP773.Cert.DRank43S37_28_3_4
import JSP773.Cert.DRank43S38_28_3_4
import JSP773.Cert.DRank43S41_28_2_3
import JSP773.Cert.DRank43S42_28_2_3
import JSP773.Cert.DRank43S43_28_2_3

namespace JSP773.DFiniteSlope

theorem cell_33_28 : ShortNeed 33 28 := by
  refine replayCell (by decide) [(5,6), (6,7), (7,8), (11,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S33_28_5_6.witness
  · exact removeCount (A := 32) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_28 : ShortNeed 34 28 := by
  refine replayCell (by decide) [(4,5), (5,6), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_28_4_5.witness
  · exact removeRank R43.S34_28_5_6.witness
  · exact removeCount (A := 33) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_28 : ShortNeed 35 28 := by
  refine replayCell (by decide) [(4,5), (7,9), (9,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_28_4_5.witness
  · exact removeCount (A := 34) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_28 : ShortNeed 36 28 := by
  refine replayCell (by decide) [(4,5), (7,9), (10,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_28_4_5.witness
  · exact removeCount (A := 35) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_28 : ShortNeed 37 28 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_28_3_4.witness
  · exact removeCount (A := 36) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_28 : ShortNeed 38 28 := by
  refine replayCell (by decide) [(3,4), (5,7), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_28_3_4.witness
  · exact removeCount (A := 37) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_28 : ShortNeed 39 28 := by
  refine replayCell (by decide) [(5,7), (7,10), (8,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_28 : ShortNeed 40 28 := by
  refine replayCell (by decide) [(5,7), (7,10), (9,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 39) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_28 : ShortNeed 41 28 := by
  refine replayCell (by decide) [(2,3), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_28_2_3.witness
  · exact removeCount (A := 40) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_28 : ShortNeed 42 28 := by
  refine replayCell (by decide) [(2,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S42_28_2_3.witness

theorem cell_43_28 : ShortNeed 43 28 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_28_2_3.witness
  · exact removeCount (A := 42) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_28 : ShortNeed 44 28 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 43) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_28 : ShortNeed 45 28 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 44) (B := 27) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
