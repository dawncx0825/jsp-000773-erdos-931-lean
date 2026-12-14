import JSP773.DShortReplay
import JSP773.Cert.DRank43S31_21_2_3
import JSP773.Cert.DRank43S32_21_2_3
import JSP773.Cert.DRank43S34_21_3_5
import JSP773.Cert.DRank43S35_21_3_5
import JSP773.Cert.DRank43S36_21_3_5
import JSP773.Cert.DRank43S36_21_4_7
import JSP773.Cert.DRank43S41_21_1_2
import JSP773.Cert.DRank43S42_21_1_2
import JSP773.Cert.DRank43S43_21_1_2
import JSP773.Cert.DRank43S47_21_3_7
import JSP773.Cert.DRank43S48_21_3_7

namespace JSP773.DFiniteSlope

theorem cell_31_21 : ShortNeed 31 21 := by
  refine replayCell (by decide) [(2,3), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S31_21_2_3.witness
  · exact removeCount (A := 30) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_32_21 : ShortNeed 32 21 := by
  refine replayCell (by decide) [(2,3), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S32_21_2_3.witness
  · exact removeCount (A := 31) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_33_21 : ShortNeed 33 21 := by
  refine replayCell (by decide) [(5,8), (7,11), (8,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 32) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 32) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_34_21 : ShortNeed 34 21 := by
  refine replayCell (by decide) [(3,5), (5,8), (7,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_21_3_5.witness
  · exact removeCount (A := 33) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_21 : ShortNeed 35 21 := by
  refine replayCell (by decide) [(3,5), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S35_21_3_5.witness
  · exact removeCount (A := 34) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_21 : ShortNeed 36 21 := by
  refine replayCell (by decide) [(3,5), (4,7), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_21_3_5.witness
  · exact removeRank R43.S36_21_4_7.witness
  · exact removeCount (A := 35) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_21 : ShortNeed 37 21 := by
  refine replayCell (by decide) [(4,7), (5,9), (6,11), (7,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_21 : ShortNeed 38 21 := by
  refine replayCell (by decide) [(5,9), (6,11), (7,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_21 : ShortNeed 39 21 := by
  refine replayCell (by decide) [(6,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_21 : ShortNeed 41 21 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S41_21_1_2.witness

theorem cell_42_21 : ShortNeed 42 21 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S42_21_1_2.witness

theorem cell_43_21 : ShortNeed 43 21 := by
  refine replayCell (by decide) [(1,2)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S43_21_1_2.witness

theorem cell_44_21 : ShortNeed 44 21 := by
  refine replayCell (by decide) [(6,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_21 : ShortNeed 45 21 := by
  refine replayCell (by decide) [(5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 44) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_21 : ShortNeed 46 21 := by
  refine replayCell (by decide) [(4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_21 : ShortNeed 47 21 := by
  refine replayCell (by decide) [(3,7), (4,9), (5,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S47_21_3_7.witness
  · exact removeCount (A := 46) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_21 : ShortNeed 48 21 := by
  refine replayCell (by decide) [(3,7), (4,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S48_21_3_7.witness
  · exact removeCount (A := 47) (B := 20) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
