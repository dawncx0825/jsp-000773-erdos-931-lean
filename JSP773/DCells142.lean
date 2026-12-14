import JSP773.DShortReplay
import JSP773.Cert.DRank43S42_33_4_5
import JSP773.Cert.DRank43S43_33_3_4
import JSP773.Cert.DRank43S45_33_3_4
import JSP773.Cert.DRank43S40_34_5_6
import JSP773.Cert.DRank43S43_34_4_5

namespace JSP773.DFiniteSlope

theorem cell_42_33 : ShortNeed 42 33 := by
  refine replayCell (by decide) [(4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S42_33_4_5.witness
  · exact removeCount (A := 41) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_33 : ShortNeed 43 33 := by
  refine replayCell (by decide) [(3,4), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_33_3_4.witness
  · exact removeCount (A := 42) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_33 : ShortNeed 45 33 := by
  refine replayCell (by decide) [(3,4), (5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_33_3_4.witness
  · exact removeCount (A := 44) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_33 : ShortNeed 46 33 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_33 : ShortNeed 47 33 := by
  refine replayCell (by decide) [(5,7), (7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_33 : ShortNeed 48 33 := by
  refine replayCell (by decide) [(7,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_52_33 : ShortNeed 52 33 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 51) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_53_33 : ShortNeed 53 33 := by
  refine replayCell (by decide) [(5,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 52) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_57_33 : ShortNeed 57 33 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 56) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_58_33 : ShortNeed 58 33 := by
  refine replayCell (by decide) [(4,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 57) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_33 : ShortNeed 75 33 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_33 : ShortNeed 76 33 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_33 : ShortNeed 77 33 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_33 : ShortNeed 78 33 := by
  refine replayCell (by decide) [(3,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 32) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_34 : ShortNeed 37 34 := by
  refine replayCell (by decide) [(9,10), (10,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 36) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_34 : ShortNeed 38 34 := by
  refine replayCell (by decide) [(7,8), (8,9), (9,10), (10,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 37) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 37) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_34 : ShortNeed 39 34 := by
  refine replayCell (by decide) [(6,7), (7,8), (8,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 38) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 38) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_34 : ShortNeed 40 34 := by
  refine replayCell (by decide) [(5,6), (6,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S40_34_5_6.witness
  · exact removeCount (A := 39) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_43_34 : ShortNeed 43 34 := by
  refine replayCell (by decide) [(4,5), (7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S43_34_4_5.witness
  · exact removeCount (A := 42) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_44_34 : ShortNeed 44 34 := by
  refine replayCell (by decide) [(7,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 43) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_34 : ShortNeed 47 34 := by
  refine replayCell (by decide) [(5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_34 : ShortNeed 48 34 := by
  refine replayCell (by decide) [(5,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 33) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
