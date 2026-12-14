import JSP773.DShortReplay
import JSP773.Cert.DRank43S34_11_1_3
import JSP773.Cert.DRank43S36_11_2_7
import JSP773.Cert.DRank43S37_11_2_7
import JSP773.Cert.DRank43S38_11_2_7
import JSP773.Cert.DRank43S39_11_2_7
import JSP773.Cert.DRank43S41_11_1_4
import JSP773.Cert.DRank43S42_11_1_4
import JSP773.Cert.DRank43S43_11_1_4
import JSP773.Cert.DRank43S44_11_1_4
import JSP773.Cert.DRank43S45_11_1_4

namespace JSP773.DFiniteSlope

theorem cell_34_11 : ShortNeed 34 11 := by
  refine replayCell (by decide) [(1,3), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S34_11_1_3.witness
  · exact removeCount (A := 33) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 33) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_35_11 : ShortNeed 35 11 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 34) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 34) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_36_11 : ShortNeed 36 11 := by
  refine replayCell (by decide) [(2,7), (3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S36_11_2_7.witness
  · exact removeCount (A := 35) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 35) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_37_11 : ShortNeed 37 11 := by
  refine replayCell (by decide) [(2,7), (3,10), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S37_11_2_7.witness
  · exact removeCount (A := 36) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 36) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_38_11 : ShortNeed 38 11 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S38_11_2_7.witness
  · exact removeCount (A := 37) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_39_11 : ShortNeed 39 11 := by
  refine replayCell (by decide) [(2,7), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S39_11_2_7.witness
  · exact removeCount (A := 38) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_40_11 : ShortNeed 40 11 := by
  refine replayCell (by decide) [(3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 39) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_41_11 : ShortNeed 41 11 := by
  refine replayCell (by decide) [(1,4), (3,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S41_11_1_4.witness
  · exact removeCount (A := 40) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_42_11 : ShortNeed 42 11 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S42_11_1_4.witness

theorem cell_43_11 : ShortNeed 43 11 := by
  refine replayCell (by decide) [(1,4)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S43_11_1_4.witness

theorem cell_44_11 : ShortNeed 44 11 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S44_11_1_4.witness
  · exact removeCount (A := 43) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_45_11 : ShortNeed 45 11 := by
  refine replayCell (by decide) [(1,4), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S45_11_1_4.witness
  · exact removeCount (A := 44) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_46_11 : ShortNeed 46 11 := by
  refine replayCell (by decide) [(2,9), (3,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 45) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 45) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_47_11 : ShortNeed 47 11 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 46) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 46) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_48_11 : ShortNeed 48 11 := by
  refine replayCell (by decide) [(2,9), (3,13), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 47) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 47) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_49_11 : ShortNeed 49 11 := by
  refine replayCell (by decide) [(2,9), (3,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 48) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 48) (B := 10) 3 1 0 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
