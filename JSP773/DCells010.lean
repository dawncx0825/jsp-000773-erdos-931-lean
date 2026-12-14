import JSP773.DShortReplay
import JSP773.Cert.DRank43S71_6_1_12
import JSP773.Cert.DRank43S71_6_1_13
import JSP773.Cert.DRank43S71_6_1_14
import JSP773.Cert.DRank43S72_6_1_12
import JSP773.Cert.DRank43S72_6_1_13
import JSP773.Cert.DRank43S72_6_1_14
import JSP773.Cert.DRank43S73_6_1_13
import JSP773.Cert.DRank43S73_6_1_14
import JSP773.Cert.DRank43S74_6_1_13
import JSP773.Cert.DRank43S74_6_1_14
import JSP773.Cert.DRank43S75_6_1_13
import JSP773.Cert.DRank43S75_6_1_14
import JSP773.Cert.DRank43S76_6_1_13
import JSP773.Cert.DRank43S76_6_1_14
import JSP773.Cert.DRank43S77_6_1_14
import JSP773.Cert.DRank43S78_6_1_14
import JSP773.Cert.DRank43S79_6_1_14

namespace JSP773.DFiniteSlope

theorem cell_71_6 : ShortNeed 71 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14), (2,25), (2,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S71_6_1_12.witness
  · exact removeRank R43.S71_6_1_13.witness
  · exact removeRank R43.S71_6_1_14.witness
  · exact removeCount (A := 70) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 70) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_72_6 : ShortNeed 72 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14), (2,25), (2,27)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S72_6_1_12.witness
  · exact removeRank R43.S72_6_1_13.witness
  · exact removeRank R43.S72_6_1_14.witness
  · exact removeCount (A := 71) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 71) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_73_6 : ShortNeed 73 6 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14), (2,25), (2,27), (2,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 72) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S73_6_1_13.witness
  · exact removeRank R43.S73_6_1_14.witness
  · exact removeCount (A := 72) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 72) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 72) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_6 : ShortNeed 74 6 := by
  refine replayCell (by decide) [(1,13), (1,14), (2,25), (2,27), (2,29)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S74_6_1_13.witness
  · exact removeRank R43.S74_6_1_14.witness
  · exact removeCount (A := 73) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 73) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 73) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_75_6 : ShortNeed 75 6 := by
  refine replayCell (by decide) [(1,13), (1,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S75_6_1_13.witness
  · exact removeRank R43.S75_6_1_14.witness

theorem cell_76_6 : ShortNeed 76 6 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S76_6_1_13.witness
  · exact removeRank R43.S76_6_1_14.witness
  · exact removeCount (A := 75) (B := 5) 4 2 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_6 : ShortNeed 77 6 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S77_6_1_14.witness
  · exact removeCount (A := 76) (B := 5) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_6 : ShortNeed 78 6 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S78_6_1_14.witness
  · exact removeCount (A := 77) (B := 5) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_6 : ShortNeed 79 6 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 5) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S79_6_1_14.witness
  · exact removeCount (A := 78) (B := 5) 4 2 1 0 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
