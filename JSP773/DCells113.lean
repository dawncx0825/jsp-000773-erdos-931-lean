import JSP773.DShortReplay
import JSP773.Cert.DRank43S58_24_2_5
import JSP773.Cert.DRank43S59_24_2_5
import JSP773.Cert.DRank43S60_24_2_5
import JSP773.Cert.DRank43S61_24_2_5
import JSP773.Cert.DRank43S70_24_1_3
import JSP773.Cert.DRank43S71_24_1_3
import JSP773.Cert.DRank43S72_24_1_3
import JSP773.Cert.DRank43S73_24_1_3
import JSP773.Cert.DRank43S81_24_2_7
import JSP773.Cert.DRank43S82_24_2_7
import JSP773.Cert.DRank43S83_24_2_7

namespace JSP773.DFiniteSlope

theorem cell_58_24 : ShortNeed 58 24 := by
  refine replayCell (by decide) [(2,5), (5,12)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_24_2_5.witness
  · exact removeCount (A := 57) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_59_24 : ShortNeed 59 24 := by
  refine replayCell (by decide) [(2,5)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S59_24_2_5.witness

theorem cell_60_24 : ShortNeed 60 24 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S60_24_2_5.witness
  · exact removeCount (A := 59) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_61_24 : ShortNeed 61 24 := by
  refine replayCell (by decide) [(2,5), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_24_2_5.witness
  · exact removeCount (A := 60) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_62_24 : ShortNeed 62 24 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 61) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 61) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_63_24 : ShortNeed 63 24 := by
  refine replayCell (by decide) [(3,8), (5,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 62) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 62) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_64_24 : ShortNeed 64 24 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 63) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 63) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_65_24 : ShortNeed 65 24 := by
  refine replayCell (by decide) [(3,8), (4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 64) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 64) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_66_24 : ShortNeed 66 24 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 65) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_67_24 : ShortNeed 67 24 := by
  refine replayCell (by decide) [(4,11)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 66) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_70_24 : ShortNeed 70 24 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_24_1_3.witness

theorem cell_71_24 : ShortNeed 71 24 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_24_1_3.witness

theorem cell_72_24 : ShortNeed 72 24 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_24_1_3.witness

theorem cell_73_24 : ShortNeed 73 24 := by
  refine replayCell (by decide) [(1,3)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S73_24_1_3.witness

theorem cell_75_24 : ShortNeed 75 24 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_76_24 : ShortNeed 76 24 := by
  refine replayCell (by decide) [(4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_77_24 : ShortNeed 77 24 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 76) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 76) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_78_24 : ShortNeed 78 24 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 77) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 77) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_79_24 : ShortNeed 79 24 := by
  refine replayCell (by decide) [(3,10), (4,13)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 78) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeCount (A := 78) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_80_24 : ShortNeed 80 24 := by
  refine replayCell (by decide) [(3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 79) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_81_24 : ShortNeed 81 24 := by
  refine replayCell (by decide) [(2,7), (3,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S81_24_2_7.witness
  · exact removeCount (A := 80) (B := 23) 3 1 0 0 (by decide +kernel) (by decide +kernel)

theorem cell_82_24 : ShortNeed 82 24 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S82_24_2_7.witness

theorem cell_83_24 : ShortNeed 83 24 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_24_2_7.witness

theorem cell_84_24 : ShortNeed 84 24 := by
  refine replayCell (by decide) [(2,7)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeCount (A := 83) (B := 23) 3 1 0 1 (by decide +kernel) (by decide +kernel)


end JSP773.DFiniteSlope
