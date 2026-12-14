import JSP773.DShortReplay
import JSP773.Cert.DRank43S65_9_1_8
import JSP773.Cert.DRank43S66_9_1_8
import JSP773.Cert.DRank43S67_9_1_8
import JSP773.Cert.DRank43S68_9_1_8
import JSP773.Cert.DRank43S69_9_1_8
import JSP773.Cert.DRank43S70_9_1_8
import JSP773.Cert.DRank43S71_9_1_8
import JSP773.Cert.DRank43S72_9_1_8
import JSP773.Cert.DRank43S73_9_1_8
import JSP773.Cert.DRank43S73_9_1_9
import JSP773.Cert.DRank43S74_9_1_9
import JSP773.Cert.DRank43S75_9_1_9
import JSP773.Cert.DRank43S76_9_1_9
import JSP773.Cert.DRank43S77_9_1_9
import JSP773.Cert.DRank43S78_9_1_9
import JSP773.Cert.DRank43S79_9_1_9
import JSP773.Cert.DRank43S80_9_1_9
import JSP773.Cert.DRank43S81_9_1_9
import JSP773.Cert.DRank43S81_9_1_10
import JSP773.Cert.DRank43S82_9_1_9
import JSP773.Cert.DRank43S82_9_1_10
import JSP773.Cert.DRank43S83_9_1_10
import JSP773.Cert.DRank43S84_9_1_10
import JSP773.Cert.DRank43S85_9_1_10
import JSP773.Cert.DRank43S86_9_1_10

namespace JSP773.DFiniteSlope

theorem cell_65_9 : ShortNeed 65 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S65_9_1_8.witness

theorem cell_66_9 : ShortNeed 66 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S66_9_1_8.witness

theorem cell_67_9 : ShortNeed 67 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S67_9_1_8.witness

theorem cell_68_9 : ShortNeed 68 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S68_9_1_8.witness

theorem cell_69_9 : ShortNeed 69 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S69_9_1_8.witness

theorem cell_70_9 : ShortNeed 70 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S70_9_1_8.witness

theorem cell_71_9 : ShortNeed 71 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S71_9_1_8.witness

theorem cell_72_9 : ShortNeed 72 9 := by
  refine replayCell (by decide) [(1,8)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S72_9_1_8.witness

theorem cell_73_9 : ShortNeed 73 9 := by
  refine replayCell (by decide) [(1,8), (1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_9_1_8.witness
  · exact removeRank R43.S73_9_1_9.witness

theorem cell_74_9 : ShortNeed 74 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S74_9_1_9.witness

theorem cell_75_9 : ShortNeed 75 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S75_9_1_9.witness

theorem cell_76_9 : ShortNeed 76 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S76_9_1_9.witness

theorem cell_77_9 : ShortNeed 77 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S77_9_1_9.witness

theorem cell_78_9 : ShortNeed 78 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S78_9_1_9.witness

theorem cell_79_9 : ShortNeed 79 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S79_9_1_9.witness

theorem cell_80_9 : ShortNeed 80 9 := by
  refine replayCell (by decide) [(1,9)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S80_9_1_9.witness

theorem cell_81_9 : ShortNeed 81 9 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S81_9_1_9.witness
  · exact removeRank R43.S81_9_1_10.witness

theorem cell_82_9 : ShortNeed 82 9 := by
  refine replayCell (by decide) [(1,9), (1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S82_9_1_9.witness
  · exact removeRank R43.S82_9_1_10.witness

theorem cell_83_9 : ShortNeed 83 9 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S83_9_1_10.witness

theorem cell_84_9 : ShortNeed 84 9 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S84_9_1_10.witness

theorem cell_85_9 : ShortNeed 85 9 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S85_9_1_10.witness

theorem cell_86_9 : ShortNeed 86 9 := by
  refine replayCell (by decide) [(1,10)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩
  · exact removeRank R43.S86_9_1_10.witness


end JSP773.DFiniteSlope
