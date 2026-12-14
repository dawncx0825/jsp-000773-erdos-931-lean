import JSP773.DShortReplay
import JSP773.Cert.DRank43S68_5_1_14
import JSP773.Cert.DRank43S68_5_1_15
import JSP773.Cert.DRank43S68_5_1_16
import JSP773.Cert.DRank43S69_5_1_14
import JSP773.Cert.DRank43S69_5_1_15
import JSP773.Cert.DRank43S69_5_1_16
import JSP773.Cert.DRank43S69_5_1_17
import JSP773.Cert.DRank43S70_5_1_14
import JSP773.Cert.DRank43S70_5_1_15
import JSP773.Cert.DRank43S70_5_1_16
import JSP773.Cert.DRank43S70_5_1_17
import JSP773.Cert.DRank43S71_5_1_15
import JSP773.Cert.DRank43S71_5_1_16
import JSP773.Cert.DRank43S71_5_1_17
import JSP773.Cert.DRank43S72_5_1_15
import JSP773.Cert.DRank43S72_5_1_16
import JSP773.Cert.DRank43S72_5_1_17
import JSP773.Cert.DRank43S73_5_1_15
import JSP773.Cert.DRank43S73_5_1_16
import JSP773.Cert.DRank43S73_5_1_17
import JSP773.Cert.DRank43S74_5_1_16
import JSP773.Cert.DRank43S74_5_1_17
import JSP773.Cert.DRank43S74_5_1_18
import JSP773.Cert.DRank43S75_5_1_16
import JSP773.Cert.DRank43S75_5_1_17
import JSP773.Cert.DRank43S75_5_1_18
import JSP773.Cert.DRank43S76_5_1_16
import JSP773.Cert.DRank43S76_5_1_17
import JSP773.Cert.DRank43S76_5_1_18

namespace JSP773.DFiniteSlope

theorem cell_68_5 : ShortNeed 68 5 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S68_5_1_14.witness
  · exact removeRank R43.S68_5_1_15.witness
  · exact removeRank R43.S68_5_1_16.witness

theorem cell_69_5 : ShortNeed 69 5 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16), (1,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S69_5_1_14.witness
  · exact removeRank R43.S69_5_1_15.witness
  · exact removeRank R43.S69_5_1_16.witness
  · exact removeRank R43.S69_5_1_17.witness

theorem cell_70_5 : ShortNeed 70 5 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16), (1,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S70_5_1_14.witness
  · exact removeRank R43.S70_5_1_15.witness
  · exact removeRank R43.S70_5_1_16.witness
  · exact removeRank R43.S70_5_1_17.witness

theorem cell_71_5 : ShortNeed 71 5 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16), (1,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 70) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S71_5_1_15.witness
  · exact removeRank R43.S71_5_1_16.witness
  · exact removeRank R43.S71_5_1_17.witness

theorem cell_72_5 : ShortNeed 72 5 := by
  refine replayCell (by decide) [(1,15), (1,16), (1,17)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S72_5_1_15.witness
  · exact removeRank R43.S72_5_1_16.witness
  · exact removeRank R43.S72_5_1_17.witness

theorem cell_73_5 : ShortNeed 73 5 := by
  refine replayCell (by decide) [(1,15), (1,16), (1,17), (1,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S73_5_1_15.witness
  · exact removeRank R43.S73_5_1_16.witness
  · exact removeRank R43.S73_5_1_17.witness
  · exact removeCount (A := 72) (B := 4) 4 2 1 0 (by decide +kernel) (by decide +kernel)

theorem cell_74_5 : ShortNeed 74 5 := by
  refine replayCell (by decide) [(1,15), (1,16), (1,17), (1,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 73) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S74_5_1_16.witness
  · exact removeRank R43.S74_5_1_17.witness
  · exact removeRank R43.S74_5_1_18.witness

theorem cell_75_5 : ShortNeed 75 5 := by
  refine replayCell (by decide) [(1,15), (1,16), (1,17), (1,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 74) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S75_5_1_16.witness
  · exact removeRank R43.S75_5_1_17.witness
  · exact removeRank R43.S75_5_1_18.witness

theorem cell_76_5 : ShortNeed 76 5 := by
  refine replayCell (by decide) [(1,15), (1,16), (1,17), (1,18)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeCount (A := 75) (B := 4) 3 1 0 0 (by decide +kernel) (by decide +kernel)
  · exact removeRank R43.S76_5_1_16.witness
  · exact removeRank R43.S76_5_1_17.witness
  · exact removeRank R43.S76_5_1_18.witness


end JSP773.DFiniteSlope
