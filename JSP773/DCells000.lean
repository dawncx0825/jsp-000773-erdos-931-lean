import JSP773.DShortReplay
import JSP773.Cert.DRank43S57_5_1_12
import JSP773.Cert.DRank43S57_5_1_13
import JSP773.Cert.DRank43S57_5_1_14
import JSP773.Cert.DRank43S58_5_1_12
import JSP773.Cert.DRank43S58_5_1_13
import JSP773.Cert.DRank43S58_5_1_14
import JSP773.Cert.DRank43S59_5_1_12
import JSP773.Cert.DRank43S59_5_1_13
import JSP773.Cert.DRank43S59_5_1_14
import JSP773.Cert.DRank43S61_5_1_12
import JSP773.Cert.DRank43S61_5_1_13
import JSP773.Cert.DRank43S61_5_1_14
import JSP773.Cert.DRank43S61_5_1_15
import JSP773.Cert.DRank43S62_5_1_13
import JSP773.Cert.DRank43S62_5_1_14
import JSP773.Cert.DRank43S62_5_1_15
import JSP773.Cert.DRank43S63_5_1_13
import JSP773.Cert.DRank43S63_5_1_14
import JSP773.Cert.DRank43S63_5_1_15
import JSP773.Cert.DRank43S64_5_1_13
import JSP773.Cert.DRank43S64_5_1_14
import JSP773.Cert.DRank43S64_5_1_15
import JSP773.Cert.DRank43S65_5_1_13
import JSP773.Cert.DRank43S65_5_1_14
import JSP773.Cert.DRank43S65_5_1_15
import JSP773.Cert.DRank43S65_5_1_16
import JSP773.Cert.DRank43S66_5_1_13
import JSP773.Cert.DRank43S66_5_1_14
import JSP773.Cert.DRank43S66_5_1_15
import JSP773.Cert.DRank43S66_5_1_16
import JSP773.Cert.DRank43S67_5_1_14
import JSP773.Cert.DRank43S67_5_1_15
import JSP773.Cert.DRank43S67_5_1_16

namespace JSP773.DFiniteSlope

theorem cell_57_5 : ShortNeed 57 5 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S57_5_1_12.witness
  · exact removeRank R43.S57_5_1_13.witness
  · exact removeRank R43.S57_5_1_14.witness

theorem cell_58_5 : ShortNeed 58 5 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S58_5_1_12.witness
  · exact removeRank R43.S58_5_1_13.witness
  · exact removeRank R43.S58_5_1_14.witness

theorem cell_59_5 : ShortNeed 59 5 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S59_5_1_12.witness
  · exact removeRank R43.S59_5_1_13.witness
  · exact removeRank R43.S59_5_1_14.witness

theorem cell_61_5 : ShortNeed 61 5 := by
  refine replayCell (by decide) [(1,12), (1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S61_5_1_12.witness
  · exact removeRank R43.S61_5_1_13.witness
  · exact removeRank R43.S61_5_1_14.witness
  · exact removeRank R43.S61_5_1_15.witness

theorem cell_62_5 : ShortNeed 62 5 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S62_5_1_13.witness
  · exact removeRank R43.S62_5_1_14.witness
  · exact removeRank R43.S62_5_1_15.witness

theorem cell_63_5 : ShortNeed 63 5 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S63_5_1_13.witness
  · exact removeRank R43.S63_5_1_14.witness
  · exact removeRank R43.S63_5_1_15.witness

theorem cell_64_5 : ShortNeed 64 5 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S64_5_1_13.witness
  · exact removeRank R43.S64_5_1_14.witness
  · exact removeRank R43.S64_5_1_15.witness

theorem cell_65_5 : ShortNeed 65 5 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S65_5_1_13.witness
  · exact removeRank R43.S65_5_1_14.witness
  · exact removeRank R43.S65_5_1_15.witness
  · exact removeRank R43.S65_5_1_16.witness

theorem cell_66_5 : ShortNeed 66 5 := by
  refine replayCell (by decide) [(1,13), (1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S66_5_1_13.witness
  · exact removeRank R43.S66_5_1_14.witness
  · exact removeRank R43.S66_5_1_15.witness
  · exact removeRank R43.S66_5_1_16.witness

theorem cell_67_5 : ShortNeed 67 5 := by
  refine replayCell (by decide) [(1,14), (1,15), (1,16)] (by decide +kernel) ?_
  intro q p h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact removeRank R43.S67_5_1_14.witness
  · exact removeRank R43.S67_5_1_15.witness
  · exact removeRank R43.S67_5_1_16.witness


end JSP773.DFiniteSlope
