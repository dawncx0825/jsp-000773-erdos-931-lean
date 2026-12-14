import JSP773.Glue.Normalize
import JSP773.Glue.Step1
import JSP773.Glue.Step2
import JSP773.Glue.Step3
import JSP773.Glue.Step4

/-! # `glue : GlueStatement` -/

namespace JSP773

open JSP773.Glue

theorem glue : GlueStatement := by
  intro hcore k ℓ hℓ hk a m pf pg hf hg hbad
  by_contra hinf
  obtain ⟨C₀⟩ := exists_curve hℓ hk hf hg hbad hinf
  obtain ⟨N₀, -, -⟩ := C₀.normal'
  obtain ⟨C₁, hgen₁⟩ := exists_curve_gen hℓ N₀
  obtain ⟨N₁, hgen, -⟩ := C₁.normal'
  obtain ⟨C₂, hrat₂⟩ := exists_curve_rat hℓ N₁ (hgen hgen₁)
  obtain ⟨N₂, -, hrat⟩ := C₂.normal'
  exact classify hℓ hk (hcore k ℓ hℓ hk) N₂ (hrat hrat₂)

end JSP773
