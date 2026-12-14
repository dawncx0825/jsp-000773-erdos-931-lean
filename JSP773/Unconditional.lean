import JSP773.CurveImports

/-! Unconditional instances of OpenAI's curve machinery, assembled exactly as in
`ExceptionOfHeightBounds.lean` of openai/math (Apache-2.0). -/

namespace JSP773
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.Four

theorem triple_uncond : Triple :=
  triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl))

theorem sufficiency_uncond : Sufficiency := by
  have := functionFieldTheory
  have := heightMachine
  exact suff triple_uncond

end JSP773
