import JSP773.Interface

/-!
# The glue layer: definitions

Everything the glue needs (`K`, `numPoly`, `blk`, `badSet`, `ParamSet`, `PolyFinite`, `cx`,
`IsRealPoly`, `xorZeros`, `OnePoleData`, `TwoPoleData`, `CoreExclusion`, `GlueStatement`) is
already fixed in `JSP773.Matching`, `JSP773.Param`, `JSP773.PolyReduction` and
`JSP773.Interface`. This file only re-exports them, so that the glue and the exclusion half
share one copy of each definition.
-/
