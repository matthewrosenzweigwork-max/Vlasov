module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory

/-- Position space `ℝ^d` (R-1). -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)

end KineticRiesz
