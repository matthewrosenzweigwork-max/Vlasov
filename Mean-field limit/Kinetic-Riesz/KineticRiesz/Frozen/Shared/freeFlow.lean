module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Phase

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory

/-- Free flow `(x, v) ↦ (x + t v, v)`. -/
@[expose] def freeFlow {d : ℕ} (t : ℝ) (z : Phase d) : Phase d := (z.1 + t • z.2, z.2)

end KineticRiesz
