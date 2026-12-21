module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory

/-- `eq:potential` (L88-89): `K_s(x) = x / |x|^{s+2}`. Value at `0` is `0`, watch W-1. -/
@[expose] noncomputable def rieszForce {d : ℕ} (s : ℝ) (x : Pos d) : Pos d :=
  (‖x‖ ^ (s + 2))⁻¹ • x

end KineticRiesz
