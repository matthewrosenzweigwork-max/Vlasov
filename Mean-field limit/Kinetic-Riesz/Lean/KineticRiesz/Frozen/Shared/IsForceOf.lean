module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- `G` is a Lebesgue representative of `K * ρ_g` for a.e. `t ∈ (0,T)`. -/
@[expose] def IsForceOf {d : ℕ} (K : Pos d → Pos d) (T : ℝ)
    (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume : Measure (Pos d)),
    Integrable (fun y => K (x - y)) ((g t : Measure (Phase d)).map Prod.fst) ∧
    G t x = ∫ y, K (x - y) ∂((g t : Measure (Phase d)).map Prod.fst)

end KineticRiesz
