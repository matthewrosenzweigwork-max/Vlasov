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

/-- `ρ_g ∈ L²(0,T; L^p(ℝ^d))` (eq:spatial). -/
@[expose] def SpatialL2Lp {d : ℕ} (T : ℝ) (g : ℝ → ProbabilityMeasure (Phase d)) (p : ℝ) :
    Prop :=
  ∃ r : ℝ → Pos d → ℝ, Measurable (Function.uncurry r) ∧ (∀ t x, 0 ≤ r t x) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (g t : Measure (Phase d)).map Prod.fst =
        volume.withDensity (fun x => ENNReal.ofReal (r t x))) ∧
    ∫⁻ t in Ioo 0 T, eLpNorm (r t) (ENNReal.ofReal p) volume ^ 2 < ⊤

end KineticRiesz
