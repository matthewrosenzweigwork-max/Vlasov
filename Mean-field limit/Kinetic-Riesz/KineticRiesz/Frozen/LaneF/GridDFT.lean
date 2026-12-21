module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.LaneF.GridIdx
public import KineticRiesz.Frozen.LaneF.GridAngle
public import KineticRiesz.Frozen.LaneF.ShortRep
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneF.gridDFT` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Fourier coefficient for the normalized counting measure on a grid. -/
@[expose] noncomputable def gridDFT {d q : ℕ} {side : Fin q → ℕ} (y : GridIdx side → Pos d)
    (k : GridIdx side) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun c => (1 / (Fintype.card (GridIdx side) : ℂ)) *
    ∑ α, ((y α).ofLp c : ℂ) *
      Complex.exp (-Complex.I * ∑ ℓ, ((shortRep (k ℓ) : ℝ) * gridAngle α ℓ : ℝ)))

end KineticRiesz.LaneF
