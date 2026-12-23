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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import KineticRiesz.Exponents.Defs
public import KineticRiesz.Frozen.LaneC.Sec2.Kr
public import KineticRiesz.Frozen.LaneC.Sec2.VelScore
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.pairG` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.1288-1291)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}

/-- `G_u` (eq:G, l.1288-1291): with the velocity cutoff if `cutoff` (first range), without it
otherwise (second range). `ℓ_u[b] = ℓ_u ψ(a_u/b)` and `σ_u[b] = (a_u + b)⁻¹` (eq:regscore). -/
@[expose] noncomputable def pairG (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r b lam : ℝ)
    (cutoff : Bool) (g a : Phase d → ℝ) (z₁ z₂ : Phase d) : ℝ :=
  inner ℝ (Kr K χ r (z₁.1 - z₂.1)) (ψ (a z₁ / b) • velScore g z₁) *
    (if cutoff then 1 - χ ((lam * (a z₁ + b)⁻¹)⁻¹ • (z₁.2 - z₂.2)) else 1)

end KineticRiesz.LaneC.Sec2
