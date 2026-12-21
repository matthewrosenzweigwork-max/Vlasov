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
public import KineticRiesz.Frozen.LaneF.CenteredKernel
public import KineticRiesz.Frozen.LaneF.CutScore
public import KineticRiesz.Frozen.LaneF.DyadicPiece
public import KineticRiesz.Frozen.Shared.Phase

/-!
# Frozen definition `KineticRiesz.LaneF.pairKernel` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF
open Classical in

/-- `H_{ij,b}(z,z') = A_i(z)·k_{ij,b}(z,z') + A_j(z')·k_{ji,b}(z',z)` at time `t` (eq:pair). -/
@[expose] noncomputable def pairKernel {d q n : ℕ} (s : ℝ) (hq : 2 * q ≤ d) (f₀ h : Phase d → ℝ)
    (χ : ℝ → ℝ) (H : ℝ) (φ : ℝ → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) (b : ℝ) (i j : Fin n) (t : ℝ) (z z' : Phase d) : ℝ :=
  cutScore f₀ h χ H Ψ i t z (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) j t z z') +
    cutScore f₀ h χ H Ψ j t z' (centeredKernel f₀ N side Ψ (dyadicPiece s q hq φ b) i t z' z)

end KineticRiesz.LaneF
