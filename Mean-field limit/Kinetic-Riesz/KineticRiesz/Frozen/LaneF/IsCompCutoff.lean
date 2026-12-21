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
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.LaneF.PlaneRadius
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.planeRotation

/-!
# Frozen definition `KineticRiesz.LaneF.IsCompCutoff` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3974-3977)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF
open Classical in

/-- The extension cutoff of l.3974-3977 on `[0,T_*]`: smooth, rotation invariant, compactly supported,
zero near the axes, and equal to one on a compact neighbourhood of the spatial supports of the limiting
characteristics from the initial support. -/
@[expose] def IsCompCutoff {d : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (Tst : ℝ)
    (ζ : Pos d → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ ∧ (∀ α x, ζ (planeRotation q hq α x) = ζ x) ∧
    HasCompactSupport ζ ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x, (∃ j, planeRadius q hq j x < δ) → ζ x = 0) ∧
    ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ Tst Φ ∧
      ∃ K : Set (Pos d), IsCompact K ∧
        (∀ t ∈ Icc (0 : ℝ) Tst, ∀ z ∈ tsupport f₀, (Φ t z).1 ∈ interior K) ∧ ∀ x ∈ K, ζ x = 1

end KineticRiesz.LaneF
