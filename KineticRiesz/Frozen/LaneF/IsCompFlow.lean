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
public import KineticRiesz.Frozen.LaneF.CompDens
public import KineticRiesz.Frozen.LaneF.CompField
public import KineticRiesz.Frozen.LaneF.GridWeight
public import KineticRiesz.Frozen.LaneF.SelfForce
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneF.IsCompFlow` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3986-4004)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF
open Classical in

/-- The comparison flows `Ψ_{i,t,u}` of eq:multi on `[0,T_*]` with the extended `S_i`, in the class in
which the source constructs them and proves uniqueness (l.3986-4004): two-time flows, the characteristic
ODE, and `C²`-bounded densities with supports in a fixed ball. -/
structure IsCompFlow {d n : ℕ} (s : ℝ) (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ)
    (ζ : Pos d → ℝ) (N : ℕ) (side : Fin n → Fin q → ℕ) (Tst : ℝ)
    (Ψ : Fin n → ℝ → ℝ → Phase d → Phase d) : Prop where
  flow_id : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, Ψ i t t = id
  flow_comp : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, ∀ w ∈ Icc (0 : ℝ) Tst,
    Ψ i u w ∘ Ψ i t u = Ψ i t w
  flow_continuous : ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst, Continuous (Ψ i t u)
  flow_ode : ∀ i z, ∀ t ∈ Icc (0 : ℝ) Tst, ∀ u ∈ Icc (0 : ℝ) Tst,
    HasDerivWithinAt (fun u' => Ψ i t u' z)
      ((Ψ i t u z).2, ζ (Ψ i t u z).1 • selfForce s q hq N (side i) (Ψ i t u z).1 +
        compField s f₀ (gridWeight N side) Ψ u (Ψ i t u z).1) (Icc 0 Tst) u
  regular : ∃ B R : ℝ, ∀ i, ∀ t ∈ Icc (0 : ℝ) Tst,
    ContDiff ℝ 2 (compDens f₀ Ψ i t) ∧
    (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k (compDens f₀ Ψ i t) z‖ ≤ B) ∧
    ∀ z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R

end KineticRiesz.LaneF
