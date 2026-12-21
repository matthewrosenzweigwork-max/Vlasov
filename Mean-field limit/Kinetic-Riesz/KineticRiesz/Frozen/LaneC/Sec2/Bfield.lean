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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneC.Sec2.Lsharp
public import KineticRiesz.Frozen.LaneC.Sec2.FlowAt
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.Bfield` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.1856-1858)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.LaneC.Sec2
open KineticRiesz KineticRiesz.Exponents
variable {d : ℕ}
open Classical in

/-- `B_i^{ij}(w)` (eq:field, l.1856-1858), with sources restricted to `src` (all labels for the
lemma; `src` smaller for label deletion in prop:gradient). `z_k(w) = Z_{w,t}(z_k)`. -/
@[expose] noncomputable def Bfield (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (Z : Config d N) (i j : Fin N) (t w : ℝ) : Pos d :=
  ((N : ℝ) - 1)⁻¹ • ∑ k ∈ src.filter (fun k => k ≠ i ∧ k ≠ j),
    Lsharp K χ r₀ M N δ H α (f w) (flowAt Zf w t (Z i)) (flowAt Zf w t (Z k))

end KineticRiesz.LaneC.Sec2
