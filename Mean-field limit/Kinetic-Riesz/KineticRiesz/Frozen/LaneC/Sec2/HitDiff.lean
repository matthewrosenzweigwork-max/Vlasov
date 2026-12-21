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
public import KineticRiesz.Frozen.LaneC.Sec2.HitKind
public import KineticRiesz.Frozen.LaneC.Sec2.Xhat
public import KineticRiesz.Frozen.LaneC.Sec2.Xtilde
public import KineticRiesz.Frozen.LaneC.Sec2.FlowAt
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.LaneC.Sec2.hitDiff` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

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

/-- The position difference `Y_{ij}(u)`, `Ỹ_{ij}(u)` or `Ŷ_{ij}(u)` of the given kind. -/
@[expose] noncomputable def hitDiff (K : Pos d → Pos d) (χ : Pos d → ℝ) (r₀ M δ H α : ℝ)
    (f : ℝ → Phase d → ℝ) {T : ℝ≥0} (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d)
    {N : ℕ} (src : Finset (Fin N)) (kind : HitKind) (Z : Config d N) (i j : Fin N) (t u : ℝ) :
    Pos d :=
  match kind with
  | Sum.inl _ => (flowAt Zf u t (Z i)).1 - (flowAt Zf u t (Z j)).1
  | Sum.inr (Sum.inl ζ) => Xtilde K χ r₀ M δ H α f Zf src Z i j ζ t u -
      Xtilde K χ r₀ M δ H α f Zf src Z j i ζ t u
  | Sum.inr (Sum.inr _) => Xhat K χ r₀ M δ H α f Zf src Z i j t u -
      Xhat K χ r₀ M δ H α f Zf src Z j i t u

end KineticRiesz.LaneC.Sec2
