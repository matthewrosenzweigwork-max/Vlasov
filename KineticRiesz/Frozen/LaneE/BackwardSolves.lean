module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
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
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.LaneE.ClampSub
public import KineticRiesz.Frozen.LaneE.ClampT
public import KineticRiesz.Frozen.LaneE.LinSource
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.Fluct.BackwardSolves` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- Duhamel characterization (A9) of `a ↦ U_{a,t} g` on `[0,t]`, for a solution `f` and its two-time
flow `Zf` (`Zf b a z = Z_{b,a}(z)`) on `[0,T]`. -/
def Fluct.BackwardSolves {d : ℕ} (K : Pos d → Pos d) (T : ℝ≥0) (f : Icc (0 : ℝ) T → Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : Icc (0 : ℝ) T)
    (g : Phase d → ℝ) (G : Icc (0 : ℝ) t → Phase d → ℝ) : Prop :=
  (∀ a, ContDiff ℝ 1 (G a)) ∧
  (∃ C : ℝ, ∀ a z, |G a z| ≤ C ∧ ‖fderiv ℝ (G a) z‖ ≤ C) ∧
  Measurable (Function.uncurry G) ∧
  ∀ (a : Icc (0 : ℝ) t) (z : Phase d),
    (∀ b ∈ Icc (a : ℝ) t, Integrable (fun z' =>
      fderiv ℝ (f (clampT T b)) z'
          (0, K (z'.1 - (Zf (clampT T b) (clampT T a) z).1)) *
        G (clampSub t b) z')) ∧
    IntervalIntegrable (fun b => linSource K (f (clampT T b)) (G (clampSub t b))
      (Zf (clampT T b) (clampT T a) z)) volume a t ∧
    G a z = g (Zf t (clampT T a) z) +
      ∫ b in (a : ℝ)..t, linSource K (f (clampT T b)) (G (clampSub t b))
        (Zf (clampT T b) (clampT T a) z)

end KineticRiesz
