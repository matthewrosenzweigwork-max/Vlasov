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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.newtonField

/-!
# Frozen definition `KineticRiesz.IsBackwardWeakSol` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- [BDJ26, Def. A.1(i)], `α = 0`: given `T` and `ΦT ∈ L^∞(D^N)`, `Φ` is a global bounded weak
solution on `(-∞,T]` of the backward Liouville equation (A.1) with the `1/(N-1)` normalization and
final data `ΦT`: `Φ ∈ L^∞((-∞,T] × D^N) ∩ C_{w*}(-∞,T; L^∞(D^N))`,
`‖Φ‖_{L^∞((-∞,T]×D^N)} ≤ ‖ΦT‖_{L^∞(D^N)}`, and (A.1) holds in the distributional sense against every
`G ∈ C_c^∞((-∞,T] × D^N)`. Scalar field `𝕜 = ℝ` (BDJ) or `ℂ` (DJ26b B.1(iv)).
`K ∈ L¹_loc` is BDJ's standing assumption; here it is a proved fact (node `kernel_locallyIntegrable`),
not part of the predicate. -/
def IsBackwardWeakSol {d N : ℕ} {𝕜 : Type*} [RCLike 𝕜] (K : Pos d → Pos d) (T : ℝ)
    (ΦT : Config d N → 𝕜) (Φ : ℝ → Config d N → 𝕜) : Prop :=
  (AEStronglyMeasurable ΦT volume ∧ eLpNorm ΦT ∞ volume < ∞) ∧
  AEStronglyMeasurable (Function.uncurry Φ) ((volume.restrict (Iic T)).prod volume) ∧
  eLpNorm (Function.uncurry Φ) ∞ ((volume.restrict (Iic T)).prod volume) ≤ eLpNorm ΦT ∞ volume ∧
  (∀ t ∈ Iic T, AEStronglyMeasurable (Φ t) volume ∧ eLpNorm (Φ t) ∞ volume < ∞) ∧
  (∀ ψ : Config d N → 𝕜, Integrable ψ →
    ContinuousOn (fun t => ∫ Z, ψ Z * Φ t Z) (Iic T)) ∧
  Φ T =ᵐ[volume] ΦT ∧
  ∀ G : ℝ × Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → HasCompactSupport G →
    Integrable (fun p : ℝ × Config d N => (fderiv ℝ G p (1, newtonField K p.2) : 𝕜) * Φ p.1 p.2)
      ((volume.restrict (Iic T)).prod volume) ∧
    (∫ p, (fderiv ℝ G p (1, newtonField K p.2) : 𝕜) * Φ p.1 p.2
        ∂((volume.restrict (Iic T)).prod volume)) - ∫ Z, (G (T, Z) : 𝕜) * ΦT Z = 0

end KineticRiesz
