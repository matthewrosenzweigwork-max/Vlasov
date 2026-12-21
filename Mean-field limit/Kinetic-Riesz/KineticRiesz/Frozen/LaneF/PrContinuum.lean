-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.LaneF.BumpForm
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.phaseRotation
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Impl.LaneF.PrContinuum

/-!
# Frozen theorem `KineticRiesz.LaneF.pr_continuum` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5265-5282)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Proposition 4.6 (pr:continuum, l.5265-5282). The approximants `(g_j, a_j)` are chosen before `T`
(l.5268-5272). R-6b for the flows of `f₀` and of `μ_j`; R-F7 for "smooth with compact support on
[0,T]"; `‖μ_{j,t} - f_t‖₁` is `etvDist` (unhalved). -/
theorem pr_continuum (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    0 < rieszTMax s f₀ ∧
    (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < rieszTMax s f₀ →
      ∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ ∧
        ∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
    (s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))) → rieszTMax s f₀ = ⊤) ∧
    (orbitExcess d q s < 1 / 4 →
      ∃ (g : ℕ → Phase d → ℝ) (a : ℕ → ℝ),
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g j) ∧ HasCompactSupport (g j) ∧
          (∀ α z, g j (phaseRotation q hq α z) = g j z) ∧ (∀ z, 0 ≤ g j z) ∧
          (∀ᵐ z, g j z ≤ f₀ z) ∧ 0 < a j ∧ ∫⁻ z, ENNReal.ofReal (g j z) = ENNReal.ofReal (a j) ∧
          BumpForm q hq (fun z => g j z / a j)) ∧
        Tendsto a atTop (𝓝 1) ∧
        ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∃ (Φj : ℕ → ℝ → Phase d → Phase d)
              (hcj : ∀ j, ContinuousOn (Function.uncurry (Φj j)) (Icc 0 T ×ˢ univ)),
              (∀ᶠ j in atTop, IsRieszCharSol s (fun z => g j z / a j) T (Φj j) ∧
                (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s (fun z => g j z / a j) T Φ' →
                  ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φj j t) ∧
                ∃ (F : ℝ → Phase d → ℝ) (K : Set (Phase d)), IsCompact K ∧
                  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
                  ∀ t ∈ Icc (0 : ℝ) T, (∀ z, z ∉ K → F t z = 0) ∧
                    pushDensity (fun z => g j z / a j) (Φj j) t = densMeas (F t)) ∧
              (∀ φ : BoundedContinuousFunction C(Icc (0 : ℝ) T, Phase d) ℝ,
                Tendsto (fun j => ∫ z, φ (charPathOf (hcj j) z) ∂(densMeas (fun z => g j z / a j)))
                  atTop (𝓝 (∫ z, φ (charPathOf hΦ.flow_continuous z) ∂(densMeas f₀)))) ∧
              ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j in atTop, ∀ t : Icc (0 : ℝ) T,
                etvDist (pushDensity (fun z => g j z / a j) (Φj j) t) (pushDensity f₀ Φ t) ≤ ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.pr_continuum d q s hd hs0 hs hq hp f₀ hf₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
