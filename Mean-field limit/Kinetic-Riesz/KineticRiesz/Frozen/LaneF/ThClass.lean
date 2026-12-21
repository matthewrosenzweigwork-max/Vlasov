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
public import KineticRiesz.Frozen.LaneF.AdmData
public import KineticRiesz.Frozen.LaneF.BumpForm
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.LikeCond
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.TVGrowing
public import KineticRiesz.Frozen.LaneF.ArrayLaw
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Impl.LaneF.ThClass

/-!
# Frozen theorem `KineticRiesz.LaneF.th_class` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.3760-3779)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Theorem 4.1 (th:class, l.3760-3779), R-GEN default (literal ∃-witness form, as R-H5): the
exponents and grids of lem:powers ("constructed in Section choice ... once and for all,
independently of f₀ and T", l.3740, l.3797-3798) are chosen before `μ` and `T`; for `q = 0`,
`n = N` (l.3743). δ depends on the fixed parameters, `μ` and `T` (l.3762). -/
theorem th_class (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ),
      (0 < q → PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
        ∃ m, IsGridFamily q β η lam nG m side) ∧
      (q = 0 → ∀ N, nG N = N) ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ nG side Ξ →
              Tendsto (fun N => InformationTheory.klDiv ((Ξ N).map Prod.fst)
                  (Measure.pi fun _ : Fin (nG N) => densMeas μ) / ENNReal.ofReal (Real.log (nG N)))
                atTop (𝓝 0) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ →
              (∀ N, (Ξ N).map Prod.fst = Measure.pi fun _ : Fin (nG N) => densMeas μ) →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (densMeas μ) (charPathOf hΦ.flow_continuous) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) ∧
            (q = 0 → ∀ Ξ, AdmData hq θ nG side Ξ → LikeCond μ δ nG side Ξ →
              (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (arrayLaw hq N (Ξ N))) ∧
              TVGrowing (fun N => N) (fun _ => odeField s 1) T (fun N => arrayLaw hq N (Ξ N))
                (fun t => pushDensity μ Φ t)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.th_class d q s hd hs0 hs hq hp horb hextra
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
