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
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneF.AdmData
public import KineticRiesz.Frozen.LaneF.BumpForm
public import KineticRiesz.Frozen.LaneF.EnergyAlong
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.FixedLabelsLaw
public import KineticRiesz.Frozen.LaneF.InitAlong
public import KineticRiesz.Frozen.LaneF.LikeCond
public import KineticRiesz.Frozen.LaneF.LocHolderCk
public import KineticRiesz.Frozen.LaneF.Tracking
public import KineticRiesz.Frozen.LaneF.ArrayLaw
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.ConfigMeas
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.rieszTMax
public import KineticRiesz.Impl.LaneF.CorEqual

/-!
# Frozen theorem `KineticRiesz.LaneF.cor_equal` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5744-5752)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Corollary 4.7 (cor:equal, l.5744-5752): along `N = n ⌈n^β⌉^q` with all grids cubes of side
`⌈n^β⌉` (l.5754), th:main and th:class hold under eq:orbits without eq:extra. Both conclusions are
written out (R-C7); clauses guarded by `q = 0` are dropped since `q ≥ 1`. θ is fixed before `μ`, `T`
(l.5756-5757: chosen from the exponents only). -/
theorem cor_equal (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (hq1 : 1 ≤ q) (β : ℝ) (hβ : 2 / (((d - q : ℕ) : ℝ) - 1) < β)
    (hβs : β * max (s - q) 0 < 1) (horb : orbitExcess d q s < 1 / 4) :
    (∀ f₀ : Phase d → ℝ, IsRotationAdmissible s q hq f₀ →
      ∃ Q : (n : ℕ) → Config d (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) → ℝ,
        (∀ n, Measurable (Q n) ∧ (∀ Z, 0 ≤ Q n Z) ∧ IsProbabilityMeasure (configMeas (Q n)) ∧
          IsSymmetric (configMeas (Q n))) ∧
        InitAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) f₀ (fun n => configMeas (Q n)) ∧
        (VlasovEnergyFinite s f₀ →
          EnergyAlong (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) s f₀ (fun n => configMeas (Q n))) ∧
        (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
          ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q n))) ∧
            EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            FixedLabelsLaw (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
            Tracking (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
              (fun n => configMeas (Q n)) (fun t => Φ t)) ∧
        (∀ n, LowerSemicontinuous (Q n)) ∧
        (Continuous f₀ → ∀ n, Continuous (Q n)) ∧
        (LocallyLipschitz f₀ → ∀ n, LocallyLipschitz (Q n)) ∧
        (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ n, ContDiff ℝ k (Q n)) ∧
        (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ n, LocHolderCk k η (Q n)) ∧
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q n)) ∧
        (HasCompactSupport f₀ → ∀ n, HasCompactSupport (Q n))) ∧
    (∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, ENNReal.ofReal T < rieszTMax s μ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          ∃ δ : ℝ, 0 < δ ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              LikeCond μ δ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
            (∀ Ξ, AdmData hq θ (fun n => n) (fun n _ _ => ⌈(n : ℝ) ^ β⌉₊) Ξ →
              Tendsto (fun n => InformationTheory.klDiv ((Ξ n).map Prod.fst)
                  (Measure.pi fun _ : Fin n => densMeas μ) / ENNReal.ofReal (Real.log n))
                atTop (𝓝 0) →
              (∀ n : ℕ, AEMeasurable (particlePathC (odeField s 1) T)
                (arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))) ∧
              EqPaths (fun n => n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (fun _ => odeField s 1) T
                (fun n => arrayLaw hq (n * ⌈(n : ℝ) ^ β⌉₊ ^ q) (Ξ n))
                (densMeas μ) (charPathOf hΦ.flow_continuous))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.cor_equal d q s hd hs0 hs hq hp hq1 β hβ hβs horb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
