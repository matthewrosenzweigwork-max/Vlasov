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
public import KineticRiesz.Frozen.Shared.EnergyCond
public import KineticRiesz.Frozen.Shared.InitCond
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneF.BumpForm
public import KineticRiesz.Frozen.LaneF.DataSp
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.IsGridFamily
public import KineticRiesz.Frozen.LaneF.NoiseOK
public import KineticRiesz.Frozen.LaneF.PowersCond
public import KineticRiesz.Frozen.LaneF.ArrayLaw
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.ConfigMeas
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Impl.LaneF.PrMany

/-!
# Frozen theorem `KineticRiesz.LaneF.pr_many` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.5028-5042)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false
public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.LaneF

/-- Proposition 4.5 (pr:many, l.5028-5042), R-GEN default (grids of lem:powers as ∃-witnesses chosen
before `μ`, l.5025-5026), R-F8 (∃ procedure `Proc N R`), W-4 (every clause tying the output to
`R_n` verbatim). "Uniformly in these choices" is stated for every admissible selection
`N ↦ Rsel N`, which is equivalent for limits; the admissible set always contains `μ^{⊗n}`, so the
selection premise is satisfiable. "Deforming the orbits" is the source's eq:data/eq:noise notion
(l.3744-3752). The interval `[0,T]` is one of smooth existence (l.5022). -/
theorem pr_many (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (hq0 : 0 < q) (horb : orbitExcess d q s < 1 / 4)
    (hextra : 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ (β η lam A A' A'' R θ : ℝ) (nG : ℕ → ℕ) (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ),
      PowersCond (d - q) q s (orbitExcess d q s) β η lam A A' A'' R θ ∧
      (∃ m, IsGridFamily q β η lam nG m side) ∧
      ∀ μ : Phase d → ℝ, BumpForm q hq μ →
      ∀ T : ℝ, 0 < T →
        (∃ Φ : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ ∧
          ∃ F : ℝ → Phase d → ℝ,
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
            ∀ t ∈ Icc (0 : ℝ) T, pushDensity μ Φ t = densMeas (F t)) →
      ∀ (b : ℕ → ℝ), (∀ n, 0 ≤ b n) → Tendsto (fun n => b n / Real.log n) atTop (𝓝 0) →
      ∀ (ηs : ℕ → ℝ), (∀ n, 0 ≤ ηs n) → Tendsto ηs atTop (𝓝 0) →
      ∃ Proc : (N : ℕ) → Measure (Fin (nG N) → Phase d) → Config d N → ℝ,
        (∀ N (Rn : Measure (Fin (nG N) → Phase d)),
          IsProbabilityMeasure Rn → IsSymmetric Rn →
          InformationTheory.klDiv Rn (Measure.pi fun _ => densMeas μ) ≤ ENNReal.ofReal (b (nG N)) →
          (∀ h1 : 1 ≤ nG N, Rn.map (fun Z => Z ⟨0, h1⟩) ≤ ENNReal.ofReal (1 + ηs (nG N)) • densMeas μ) →
          Measurable (Proc N Rn) ∧ (∀ Z, 0 ≤ Proc N Rn Z) ∧
          IsProbabilityMeasure (configMeas (Proc N Rn)) ∧ IsSymmetric (configMeas (Proc N Rn)) ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Proc N Rn) ∧ HasCompactSupport (Proc N Rn)) ∧
        ∀ Rsel : (N : ℕ) → Measure (Fin (nG N) → Phase d),
          (∀ N, IsProbabilityMeasure (Rsel N) ∧ IsSymmetric (Rsel N) ∧
            InformationTheory.klDiv (Rsel N) (Measure.pi fun _ => densMeas μ)
              ≤ ENNReal.ofReal (b (nG N)) ∧
            ∀ h1 : 1 ≤ nG N,
              (Rsel N).map (fun Z => Z ⟨0, h1⟩) ≤ ENNReal.ofReal (1 + ηs (nG N)) • densMeas μ) →
          InitCond μ (fun N => configMeas (Proc N (Rsel N))) ∧
          EnergyCond s μ (fun N => configMeas (Proc N (Rsel N))) ∧
          (∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s μ T Φ,
            (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s μ T Φ' →
              ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Proc N (Rsel N)))) ∧
            EqPaths (fun N => N) (fun _ => odeField s 1) T
              (fun N => configMeas (Proc N (Rsel N))) (densMeas μ) (charPathOf hΦ.flow_continuous)) ∧
          ∃ Ξ' : (N : ℕ) → Measure (DataSp d q (nG N) (side N)),
            (∀ N, Ξ' N univ ≤ 1 ∧ arrayLaw hq N (Ξ' N) ≤ configMeas (Proc N (Rsel N)) ∧
              ∀ᵐ ξ ∂(Ξ' N), NoiseOK θ ξ.2.1 ξ.2.2) ∧
            Tendsto (fun N => Ξ' N univ) atTop (𝓝 1) ∧
            Tendsto (fun N => etvDist ((Ξ' N univ)⁻¹ • (Ξ' N).map Prod.fst) (Rsel N))
              atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneF.pr_many d q s hd hs0 hs hq hp hq0 horb hextra
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz.LaneF
-- FROZEN_ANCHOR_SUFFIX_END
