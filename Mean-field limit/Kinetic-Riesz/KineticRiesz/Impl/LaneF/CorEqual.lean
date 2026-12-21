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

public import KineticRiesz.Pro.CorEqualAlongAssembly

/-!
# Provider for `KineticRiesz.LaneF.cor_equal` (quarantined until sealed)

Will export `KineticRiesz.Impl.LaneF.cor_equal`. Imported only by the frozen anchor.
-/

public section

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Pro.EqualGrid
open KineticRiesz.Pro.ThMain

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
                (densMeas μ) (charPathOf hΦ.flow_continuous))) := by
  have hq0 : 0 < q := by omega
  have hp' : (2:ℝ) ≤ (d-q:ℕ) := by exact_mod_cast hp
  have hβ0 : 0 < β := (div_pos (by norm_num : (0:ℝ) < 2) (by linarith : 0 < ((d-q:ℕ):ℝ)-1)).trans hβ
  have hOrb0 : 0 ≤ orbitExcess d q s := le_max_right _ _
  obtain ⟨A,R,θ,hA,hAβ,h2,h3,hR,hRθ,hθ1⟩ := common_exponents (d-q) hp hβ hOrb0 horb
  refine ⟨?_,θ,hR.trans hRθ,hθ1,?_⟩
  · intro f₀ hf₀
    exact assemble_along (count_tendsto (β:=β) (q:=q)) hd hs0 hs f₀ hf₀
      (bumps hd hs0 hs hp hf₀ horb) (rows_common hd hs0 hs hq0 hp horb hβ0 hβs hA hAβ hR hRθ hθ1 h2 h3)
  · exact equal_class_from_like (β:=β) (θ:=θ) hd hs0 hs (fun f c h hb U hU hUm Φ hΦ =>
      exact_equal_paths_positive hd hs0 hs hp horb hq0 hβ0 hβs hA hAβ hR hRθ h2 h3 hb hU hUm Φ hΦ)

end KineticRiesz.Impl.LaneF
