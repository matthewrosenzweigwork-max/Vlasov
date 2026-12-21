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
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsRieszCharSol
public import KineticRiesz.Frozen.Shared.IsRotationAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.LaneF.EqPaths
public import KineticRiesz.Frozen.LaneF.ExtraCond
public import KineticRiesz.Frozen.LaneF.FixedLabelsLaw
public import KineticRiesz.Frozen.LaneF.LocHolderCk
public import KineticRiesz.Frozen.LaneF.TVFixed
public import KineticRiesz.Frozen.LaneF.Tracking
public import KineticRiesz.Frozen.LaneF.CharPathOf
public import KineticRiesz.Frozen.LaneF.ConfigMeas
public import KineticRiesz.Frozen.LaneF.OrbitExcess
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.odeField
public import KineticRiesz.Frozen.Shared.particlePathC
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.pushDensity
public import KineticRiesz.Frozen.Shared.rieszTMax

public import KineticRiesz.Pro.ThMainAllPositive
public import KineticRiesz.Pro.ThMainZero
public import KineticRiesz.Pro.ThMainReduction

/-! Theorem 1.5, lines 387–409. Both constructions give the same smooth
row interface. Choose the diagonal once, before choosing the horizon. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF
open MeasureTheory Filter Topology Set KineticRiesz.LaneF
open scoped ENNReal NNReal
theorem th_main (d q : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs0 : 0 ≤ s) (hs : s < (d : ℝ) - 1)
    (hq : 2 * q ≤ d) (hp : 2 ≤ d - q) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀)
    (horb : orbitExcess d q s < 1 / 4)
    (hextra : 0 < q → 4 ≤ d - q → ExtraCond (d - q) (orbitExcess d q s)) :
    ∃ Q : (N : ℕ) → Config d N → ℝ,
      (∀ N, Measurable (Q N) ∧ (∀ Z, 0 ≤ Q N Z) ∧ IsProbabilityMeasure (configMeas (Q N)) ∧
        IsSymmetric (configMeas (Q N))) ∧
      InitCond f₀ (fun N => configMeas (Q N)) ∧
      (VlasovEnergyFinite s f₀ → EnergyCond s f₀ (fun N => configMeas (Q N))) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < rieszTMax s f₀ →
        ∃ Φ : ℝ → Phase d → Phase d, ∃ hΦ : IsRieszCharSol s f₀ T Φ,
          (∀ Φ' : ℝ → Phase d → Phase d, IsRieszCharSol s f₀ T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
          (∀ N, AEMeasurable (particlePathC (odeField s 1) T) (configMeas (Q N))) ∧
          EqPaths (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N)) (densMeas f₀)
            (charPathOf hΦ.flow_continuous) ∧
          FixedLabelsLaw (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (densMeas f₀) (charPathOf hΦ.flow_continuous) ∧
          Tracking (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => Φ t) ∧
          (q = 0 → TVFixed (fun N => N) (fun _ => odeField s 1) T (fun N => configMeas (Q N))
            (fun t => pushDensity f₀ Φ t))) ∧
      (∀ N, LowerSemicontinuous (Q N)) ∧
      (Continuous f₀ → ∀ N, Continuous (Q N)) ∧
      (LocallyLipschitz f₀ → ∀ N, LocallyLipschitz (Q N)) ∧
      (∀ k : ℕ, ContDiff ℝ k f₀ → ∀ N, ContDiff ℝ k (Q N)) ∧
      (∀ (k : ℕ) (η : ℝ≥0), 0 < η → η ≤ 1 → LocHolderCk k η f₀ → ∀ N, LocHolderCk k η (Q N)) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ → ∀ N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Q N)) ∧
      (HasCompactSupport f₀ → ∀ N, HasCompactSupport (Q N)) ∧
      (q = 0 →
        (∀ N, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∃ u w : Phase d → ℝ, IsProbDensity u ∧ IsProbDensity w ∧
          ∀ Z, Q N Z = a * ∏ i, u (Z i) + (1 - a) * ∏ i, w (Z i)) ∧
        Tendsto (fun N => InformationTheory.klDiv (configMeas (Q N)) (prodLaw f₀ N) / (N : ℝ≥0∞))
          atTop (𝓝 0)) :=
  by
    apply KineticRiesz.Pro.ThMain.of_rows d q s hd hs0 hs hq hp f₀ hf₀ horb
    rcases Nat.eq_zero_or_pos q with heq|hpos
    · subst q
      exact KineticRiesz.Pro.ThMain.rows_zero (q := 0) hd hs0 hs horb
    · exact KineticRiesz.Pro.ThMain.rows_positive hd hs0 hs hpos hp horb hextra

end KineticRiesz.Impl.LaneF
