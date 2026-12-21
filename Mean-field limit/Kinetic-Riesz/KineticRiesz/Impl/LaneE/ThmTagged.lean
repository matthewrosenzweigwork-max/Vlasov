-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsVlasovTwoTimeFlowOn
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesUniquelyOn
public import KineticRiesz.Frozen.Shared.newtonField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.LaneE.ProdLawIsProbabilityMeasure
public import KineticRiesz.Frozen.LaneE.LpOneMeasurableSpace
public import KineticRiesz.Frozen.LaneE.StandardBorelTagSpace
public import KineticRiesz.Frozen.LaneE.BorelSpaceTagSpace
public import KineticRiesz.Frozen.LaneE.SecondCountableTagSpace
public import KineticRiesz.Frozen.Shared.vlasovForce
public import KineticRiesz.Frozen.Shared.vlasovTStar
public import KineticRiesz.Frozen.LaneE.PhaseE
public import KineticRiesz.Frozen.LaneE.Hq
public import KineticRiesz.Frozen.LaneE.Pairing
public import KineticRiesz.Frozen.LaneE.ClampT
public import KineticRiesz.Frozen.LaneE.EmpFluct
public import KineticRiesz.Frozen.LaneE.VelSpace
public import KineticRiesz.Frozen.LaneE.StarDist
public import KineticRiesz.Frozen.LaneE.TagSpace
public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsTestFamily

public import KineticRiesz.Ext.KRImpulse.Actual
public import KineticRiesz.Ext.KRTagMoment.Tail

/-! Line 3472. The field law, impulse bounds and response refer to the same Vlasov solution. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz.Impl.LaneE
open KineticRiesz.Fluct KineticRiesz.Pro.Tagged

theorem thm_tagged {d : ℕ} (hd : 2 ≤ d) (K : Pos d → Pos d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (s CK : ℝ) (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf : IsLengthAdmissible w f₀)
    (T : ℝ≥0) (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < vlasovTStar K w f₀)
    (k m : ℕ) (tν : Fin m → ℝ) (htν : ∀ ν, tν ν ∈ Icc (0 : ℝ) T)
    (q : ℝ) (hq : (d : ℝ) < q) :
    letI := fun N => KineticRiesz.prodLaw_isProbabilityMeasure hf.1 N
    ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d), IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
    ∃ Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d,
      IsVlasovTwoTimeFlowOn K T (fun t => f t) Zf ∧
      (∀ Z', IsVlasovTwoTimeFlowOn K T (fun t => f t) Z' → Z' = Zf) ∧
    ∃ ζN : (n : ℕ) → Config d (k + n) → C(Icc (0 : ℝ) T, Hq d q),
      (∀ n Z t φ, ((ζN n Z t : Hq d q) : 𝓢'(PhaseE d, ℂ)) φ = empFluct K f T (k + n) Z t φ) ∧
    ∃ devN : (n : ℕ) → Config d (k + n) → Fin k → TagSpace d T m,
      (∀ n Z i (t : Icc (0 : ℝ) T), (devN n Z i).1 t =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) • ((particlePath (newtonField K) T Z t (Fin.castAdd n i)).1 -
            (Zf t ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).1) else 0) ∧
      (∀ n Z i, ((devN n Z i).2.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
        fun t => open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T t) (Fin.castAdd n i)).2 -
              (Zf (clampT T t) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
      (∀ n Z i ν, (devN n Z i).2.2 ν =
        open Classical in if SurvivesUniquelyOn (newtonField K) T Z then
          Real.sqrt (k + n : ℕ) •
            ((particlePath (newtonField K) T Z (clampT T (tν ν)) (Fin.castAdd n i)).2 -
              (Zf (clampT T (tν ν)) ⟨0, le_rfl, T.2⟩ (Z (Fin.castAdd n i))).2) else 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z0 : Ω → Fin k → Phase d) (ζ : Ω → C(Icc (0 : ℝ) T, Hq d q))
      (ab : Ω → Fin k → TagSpace d T m),
      -- T1
      TendstoInDistribution (fun n Z => ((fun i => Z (Fin.castAdd n i)), ζN n Z, devN n Z)) atTop
        (fun ω => (Z0 ω, ζ ω, ab ω)) (fun n => prodLaw f₀ (k + n)) P ∧
      -- T2
      IndepFun ζ Z0 P ∧
      -- T4
      (∀ᵐ ω ∂P, IsGaussian (condDistrib ab Z0 P (Z0 ω)) ∧
        ∀ L : StrongDual ℝ (Fin k → TagSpace d T m), ∫ x, L x ∂(condDistrib ab Z0 P (Z0 ω)) = 0) ∧
      -- T5, first identity
      (∀ᵐ ω ∂P, ∀ i (t : Icc (0 : ℝ) T),
        (ab ω i).1 t = ∫ u in (0 : ℝ)..t, ((ab ω i).2.1 : ℝ → Pos d) u) ∧
      -- T3 + T5, second identity
      ∀ (χ : Pos d → ℝ) (_ : IsRadialCutoff χ) (ψ : Phase d → ℝ) (_ : IsPhaseCutoff ψ)
        (Kl : ℕ → Pos d → Pos d) (_ : IsSmoothTruncation K χ Kl)
        (φ : ℕ → ℝ → Pos d → Fin d → 𝓢(PhaseE d, ℂ)) (_ : IsTestFamily ψ Kl φ) (i : Fin k),
        (∀ n (R : ℝ), 0 < R → ∀ᵐ ω ∂P, IntervalIntegrable (fun u => (WithLp.toLp 2 (fun c =>
            pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
              (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
            volume 0 T) ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u =>
            fderiv ℝ (vlasovForce K (f (clampT T u)))
              (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
              ((ab ω i).1 (clampT T u))) volume 0 T) ∧
        ∃ Y : ℕ → Ω → VelSpace d T m,
          (∀ n, ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t, (WithLp.toLp 2 (fun c =>
                pairing ((ζ ω (clampT T u) : Hq d q) : 𝓢'(PhaseE d, ℂ))
                  (φ n R (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1 c)) : Pos d))
              (Y n ω)}) atTop (𝓝 0)) ∧
          ∀ ε > (0 : ℝ), Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ starDist tν
              (fun t => ∫ u in (0 : ℝ)..t,
                fderiv ℝ (vlasovForce K (f (clampT T u)))
                  (Zf (clampT T u) ⟨0, le_rfl, T.2⟩ (Z0 ω i)).1
                  ((ab ω i).1 (clampT T u)))
              ((ab ω i).2 - Y n ω)}) atTop (𝓝 0) :=
  by
  haveI := fun N => KineticRiesz.prodLaw_isProbabilityMeasure hf.1 N
  obtain ⟨f,Φ,hsol,hu,Zf,hZ,hZu,ζN,hζ,μ,hμ,hx,hg,hm⟩ :=
    field_labels_gaussian hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT k q hq
  refine ⟨f,Φ,hsol,hu,Zf,hZ,hZu,ζN,hζ,?_⟩
  apply from_impulse_bounds hd K hK2 s CK hs hKb hr w f₀ hw hf T hT0 hT k m tν htν q hq
    hsol hZ hζ hx hg hm
  intro χ hχ Kl hKl
  exact tag_tail hd hK2 hs hKb hr hw hf hT0 hT hsol hZ hχ hKl k tν

#print axioms thm_tagged
end KineticRiesz.Impl.LaneE
