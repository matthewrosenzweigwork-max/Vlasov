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
public import KineticRiesz.Pro.PrManyFixedLimit

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneF
open MeasureTheory Filter Topology Set KineticRiesz.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Pro.PrMany
open scoped ENNReal NNReal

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
  by
  classical
  have hcls := KineticRiesz.Impl.LaneF.th_class d q s hd hs0 hs hq hp horb
    (fun _ => hextra)
  obtain ⟨β,η,lam,A,A',A'',R,θ,nG,side,hG,_,hcls⟩ := hcls
  obtain ⟨hP,m,hG'⟩ := hG hq0
  have hn := KineticRiesz.Impl.LaneA.ThClassFbGrowth.tendsto_nG hG' hP.1 hP.2.2.2.1
  have hθ : 0 < θ := by
    obtain ⟨_,_,_,_,_,_,_,_,hR,hRθ,-⟩ := hP
    exact hR.trans hRθ
  have hθ1 : θ < 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hθ1,-⟩ := hP
    exact hθ1
  obtain ⟨B₀,hB₀,hN⟩ := vertex_bound hG' hP.1 hP.2.2.2.1 hP.2.2.2.2.1
  refine ⟨β,η,lam,A,A',A'',R,θ,nG,side,hP,⟨m,hG'⟩,?_⟩
  intro μ hb T hT hT' b hb0 hbl ηs hη0 hηlim
  obtain ⟨c,h,hbump⟩ := hb
  obtain ⟨Ψ,hΨ,F,hF,hFρ⟩ := hT'
  have hmax := supplied_smooth_has_strict_horizon hd hs0 hs hbump hT hΨ hF hFρ
  obtain ⟨Φ,hΦ,huniq,δ,hδ,_,hclass,_,_⟩ := hcls μ ⟨c,h,hbump⟩ T hmax
  obtain ⟨plan⟩ := make_family_plan hd hs0 hs hq0 hp hbump hP hG'
  let Out := fun N Rn => actualProc plan.row hbump s ηs b hη0 N Rn
  refine ⟨fun N Rn => (Out N Rn).Q,fun N Rn _ _ _ _ => ?_,fun Rsel hA => ?_⟩
  · have H := (Out N Rn).nice
    exact ⟨H.2.2.2.1.continuous.measurable,H⟩
  have hR (N) : IsProbabilityMeasure (Rsel N) := (hA N).1
  have ha (N) : AdmissibleInput μ (nG N) (ηs (nG N)) (b (nG N)) (Rsel N) := hA N
  let O := fun N => Out N (Rsel N)
  have hkl := kl_ratio_of_le Rsel b hb0 hbl hn (fun N => (ha N).2.2.1)
  have hthin := actual_trim_limit Rsel hbump ηs b hη0 hn hηlim ha
  have hbad := actual_bad_limit plan hbump Rsel hn hkl
  have hw : Tendsto nG atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [hn.eventually_ge_atTop (N:ℝ)] with j h
    exact_mod_cast h
  obtain ⟨hmass,hrow⟩ := actual_proc_mass plan.row hbump s ηs b hη0 (hηlim.comp hw) Rsel ha
    (plan.grids.mono fun N h => h.1) hthin hbad
  have hinit : InitCond μ (fun N => configMeas (O N).Q) :=
    outputs_init Rsel O (actual_fixed_limit plan hbump Rsel ηs b hη0 hb0 hbl ha
      hn hθ hθ1 hB₀ hN hmass hrow)
  have hener : EnergyCond s μ (fun N => configMeas (O N).Q) :=
    outputs_energy hd hs0 hs hbump plan.row Rsel O (fun N => ηs (nG N)) (fun N => hη0 _) hrow
      plan.energyScale hmass
  have hraw := actual_raw_has_class_data hd hq0 hbump plan ηs b hη0 Rsel ha hrow
  have hpath : EqPaths id (fun _ => odeField s 1) T (fun N => configMeas (O N).Q)
      (densMeas μ) (charPathOf hΦ.flow_continuous) :=
    closure_paths_for_actual_proc hd hq0 hs0 Rsel O hmass hraw hkl
      (fun Ξ hAdm hKL => (hclass Ξ hAdm hKL).2)
  refine ⟨hinit,hener,⟨Φ,hΦ,huniq,fun N => ?_,hpath⟩,
    closure_retained_for_actual_proc Rsel O hmass⟩
  exact (KineticRiesz.Impl.LaneA.ThClassPathMeas.measurable_particlePathC_ode hs0 T).aemeasurable

#print axioms pr_many

end KineticRiesz.Impl.LaneF
