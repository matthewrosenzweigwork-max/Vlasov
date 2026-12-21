module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactWeighted
public import KineticRiesz.LaneG.FailureKernel
public import KineticRiesz.LaneE.ProdLaw
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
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
public import KineticRiesz.Frozen.Shared.ContiguousTo
public import KineticRiesz.Frozen.Shared.EqRange
public import KineticRiesz.Frozen.Shared.IsAdmissibleWeight
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.IsSymmetric
public import KineticRiesz.Frozen.Shared.IsWeightedCharSol
public import KineticRiesz.Frozen.Shared.KernelBounds
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.SurvivesOn
public import KineticRiesz.Frozen.Shared.lawAt
public import KineticRiesz.Frozen.Shared.margLE
public import KineticRiesz.Frozen.Shared.pairField
public import KineticRiesz.Frozen.Shared.particlePath
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Frozen.Shared.vlasovTStar
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH
open scoped ContDiff ENNReal NNReal

set_option linter.unusedVariables false in
/-- The complete exact quantified statement of the already verified line 233.
Only a checking interface; the final proof must bind the accepted actual theorem. -/
def ThmMainAt (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)),
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε)

theorem ofReal_le_tstar_of_compact_weighted {d : ℕ} {K : Pos d → Pos d}
    {w f₀ : Phase d → ℝ} {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d} (h : IsWeightedCharSol K w f₀ T f Φ) :
    ENNReal.ofReal T ≤ vlasovTStar K w f₀ := by
  rw [ENNReal.ofReal_eq_coe_nnreal hT]
  unfold vlasovTStar
  exact le_iSup₂ (f := fun (T' : ℝ≥0) (_ : ∃ f Φ, IsWeightedCharSol K w f₀ T' f Φ) =>
    (T' : ℝ≥0∞)) (⟨T,hT⟩ : ℝ≥0) ⟨f,Φ,h⟩

/-- The genuine l.233 product endpoint consequences use the same classical
packet solution, not a separately chosen limit or a shortened time interval. -/
theorem compact_strong_product_of_l233 {d : ℕ} (hd : 2 ≤ d) (hMain : ThmMainAt d)
    {s T : ℝ} (hs : 0 < s) (hr : EqRange d s) (hT : 0 < T)
    {f₀ : Phase d → ℝ} (hprob : IsProbDensity f₀) (hfs : ContDiff ℝ ∞ f₀)
    (hc : HasCompactSupport f₀) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 T f) :
    (∀ tN : ℕ → Icc (0:ℝ) T,
      ContiguousTo (fun N => lawAt (pairField ((N:ℝ)⁻¹) (rieszForce s)) T (prodLaw f₀ N) (tN N))
        (fun N => prodLaw (f (tN N)) N)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k ≤ N, ∀ t : Icc (0:ℝ) T,
      etvDist (margLE k hk (lawAt (pairField ((N:ℝ)⁻¹) (rieszForce s)) T (prodLaw f₀ N) t))
        (prodLaw (f t) k) ≤ ε := by
  have hsd := eqRange_subcritical hr
  obtain ⟨T',hT',F,hF,_⟩ :=
    compact_extend_fwd hs (by linarith : s < (d:ℝ)) hT hprob hfs hc hf
  obtain ⟨Ψ,hΨ⟩ := compact_smooth_to_weighted hs hsd (hT.trans hT') hprob hfs hc hF
  have hStar := (ENNReal.ofReal_lt_ofReal_iff (hT.trans hT')).2 hT'
  have hLe := ofReal_le_tstar_of_compact_weighted (hT.trans hT').le hΨ
  obtain ⟨Φ,hΦ⟩ := compact_smooth_to_weighted hs hsd hT hprob hfs hc hf
  obtain ⟨CK,_,hK⟩ := KineticRiesz.Impl.LaneG.Failure.kernelBounds_rieszForce (d := d) hs.le
  obtain ⟨g,Y,_,huniq,hall⟩ := hMain hd (rieszForce s) s hs.le
    (KineticRiesz.Impl.LaneG.Failure.contDiffOn_rieszForce s) CK hK hr (phaseWeight d) f₀
    phaseWeight_isAdmissible (compact_length_actual hprob hfs hc) T hT (hStar.trans_le hLe)
    (prodLaw f₀) (fun N => KineticRiesz.LaneE.prodLaw_isProbabilityMeasure hprob N)
    (KineticRiesz.LaneE.contiguousTo_refl (prodLaw f₀))
  obtain ⟨_,_,⟨_,hcA⟩,hTV⟩ := hall (fun N => (N:ℝ)⁻¹) (Or.inr rfl)
  have he (t : Icc (0:ℝ) T) : f t = g t := (huniq f Φ hΦ t t.2).1
  refine ⟨fun tN => ?_,fun k hk ε hε => ?_⟩
  · simpa only [he] using hcA tN
  · have ht : Tendsto (fun N : ℕ => (k:ℝ)/N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have hh := hTV (fun N => KineticRiesz.LaneE.prodLaw_isSymmetric hprob N)
      (fun _ => k) (fun _ => hk) ht ε hε
    filter_upwards [hh] with N hN hkn t
    simpa only [he] using hN hkn t

end KineticRiesz.Impl.LaneH.SlowUltra
