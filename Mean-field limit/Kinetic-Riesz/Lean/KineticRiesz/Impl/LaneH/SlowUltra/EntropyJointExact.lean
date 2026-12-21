module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyKernel
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Conditional entropy equals the entropy of the joint law against the
reference law with the same parameter marginal.  The RN derivative formula
uses the actual conditioned kernel, not a selected unmeasurable density. -/
theorem klDiv_joint_eq_conditional_average_of_ac [MeasurableSpace.CountablyGenerated X]
    (π : Measure Ω) [IsProbabilityMeasure π] (κ : Kernel Ω X) [IsMarkovKernel κ]
    (Q : Measure X) [IsProbabilityMeasure Q] (hκ : ∀ᵐ w ∂π, κ w ≪ Q) :
    klDiv (π ⊗ₘ κ) (π.prod Q) = ∫⁻ w, klDiv (κ w) Q ∂π := by
  let η : Kernel Ω X := Kernel.const Ω Q
  have hη : ∀ᵐ w ∂π, κ w ≪ η w := hκ
  have hAc : π ⊗ₘ κ ≪ π ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right hη
  have he := rnDeriv_measure_compProd_right π κ η
  let J : Ω × X → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun ((κ.rnDeriv η p.1 p.2).toReal))
  have hm : Measurable J :=
    (continuous_klFun.measurable.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  rw [show π.prod Q = π ⊗ₘ η from (Measure.compProd_const (μ := π)).symm,
      klDiv_eq_lintegral_klFun_of_ac hAc]
  rw [lintegral_congr_ae (he.mono (fun p hp => congrArg (fun v => ENNReal.ofReal (klFun v.toReal)) hp)),
    Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [hκ] with w hw
  have hEq := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := w)
  have hJ : (∫⁻ z, J (w,z) ∂(η w)) = ∫⁻ z, ENNReal.ofReal (klFun (((κ w).rnDeriv (η w)) z).toReal) ∂(η w) :=
    lintegral_congr_ae (hEq.mono (fun _ hp => congrArg (fun v => ENNReal.ofReal (klFun v.toReal)) hp))
  exact hJ.trans (klDiv_eq_lintegral_klFun_of_ac hw).symm

/-- Monotonicity of posteriors is not needed: convergence of their actual
parameter-block joint laws supplies the mutual-information debit. -/
theorem entropy_joint_limsup_debit [TopologicalSpace Ω] [TopologicalSpace X]
    [PolishSpace Ω] [Nonempty Ω] [PolishSpace X] [BorelSpace Ω] [BorelSpace X]
    (J : ProbabilityMeasure (Ω × X)) (Jn : ℕ → ProbabilityMeasure (Ω × X))
    (S : Measure X) [IsProbabilityMeasure S] (hJ : Tendsto Jn atTop (𝓝 J))
    (hfin : klDiv (J : Measure (Ω × X)) ((J : Measure (Ω × X)).fst.prod (J : Measure (Ω × X)).snd) ≠ ⊤)
    (hTop : limsup (fun n => klDiv (Jn n : Measure (Ω × X)) ((Jn n : Measure (Ω × X)).fst.prod S)) atTop ≤
      klDiv (J : Measure (Ω × X)) ((J : Measure (Ω × X)).fst.prod S)) :
    limsup (fun n => klDiv (Jn n : Measure (Ω × X)).snd S) atTop ≤ klDiv (J : Measure (Ω × X)).snd S := by
  let F (r : ProbabilityMeasure (Ω × X)) := r.map Prod.fst
  let G (r : ProbabilityMeasure (Ω × X)) := r.map Prod.snd
  have hF : Continuous F := ProbabilityMeasure.continuous_map continuous_fst
  have hG : Continuous G := ProbabilityMeasure.continuous_map continuous_snd
  have hFG : Continuous (fun r : ProbabilityMeasure (Ω × X) => (F r).prod (G r)) :=
    ProbabilityMeasure.continuous_prod.comp (hF.prodMk hG)
  have hProd : Tendsto (fun n => (F (Jn n)).prod (G (Jn n))) atTop (𝓝 ((F J).prod (G J))) :=
    hFG.continuousAt.tendsto.comp hJ
  have hD := klDiv_le_liminf (J : Measure (Ω × X)) (((F J).prod (G J) : ProbabilityMeasure (Ω × X)) : Measure (Ω × X))
    (fun n => Jn n) (fun n => (F (Jn n)).prod (G (Jn n)))
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hJ)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hProd)
  exact mixture_marginal_entropy_limsup (J : Measure (Ω × X)) (fun n => ↑(Jn n)) S hfin hTop hD

end KineticRiesz.Impl.LaneH.SlowUltra
