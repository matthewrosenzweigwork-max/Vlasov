module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyMixLimit
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem bounded_prob_integrable {f : α → ℝ} (hf : IsBoundedTest f) (μ : Measure α)
    [IsProbabilityMeasure μ] : Integrable f μ := by
  obtain ⟨hm,B,_hB,hBf⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hBf)

theorem bounded_exp_test {f : α → ℝ} (hf : IsBoundedTest f) :
    IsBoundedTest (fun x => Real.exp (f x)) := by
  obtain ⟨hm,B,_hB,hBf⟩ := hf
  refine ⟨Real.continuous_exp.measurable.comp hm,Real.exp B,(Real.exp_pos B).le,fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hBf x))

theorem bounded_kernel_test {f : α × β → ℝ} (hf : IsBoundedTest f)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    IsBoundedTest (fun x => ∫ y, f (x,y) ∂(κ x)) := by
  obtain ⟨hm,B,hB,hBf⟩ := hf
  refine ⟨(hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable,B,hB,fun x => ?_⟩
  have hh : IsBoundedTest (fun y => f (x,y)) :=
    ⟨hm.comp measurable_prodMk_left,B,hB,fun y => hBf (x,y)⟩
  calc
    _ ≤ ∫ y, |f (x,y)| ∂(κ x) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : β, B ∂(κ x) := integral_mono (bounded_prob_integrable hh _).abs (integrable_const B)
      (fun y => hBf (x,y))
    _ = B := by rw [integral_const,probReal_univ,one_smul]

theorem entropy_joint_score_eq (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (Q : Measure β) [IsProbabilityMeasure Q]
    {g : α × β → ℝ} (hg : IsBoundedTest g) :
    entropyScore (μ ⊗ₘ κ) (μ.prod Q) g =
      ∫ x, entropyScore (κ x) Q (fun y => g (x,y)) ∂μ := by
  let A := fun x => ∫ y, g (x,y) ∂(κ x)
  let B := fun x => ∫ y, Real.exp (g (x,y)) ∂Q
  have ha : Integrable A μ := bounded_prob_integrable (bounded_kernel_test hg κ) μ
  have hb : Integrable B μ := by
    exact bounded_prob_integrable (bounded_kernel_test (bounded_exp_test hg) (Kernel.const α Q)) μ
  have hc : Integrable (fun _ : α => (1 : ℝ)) μ := integrable_const _
  unfold entropyScore
  rw [Measure.integral_compProd (bounded_prob_integrable hg (μ ⊗ₘ κ)),
    integral_prod _ (bounded_prob_integrable (bounded_exp_test hg) (μ.prod Q))]
  change ((∫ x, A x ∂μ) + 1 - ∫ x, B x ∂μ) = ∫ x, (A x + 1) - B x ∂μ
  have hsum : Integrable (fun x => A x + 1) μ := ha.add hc
  symm
  calc
    _ = (∫ x, A x + 1 ∂μ) - ∫ x, B x ∂μ := integral_sub hsum hb
    _ = _ := by rw [integral_add ha hc,integral_const,probReal_univ,one_smul]

/-- An averaged conditional KL bound is a bound on the actual joint law.
The dominating function need only satisfy the genuine conditional bound,
not an artificial uniform bound over the parameter. -/
theorem klDiv_joint_le_conditional_average
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (Q : Measure β) [IsProbabilityMeasure Q] {C : α → ℝ≥0∞}
    (hC : ∀ᵐ x ∂μ, klDiv (κ x) Q ≤ C x) :
    klDiv (μ ⊗ₘ κ) (μ.prod Q) ≤ ∫⁻ x, C x ∂μ := by
  rw [klDiv_eq_iSup_measurable]
  refine iSup_le fun g => ?_
  rw [entropy_joint_score_eq μ κ Q g.2]
  let F := fun x => entropyScore (κ x) Q (fun y => g.1 (x,y))
  have ha : Integrable (fun x => ∫ y, g.1 (x,y) ∂(κ x)) μ :=
    bounded_prob_integrable (bounded_kernel_test g.2 κ) μ
  have hb : Integrable (fun x => ∫ y, Real.exp (g.1 (x,y)) ∂Q) μ :=
    bounded_prob_integrable (bounded_kernel_test (bounded_exp_test g.2) (Kernel.const α Q)) μ
  have hf : Integrable F μ := (ha.add (integrable_const 1)).sub hb
  have hpos : Integrable (fun x => max 0 (F x)) μ :=
    hf.norm.mono' ((continuous_const.max continuous_id).comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
        exact max_le (norm_nonneg _) (le_abs_self _))
  refine (ENNReal.ofReal_le_ofReal (integral_mono hf hpos (fun _ => le_max_right _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hpos (ae_of_all _ fun _ => le_max_left _ _)]
  apply lintegral_mono_ae
  filter_upwards [hC] with x hx
  have hgx : IsBoundedTest (fun y => g.1 (x,y)) := by
    obtain ⟨hm,B,hB,hBg⟩ := g.2
    exact ⟨hm.comp measurable_prodMk_left,B,hB,fun y => hBg (x,y)⟩
  have hh := score_le_klDiv (μ := κ x) (ν := Q) hgx
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  exact hh.trans hx

end KineticRiesz.Impl.LaneH.SlowUltra
