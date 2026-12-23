module
public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyJointWeak
public import KineticRiesz.Impl.LaneH.SlowUltra.BlockEndpoint
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open scoped ENNReal BoundedContinuousFunction
variable {Ω : Type*} [MeasurableSpace Ω]

def weightNormed (π : Measure Ω) (p : Ω → ℝ≥0∞) : Measure Ω :=
  if (∫⁻ w, p w ∂π) = 0 then π else (∫⁻ w, p w ∂π)⁻¹ • π.withDensity p

theorem weightNormed_probability (π : Measure Ω) [IsProbabilityMeasure π] {p : Ω → ℝ≥0∞}
    (_hp : Measurable p) (hB : ∀ w, p w ≤ 1) : IsProbabilityMeasure (weightNormed π p) := by
  unfold weightNormed
  split
  · infer_instance
  next h =>
    have ht : (∫⁻ w, p w ∂π) < ∞ := by
      apply (lintegral_mono hB).trans_lt
      simp
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ .univ,Measure.restrict_univ,
      ENNReal.inv_mul_cancel h ht.ne]⟩

theorem weightNormed_lintegral (π : Measure Ω) [IsProbabilityMeasure π] {p : Ω → ℝ≥0∞}
    (hp : Measurable p) (h0 : (∫⁻ w, p w ∂π) ≠ 0) {C : Ω → ℝ≥0∞} (hC : Measurable C) :
    (∫⁻ w, C w ∂weightNormed π p) = (∫⁻ w, p w ∂π)⁻¹ * ∫⁻ w, p w * C w ∂π := by
  rw [weightNormed,ite_eq_right h0,lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul π hp hC]
  rfl

theorem weightNormed_entropy_average_tendsto (π : Measure Ω) [IsProbabilityMeasure π]
    {p C : ℕ → Ω → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (hC : ∀ n, Measurable (C n))
    (hP : ∀ n w, p n w ≤ 1) {A : Ω → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hBound : ∀ n, ∀ᵐ w ∂π, p n w * C n w ≤ B)
    (hpL : ∀ᵐ w ∂π, Tendsto (fun n => p n w) atTop (𝓝 1))
    (hCL : ∀ᵐ w ∂π, A w ≠ ∞ ∧ Tendsto (fun n => C n w) atTop (𝓝 (A w))) :
    Tendsto (fun n => ∫⁻ w, C n w ∂weightNormed π (p n)) atTop (𝓝 (∫⁻ w, A w ∂π)) := by
  have hpI : Tendsto (fun n => ∫⁻ w, p n w ∂π) atTop (𝓝 1) := by
    have ht := tendsto_lintegral_of_dominated_convergence (fun _ => 1) hp
      (fun n => ae_of_all _ (hP n)) (by simp) hpL
    simpa only [lintegral_const,measure_univ,mul_one] using ht
  have hpInv : Tendsto (fun n => (∫⁻ w, p n w ∂π)⁻¹) atTop (𝓝 1) :=
    (by simpa only [inv_one] using hpI.inv)
  have hAC : ∀ᵐ w ∂π, Tendsto (fun n => p n w*C n w) atTop (𝓝 (A w)) := by
    filter_upwards [hpL,hCL] with w hw hAw
    simpa only [one_mul] using ENNReal.Tendsto.mul hw (Or.inl one_ne_zero) hAw.2 (Or.inr ENNReal.one_ne_top)
  have hPC : Tendsto (fun n => ∫⁻ w, p n w*C n w ∂π) atTop (𝓝 (∫⁻ w, A w ∂π)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => B) (fun n => (hp n).mul (hC n))
      hBound (by simpa [lintegral_const] using hB) hAC
  have hl := ENNReal.Tendsto.mul hpInv (Or.inl one_ne_zero) hPC (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [hpI.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))] with n hn
  exact (weightNormed_lintegral π (hp n) hn.ne' (hC n)).symm

theorem weightNormed_l1_tendsto (π : Measure Ω) [IsProbabilityMeasure π]
    {p : ℕ → Ω → ℝ≥0∞} (hp : ∀ n, Measurable (p n)) (hP : ∀ n w, p n w ≤ 1)
    (hpL : ∀ᵐ w ∂π, Tendsto (fun n => p n w) atTop (𝓝 1)) :
    (∀ n, weightNormed π (p n) ≪ π) ∧
      Tendsto (fun n => ∫ w, |((weightNormed π (p n)).rnDeriv π w).toReal - 1| ∂π)
        atTop (𝓝 0) := by
  have hpI : Tendsto (fun n => ∫⁻ w, p n w ∂π) atTop (𝓝 1) := by
    have ht := tendsto_lintegral_of_dominated_convergence (fun _ => 1) hp
      (fun n => ae_of_all _ (hP n)) (by simp) hpL
    simpa only [lintegral_const,measure_univ,mul_one] using ht
  have hpt (n : ℕ) : (∫⁻ w, p n w ∂π) < ∞ :=
    (lintegral_mono (hP n)).trans_lt (by simp)
  have hπ (n : ℕ) (hn : (∫⁻ w, p n w ∂π) ≠ 0) :
      weightNormed π (p n) = π.withDensity (fun w => (∫⁻ z, p n z ∂π)⁻¹ * p n w) := by
    rw [weightNormed,ite_eq_right hn,← withDensity_smul _ (hp n)]
    rfl
  refine ⟨fun n => ?_,?_⟩
  · by_cases h0 : (∫⁻ w, p n w ∂π) = 0
    · rw [weightNormed,ite_eq_left h0]
    · rw [hπ n h0]
      exact withDensity_absolutelyContinuous _ _
  let a := fun n => (∫⁻ w, p n w ∂π).toReal
  have ha : Tendsto a atTop (𝓝 1) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hpI
    change Tendsto a atTop (𝓝 ((1:ℝ≥0∞).toReal)) at ht
    simpa only [ENNReal.toReal_one] using ht
  have hl : Tendsto (fun n => 2*(1-a n)/a n) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub ha).const_mul 2
    change Tendsto ((fun n => 2*(1-a n))/a) atTop (𝓝 0)
    simpa only [sub_self,mul_zero,zero_div] using h.div ha one_ne_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_ hl
  filter_upwards [hpI.eventually (eventually_gt_nhds (show (0:ℝ≥0∞) < 1 by simp))] with n hn
  let ρ : Ω → ℝ≥0∞ := fun w => (∫⁻ z, p n z ∂π)⁻¹ * p n w
  have hρ : Measurable ρ := measurable_const.mul (hp n)
  have hAE := Measure.rnDeriv_withDensity π hρ
  have hI : Integrable (fun w => (p n w).toReal) π :=
    (integrable_const (1:ℝ)).mono' (hp n).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ (fun w => by
        rw [Real.norm_of_nonneg (ENNReal.toReal_nonneg (a := p n w)),← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (hP n w)))
  have he : (∫ w, (p n w).toReal ∂π) = a n :=
    integral_toReal (hp n).aemeasurable (ae_of_all _ fun w => (hP n w).trans_lt ENNReal.one_lt_top)
  have hEq : (fun w => |((weightNormed π (p n)).rnDeriv π w).toReal - 1|) =ᵐ[π]
      fun w => |(p n w).toReal / a n - 1| := by
    rw [hπ n hn.ne']
    filter_upwards [hAE] with w hw
    change |((π.withDensity ρ).rnDeriv π w).toReal-1| = _
    rw [hw]
    dsimp only [ρ,a]
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rw [integral_congr_ae hEq]
  have hh := parameter_weight_L1 π hI (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (ae_of_all _ fun w => by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (hP n w))
    (by rw [he]; exact ENNReal.toReal_pos hn.ne' (hpt n).ne)
  simpa only [he] using hh

end KineticRiesz.Impl.LaneH.SlowUltra
