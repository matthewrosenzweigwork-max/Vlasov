module
public import KineticRiesz.Ext.KRTight.OnePair
public import KineticRiesz.Ext.KRTight.CutFinite
public import KineticRiesz.Ext.KRTag.Impulse
public import KineticRiesz.Ext.KRTag.Observe
public import KineticRiesz.Ext.KRFluct.Transfer
public import KineticRiesz.Ext.KRFluct.Param
public import KineticRiesz.Frozen.LaneE.IsSmoothTruncation
public import KineticRiesz.Frozen.LaneE.IsPhaseCutoff

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged.FarField
open KineticRiesz.Fluct KineticRiesz.Pro.Fluct

variable {d k m N : ℕ} {T : ℝ≥0} {K A : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {ψ : Phase d → ℝ} {R C : ℝ}

def weight (ψ : Phase d → ℝ) (C R : ℝ) (z : Phase d) := (1 - ψ (R⁻¹ • z)) * C

theorem weight_meas (hψ : IsPhaseCutoff ψ) (C R) : Measurable (weight ψ C R) :=
  by unfold weight; have := hψ.1.continuous.measurable; fun_prop

theorem weight_bound (hψ : IsPhaseCutoff ψ) (hC : 0 ≤ C) (R) (z : Phase d) :
    ‖weight ψ C R z‖ ≤ C := by
  have a := hψ.2.1 (R⁻¹ • z)
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr a.2) hC)]
  exact mul_le_of_le_one_left hC (by linarith [a.1])

theorem weight_zero (hψ : IsPhaseCutoff ψ) (C) (z : Phase d) :
    ∀ᶠ R in atTop, weight ψ C R z = 0 := by
  have ht : Tendsto (fun R : ℝ => R⁻¹ • z) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z
  have hc : Continuous (fun y : Phase d => Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)) := by fun_prop
  filter_upwards [((hc.tendsto 0).comp ht).eventually (gt_mem_nhds (by simp :
      Real.sqrt (‖(0 : Phase d).1‖ ^ 2 + ‖(0 : Phase d).2‖ ^ 2) < 1))] with R hr
  simp [weight,hψ.2.2.1 _ hr.le]

theorem weight_limit (hψ : IsPhaseCutoff ψ) (hC : 0 ≤ C)
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ] :
    Tendsto (fun R => eLpNorm (weight ψ C R) 2 μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun R => ∫⁻ z, ‖weight ψ C R z‖ₑ ^ (2:ℝ) ∂μ) atTop (𝓝 0) := by
    have hs : (∫⁻ _ : Phase d, (0:ℝ≥0∞) ∂μ) = 0 := by simp
    refine hs ▸ tendsto_lintegral_filter_of_dominated_convergence
      (fun _ => (ENNReal.ofReal C) ^ (2:ℝ))
      (Eventually.of_forall fun R => (weight_meas hψ C R).enorm.pow_const _)
      (Eventually.of_forall fun R => ae_of_all _ fun z => ?_) ?_ (ae_of_all _ fun z => ?_)
    · rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (weight_bound hψ hC R z)) (by norm_num)
    · simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [weight_zero hψ C z] with R hr
      simp [hr]
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by simp) (weight_meas hψ C _).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simpa only [ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ) < 1/2)] using
    ht.ennrpow_const (1/2)

theorem time_limit (hψ : IsPhaseCutoff ψ) (hC : 0 ≤ C)
    (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ) :
    Tendsto (fun R => ∫⁻ t in Icc (0:ℝ) T,
      (4:ℝ≥0∞) * eLpNorm (weight ψ C R) 2 (densMeas (f (clampT T t)))) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (densMeas f₀) := densMeas_isProbabilityMeasure' hf.1
  have prob (t : ℝ) : IsProbabilityMeasure (densMeas (f (clampT T t))) :=
    Impl.LaneE.Criterion.densMeas_isProbabilityMeasure_of_sol hf hsol (clampT T t).2
  have hm (R) : Measurable fun t => eLpNorm (weight ψ C R) 2 (densMeas (f (clampT T t))) := by
    let G (p : ℝ × Phase d) := weight ψ C R (Φ (clampT T p.1) p.2)
    have hg : Measurable G := (weight_meas hψ C R).comp (clamped_flow_meas hsol)
    have hi : Measurable fun t => ∫⁻ z, ‖G (t,z)‖ₑ ^ (2:ℝ) ∂densMeas f₀ :=
      (hg.enorm.pow_const (2:ℝ)).lintegral_prod_right'
    convert hi.pow_const (1/2 : ℝ) using 1
    funext t
    have hmp : MeasurePreserving (Φ (clampT T t)) (densMeas f₀)
        (densMeas (f (clampT T t))) :=
      ⟨(hsol.flow_continuous _ (clampT T t).2).measurable, hsol.pushforward _ (clampT T t).2⟩
    rw [← eLpNorm_comp_measurePreserving (weight_meas hψ C R).aestronglyMeasurable hmp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
        (((weight_meas hψ C R).comp hmp.measurable).aestronglyMeasurable), ENNReal.toReal_ofNat]
    rfl
  let B := (4:ℝ≥0∞) * ENNReal.ofReal C
  have hs : (∫⁻ _ in Icc (0:ℝ) T, (0:ℝ≥0∞)) = 0 := by simp
  refine hs ▸ tendsto_lintegral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun R => measurable_const.mul (hm R))
    (Eventually.of_forall fun R => ae_of_all _ fun t => ?_) ?_ (ae_of_all _ fun t => ?_)
  · unfold B
    refine mul_le_mul_right ?_ _
    simpa using eLpNorm_le_of_ae_bound (p := 2) (μ := densMeas (f (clampT T t)))
      (weight_meas hψ C R).aestronglyMeasurable (ae_of_all _ (weight_bound hψ hC R))
  · simp [B, ENNReal.mul_ne_top]
  · simpa using ENNReal.Tendsto.const_mul (a := 4)
      (weight_limit hψ hC (densMeas (f (clampT T t)))) (Or.inr (by norm_num))

#print axioms time_limit
end KineticRiesz.Pro.Tagged.FarField
