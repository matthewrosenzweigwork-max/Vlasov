import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.Polar2

/-! Node `newton_fundamental_solution`, first clause: `div K = 4π δ₀` in the sense of
distributions (`-Δ g = 4π δ₀`, `K = -∇ g`): for `φ ∈ C¹_c(ℝ³)`,
`∫ ⟨K(y), ∇φ(y)⟩ dy = -4π φ(0)`. -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

theorem coulombForce_smul_unit {r : ℝ} (hr : 0 < r) {e : Space} (he : ‖e‖ = 1) :
    coulombForce (r • e) = (r ^ 2)⁻¹ • e := by
  unfold coulombForce
  rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, smul_smul]
  congr 1
  field_simp

/-- **Node `newton_fundamental_solution` (first clause), distributional form of `div K = 4π δ₀`.**
For every `φ ∈ C¹_c(ℝ³)`, `K · ∇φ` is integrable and `∫ ∇φ(y) · K(y) dy = -4π φ(0)`. -/
theorem divergence_coulombForce {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (fun y => fderiv ℝ φ y (coulombForce y)) ∧
      ∫ y, fderiv ℝ φ y (coulombForce y) = -(4 * Real.pi) * φ 0 := by
  have hdφ : Continuous (fun y => fderiv ℝ φ y) := hφ.continuous_fderiv one_ne_zero
  have hdc : HasCompactSupport (fun y => fderiv ℝ φ y) := hc.fderiv (𝕜 := ℝ)
  have hint : Integrable (fun y => fderiv ℝ φ y (coulombForce y)) := by
    have h1 := integrable_inv_pow_mul (k := 2) (by norm_num) (g := fun y => ‖fderiv ℝ φ y‖)
      hdφ.norm hdc.norm 0
    refine h1.mono' ?_ (Filter.Eventually.of_forall (fun y => ?_))
    · exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Space) (F := ℝ)).continuous.measurable.comp
        (hdφ.measurable.prodMk measurable_coulombForce')).aestronglyMeasurable
    · have := (fderiv ℝ φ y).le_opNorm (coulombForce y)
      rw [norm_coulombForce] at this
      simp only [zero_sub, norm_neg]
      linarith [mul_comm ‖fderiv ℝ φ y‖ (‖y‖ ^ 2)⁻¹]
  refine ⟨hint, ?_⟩
  rw [integral_polar_space hint]
  have hR : ∃ R : ℝ, ∀ y : Space, R < ‖y‖ → φ y = 0 ∧ fderiv ℝ φ y = 0 := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
    refine ⟨R, fun y hy => ?_⟩
    have hy' : y ∉ tsupport φ := fun h => by
      have := hR h
      rw [mem_closedBall_zero_iff] at this
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hy', by
      have : y ∉ tsupport (fun y => fderiv ℝ φ y) := fun h => hy' ((tsupport_fderiv_subset ℝ) h)
      exact image_eq_zero_of_notMem_tsupport this⟩
  obtain ⟨R, hR⟩ := hR
  have hinner : ∀ e : sphere (0 : Space) 1,
      ∫ r in Ioi (0 : ℝ), r ^ 2 * fderiv ℝ φ (r • (e : Space)) (coulombForce (r • (e : Space))) =
        -φ 0 := by
    intro e
    have he : ‖(e : Space)‖ = 1 := norm_eq_of_mem_sphere e
    have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => φ (r • (e : Space)))
        (fderiv ℝ φ (r • (e : Space)) (e : Space)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => r • (e : Space)) (e : Space) r := by
        simpa using (hasDerivAt_id r).smul_const (e : Space)
      exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt r h1
    have hcont : Continuous (fun r : ℝ => fderiv ℝ φ (r • (e : Space)) (e : Space)) :=
      (hdφ.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
    have hint' : IntegrableOn (fun r : ℝ => fderiv ℝ φ (r • (e : Space)) (e : Space)) (Ioi 0) := by
      refine (hcont.integrable_of_hasCompactSupport ?_).integrableOn
      refine HasCompactSupport.intro (isCompact_Icc (a := -(max R 0)) (b := max R 0)) (fun r hr => ?_)
      have hr' : max R 0 < |r| := by
        by_contra hh
        exact hr ⟨by linarith [abs_le.mp (not_lt.mp hh)], by linarith [abs_le.mp (not_lt.mp hh)]⟩
      have : R < ‖r • (e : Space)‖ := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        exact lt_of_le_of_lt (le_max_left _ _) hr'
      simp [(hR _ this).2]
    have htend : Tendsto (fun r : ℝ => φ (r • (e : Space))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with r hr
      have : R < ‖r • (e : Space)‖ := by
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [le_max_right R 0])]
        exact lt_of_le_of_lt (le_max_left _ _) hr
      exact ((hR _ this).1).symm
    have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      (f := fun r : ℝ => φ (r • (e : Space)))
      (f' := fun r : ℝ => fderiv ℝ φ (r • (e : Space)) (e : Space))
      (hφ.continuous.comp (continuous_id.smul continuous_const)).continuousWithinAt
      (fun r _ => hline r) hint' htend
    simp only [zero_smul, zero_sub] at key
    rw [← key]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    have hr' : 0 < r := hr
    rw [coulombForce_smul_unit hr' he, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
      (by positivity), one_mul]
  have hall : ∀ e : sphere (0 : Space) 1,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * fderiv ℝ φ (r • (e : Space)) (coulombForce (r • (e : Space)))) =
        -φ 0 := hinner
  simp_rw [hall]
  rw [integral_const, toSphere_real_univ_space, smul_eq_mul]
  ring

end TerminalFieldCoulomb.Potential
