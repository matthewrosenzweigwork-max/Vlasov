import Mathlib
import TerminalFieldCoulomb.Cube.NewtonOriginB

/-!
# `newton_fundamental_solution`, clause (b): integration by parts for test functions vanishing at `0`
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem continuous_thC (ε : ℝ) : Continuous (thC ε) :=
  contDiff_sC.continuous.comp (continuous_norm.div_const ε)

theorem thC_nonneg (ε : ℝ) (x : Space) : 0 ≤ thC ε x := sC_nonneg _
theorem thC_le_one (ε : ℝ) (x : Space) : thC ε x ≤ 1 := sC_le_one _

theorem measurable_Kc (w : Space) : Measurable (Kc w) := by
  unfold Kc coulombForce; fun_prop

theorem fderiv_thC_of_lt {ε : ℝ} (hε : 0 < ε) {x : Space} (hx : ‖x‖ < ε) : fderiv ℝ (thC ε) x = 0 := by
  have : thC ε =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    apply thC_of_le hε
    rw [mem_ball, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa [add_comm] using norm_le_insert' y x
      _ ≤ ε := by linarith
  rw [this.fderiv_eq]; simp

theorem ibp_C1c {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (h0 : ψ 0 = 0)
    (v w : Space) :
    ∫ x, Kc w x * fderiv ℝ ψ x v = -∫ x, dKc v w x * ψ x := by
  have hdψ : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv one_ne_zero
  have hdψv : Continuous (fun x => fderiv ℝ ψ x v) := hdψ.clm_apply continuous_const
  have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x) := hc.fderiv (𝕜 := ℝ)
  have hdcv : HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
    hdc.comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
  have hψc : Continuous ψ := hψ.continuous
  -- the identity for each ε
  have hEq : ∀ ε : ℝ, 0 < ε →
      (∫ x, Kc w x * (thC ε x * fderiv ℝ ψ x v)) + (∫ x, Kc w x * (ψ x * fderiv ℝ (thC ε) x v)) =
        -∫ x, dKc v w x * (thC ε x * ψ x) := by
    intro ε hε
    have hθ := contDiff_thC hε
    have hθ1 : ContDiff ℝ 1 (thC ε) := hθ.of_le (by exact_mod_cast le_top)
    have hθc : Continuous (fun x => fderiv ℝ (thC ε) x v) :=
      ((hθ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hψε : ContDiff ℝ 1 (fun x => thC ε x * ψ x) := hθ1.mul hψ
    have hcε : HasCompactSupport (fun x => thC ε x * ψ x) := hc.mul_left
    have hz : ∀ x : Space, ‖x‖ < ε → thC ε x * ψ x = 0 := fun x hx => by
      simp [thC_of_le hε hx.le]
    have key := ibp_away hψε hcε hε hz v w
    have hprod : ∀ x, fderiv ℝ (fun y => thC ε y * ψ y) x v =
        thC ε x * fderiv ℝ ψ x v + ψ x * fderiv ℝ (thC ε) x v := by
      intro x
      rw [show (fun y => thC ε y * ψ y) = thC ε * ψ from rfl]
      rw [((hθ.differentiable (by simp) x).hasFDerivAt.mul
        ((hψ.differentiable one_ne_zero x).hasFDerivAt)).fderiv]
      simp
    simp only [hprod, mul_add] at key
    have i1 : Integrable (fun x => Kc w x * (thC ε x * fderiv ℝ ψ x v)) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · refine continuous_of_vanish hε (fun x hx => by simp [thC_of_le hε hx.le]) (fun x hx => ?_)
        exact (continuousAt_Kc w hx).mul (((continuous_thC ε).mul hdψv).continuousAt)
      · exact (hdcv.mul_left (f := thC ε)).mul_left (f := Kc w)
    have i2 : Integrable (fun x => Kc w x * (ψ x * fderiv ℝ (thC ε) x v)) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · refine continuous_of_vanish hε (fun x hx => by simp [fderiv_thC_of_lt hε hx]) (fun x hx => ?_)
        exact (continuousAt_Kc w hx).mul ((hψc.mul hθc).continuousAt)
      · exact (hc.mul_right (f' := fun x => fderiv ℝ (thC ε) x v)).mul_left (f := Kc w)
    rw [integral_add i1 i2] at key
    rw [key]
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hne : ∀ᵐ x : Space, x ≠ 0 := by simpa using Measure.ae_ne (volume : Measure Space) (0 : Space)
  have hT1 : Tendsto (fun ε : ℝ => ∫ x, Kc w x * (thC ε x * fderiv ℝ ψ x v)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, Kc w x * fderiv ℝ ψ x v)) := by
    have hg := integrable_inv_pow_mul (k := 2) (by norm_num)
      (g := fun x => ‖fderiv ℝ ψ x v‖) hdψv.norm hdcv.norm 0
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖w‖ * ((‖0 - x‖ ^ 2)⁻¹ * ‖fderiv ℝ ψ x v‖))
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_)
      (hg.const_mul _) ?_
    · exact ((measurable_Kc w).mul ((continuous_thC ε).measurable.mul hdψv.measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (thC_nonneg ε x), zero_sub, norm_neg,
        Real.norm_eq_abs (fderiv ℝ ψ x v)]
      calc |Kc w x| * (thC ε x * |fderiv ℝ ψ x v|) ≤ (‖w‖ * (‖x‖ ^ 2)⁻¹) * (1 * |fderiv ℝ ψ x v|) := by
            exact mul_le_mul (abs_Kc_le w x) (mul_le_mul_of_nonneg_right (thC_le_one ε x) (abs_nonneg _))
              (mul_nonneg (thC_nonneg ε x) (abs_nonneg _)) (by positivity)
        _ = ‖w‖ * ((‖x‖ ^ 2)⁻¹ * |fderiv ℝ ψ x v|) := by ring
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx0)] with ε hε
      rw [thC_of_ge hε.1 (by linarith [hε.2]), one_mul]
  have hT3 : Tendsto (fun ε : ℝ => ∫ x, dKc v w x * (thC ε x * ψ x)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, dKc v w x * ψ x)) := by
    obtain ⟨Φ, hΦ, hbd⟩ := exists_dom_dKc hψ hc h0 v w
    refine tendsto_integral_filter_of_dominated_convergence Φ
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_)
      hΦ ?_
    · exact ((measurable_dKc v w).mul ((continuous_thC ε).measurable.mul hψc.measurable)).aestronglyMeasurable
    · have : dKc v w x * (thC ε x * ψ x) = thC ε x * (dKc v w x * ψ x) := by ring
      rw [this, norm_mul, Real.norm_of_nonneg (thC_nonneg ε x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (thC_le_one ε x)).trans (hbd x)
    · filter_upwards [hne] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx0)] with ε hε
      rw [thC_of_ge hε.1 (by linarith [hε.2]), one_mul]
  obtain ⟨K, hK0, hK⟩ := T2_bound hψ hc h0 v w
  have hT2 : Tendsto (fun ε : ℝ => ∫ x, Kc w x * (ψ x * fderiv ℝ (thC ε) x v)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.mono hpos fun ε hε => hK ε hε) ?_
    have : Tendsto (fun ε : ℝ => K * ε) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim := tendsto_nhds_unique_of_eventuallyEq (hT1.add hT2) hT3.neg (Eventually.mono hpos hEq)
  linarith

end TerminalFieldCoulomb.Cube
