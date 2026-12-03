import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Glassey.Analytic.RadialKernel

/-!
# Smooth cut-off of the Coulomb kernel and its derivative

For `d > 0` let `θ_d(z) = smoothTransition(2‖z‖/d - 1)`; it is `C^∞`, `0` on `‖z‖ ≤ d/2`, `1` on
`‖z‖ ≥ d`, and `‖Dθ_d‖ ≤ B/d` for an absolute `B`.  Put `Φ_d = θ_d K` (smooth on `ℝ³`) and
`k_d = (1 - θ_d) K`.  Then `‖k_d(z)‖ ≤ nearTrunc d z`, and
`‖DΦ_d(z)‖ ≤ (4 + B) ‖z‖⁻³ 1_{‖z‖ ≥ d/2}` (`norm_fderiv_cutKernel_le`).
This is the regularisation used for the classical differentiability of `K * ρ` (Glassey §4.2.5).
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem hasFDerivAt_coulombForce {z : Space} (hz : z ≠ 0) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt coulombForce D z ∧ ‖D‖ ≤ 4 * (‖z‖ ^ 3)⁻¹ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h3 : HasFDerivAt (fun x : Space => ‖x‖ ^ (3 : ℝ))
      (((3 : ℝ) * ‖z‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ z) z := hasFDerivAt_norm_rpow z (by norm_num)
  have hne : ‖z‖ ^ (3 : ℝ) ≠ 0 := by positivity
  have h4 := (hasDerivAt_inv hne).comp_hasFDerivAt z h3
  have h5 := h4.smul (hasFDerivAt_id z)
  have hK : coulombForce = ((fun y : ℝ => y⁻¹) ∘ fun x : Space => ‖x‖ ^ (3 : ℝ)) • id := by
    funext x
    simp [coulombForce]
  rw [← hK] at h5
  refine ⟨_, h5, ?_⟩
  have e3 : ‖z‖ ^ (3 : ℝ) = ‖z‖ ^ 3 := by exact_mod_cast Real.rpow_natCast ‖z‖ 3
  have e1 : ‖z‖ ^ ((3 : ℝ) - 2) = ‖z‖ := by norm_num
  set c : Space →L[ℝ] ℝ := -((‖z‖ ^ (3 : ℝ)) ^ 2)⁻¹ • ((3 : ℝ) * ‖z‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ z
    with hc
  have hcn : ‖c‖ = 3 * (‖z‖ ^ 4)⁻¹ := by
    rw [hc, norm_smul, norm_smul, innerSL_apply_norm, e1, e3, norm_neg, norm_inv,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    field_simp
  calc ‖((fun y : ℝ => y⁻¹) ∘ fun x : Space => ‖x‖ ^ (3 : ℝ)) z • ContinuousLinearMap.id ℝ Space +
        c.smulRight (id z)‖
      ≤ ‖((fun y : ℝ => y⁻¹) ∘ fun x : Space => ‖x‖ ^ (3 : ℝ)) z • ContinuousLinearMap.id ℝ Space‖ +
          ‖c.smulRight (id z)‖ := norm_add_le _ _
    _ ≤ (‖z‖ ^ 3)⁻¹ + 3 * (‖z‖ ^ 3)⁻¹ := by
        gcongr
        · rw [norm_smul]
          simp only [Function.comp, e3, norm_inv, norm_pow, norm_norm]
          calc (‖z‖ ^ 3)⁻¹ * ‖ContinuousLinearMap.id ℝ Space‖ ≤ (‖z‖ ^ 3)⁻¹ * 1 := by
                gcongr; exact ContinuousLinearMap.norm_id_le
            _ = _ := mul_one _
        · rw [ContinuousLinearMap.norm_smulRight_apply, hcn]
          simp only [id]
          field_simp
          rfl
    _ = 4 * (‖z‖ ^ 3)⁻¹ := by ring

/-- The cut-off `θ_d(z) = smoothTransition(2‖z‖/d - 1)`. -/
noncomputable def cutoff (d : ℝ) (z : Space) : ℝ := Real.smoothTransition (2 / d * ‖z‖ - 1)

theorem cutoff_nonneg (d : ℝ) (z : Space) : 0 ≤ cutoff d z := Real.smoothTransition.nonneg _

theorem cutoff_le_one (d : ℝ) (z : Space) : cutoff d z ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_zero {d : ℝ} (hd : 0 < d) {z : Space} (h : ‖z‖ ≤ d / 2) : cutoff d z = 0 := by
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 / d * ‖z‖ ≤ 2 / d * (d / 2) := by gcongr
  have e : 2 / d * (d / 2) = 1 := by field_simp
  linarith

theorem cutoff_eq_one {d : ℝ} (hd : 0 < d) {z : Space} (h : d ≤ ‖z‖) : cutoff d z = 1 := by
  unfold cutoff
  apply Real.smoothTransition.one_of_one_le
  have : 2 / d * d ≤ 2 / d * ‖z‖ := by gcongr
  have e : 2 / d * d = 2 := by field_simp
  linarith

theorem contDiff_cutoff {d : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (cutoff d) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Space) (half_pos hd)] with w hw
    exact cutoff_eq_zero hd (by simpa using (mem_ball_zero_iff.mp hw).le)
  · have h1 : ContDiffAt ℝ 1 (fun w : Space => ‖w‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiffAt ℝ 1 (fun w : Space => 2 / d * ‖w‖ - 1) z :=
      (h1.const_smul (2 / d)).sub contDiffAt_const
    exact (Real.smoothTransition.contDiff.contDiffAt (n := 1)).comp z h2

/-- The derivative of the transition function is bounded (absolute constant). -/
theorem exists_lipschitz_smoothTransition :
    ∃ B : ℝ≥0, LipschitzWith B Real.smoothTransition := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun x hx => ?_)
    rcases not_and_or.mp (fun h => hx h : ¬ (0 ≤ x ∧ x ≤ 1)) with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hsupp
  refine ⟨Real.toNNReal B, lipschitzWith_of_nnnorm_deriv_le hd (fun x => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hB x).trans (le_max_left _ _)

/-- Absolute Lipschitz constant of the transition function. -/
noncomputable def cutLip : ℝ≥0 := Classical.choose exists_lipschitz_smoothTransition

theorem lipschitzWith_cutLip : LipschitzWith cutLip Real.smoothTransition :=
  Classical.choose_spec exists_lipschitz_smoothTransition

theorem lipschitzWith_cutoff {d : ℝ} (hd : 0 < d) :
    LipschitzWith (cutLip * Real.toNNReal (2 / d)) (cutoff d) := by
  refine LipschitzWith.of_dist_le_mul (fun z w => ?_)
  have h1 := lipschitzWith_cutLip.dist_le_mul (2 / d * ‖z‖ - 1) (2 / d * ‖w‖ - 1)
  unfold cutoff
  refine h1.trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cutLip.coe_nonneg
  rw [Real.dist_eq, dist_eq_norm, show 2 / d * ‖z‖ - 1 - (2 / d * ‖w‖ - 1) = 2 / d * (‖z‖ - ‖w‖) by ring,
    abs_mul, abs_of_pos (by positivity : 0 < 2 / d)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact abs_norm_sub_norm_le z w

theorem norm_fderiv_cutoff_le {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖fderiv ℝ (cutoff d) z‖ ≤ (2 * cutLip) / d := by
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_cutoff hd)
  refine this.trans (le_of_eq ?_)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  field_simp

theorem fderiv_cutoff_eq_zero_of_gt {d : ℝ} (hd : 0 < d) {z : Space} (h : d < ‖z‖) :
    fderiv ℝ (cutoff d) z = 0 := by
  have : cutoff d =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
    exact cutoff_eq_one hd (le_of_lt hw)
  rw [this.fderiv_eq]; simp

theorem fderiv_cutoff_eq_zero_of_lt {d : ℝ} (hd : 0 < d) {z : Space} (h : ‖z‖ < d / 2) :
    fderiv ℝ (cutoff d) z = 0 := by
  have : cutoff d =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact cutoff_eq_zero hd (le_of_lt hw)
  rw [this.fderiv_eq]; simp

/-- The smooth part `Φ_d = θ_d K` of the kernel. -/
noncomputable def cutKernel (d : ℝ) (z : Space) : Space := cutoff d z • coulombForce z

/-- The singular part `k_d = (1 - θ_d) K` of the kernel (supported in `‖z‖ ≤ d`). -/
noncomputable def innerKernel (d : ℝ) (z : Space) : Space := (1 - cutoff d z) • coulombForce z

theorem coulombForce_eq_inner_add_cut (d : ℝ) (z : Space) :
    coulombForce z = innerKernel d z + cutKernel d z := by
  unfold innerKernel cutKernel
  rw [← add_smul]; simp

theorem norm_innerKernel_le {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖innerKernel d z‖ ≤ nearTrunc d z := by
  unfold innerKernel nearTrunc
  rw [norm_smul, norm_coulombForce]
  by_cases h : ‖z‖ ≤ d
  · rw [Set.indicator_of_mem (show ‖z‖ ∈ Iic d from h)]
    have h0 : 0 ≤ 1 - cutoff d z := by linarith [cutoff_le_one d z]
    have h1 : 1 - cutoff d z ≤ 1 := by linarith [cutoff_nonneg d z]
    rw [Real.norm_of_nonneg h0]
    calc (1 - cutoff d z) * (‖z‖ ^ 2)⁻¹ ≤ 1 * (‖z‖ ^ 2)⁻¹ := by gcongr
      _ = _ := one_mul _
  · have h' : d < ‖z‖ := not_le.mp h
    rw [Set.indicator_of_notMem (show ‖z‖ ∉ Iic d from h), cutoff_eq_one hd h'.le]
    simp

theorem contDiff_cutKernel_aux {d : ℝ} (hd : 0 < d) (z : Space) :
    HasFDerivAt (cutKernel d) (fderiv ℝ (cutKernel d) z) z := by
  have hdiff : DifferentiableAt ℝ (cutKernel d) z := by
    by_cases hz : ‖z‖ < d / 2
    · have : cutKernel d =ᶠ[𝓝 z] fun _ => (0 : Space) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
        simp [cutKernel, cutoff_eq_zero hd (le_of_lt hw)]
      exact (differentiableAt_const (0 : Space)).congr_of_eventuallyEq this
    · have hz0 : z ≠ 0 := by
        intro h; subst h; simp at hz; linarith
      obtain ⟨D, hD, -⟩ := hasFDerivAt_coulombForce hz0
      exact (((contDiff_cutoff hd).differentiable (by norm_num)) z).smul hD.differentiableAt
  exact hdiff.hasFDerivAt

theorem norm_fderiv_cutKernel_le {d : ℝ} (hd : 0 < d) (z : Space) :
    ‖fderiv ℝ (cutKernel d) z‖ ≤
      (4 + 2 * cutLip) * (Ici (d / 2)).indicator (fun r : ℝ => (r ^ 3)⁻¹) ‖z‖ := by
  by_cases hz : ‖z‖ < d / 2
  · have : cutKernel d =ᶠ[𝓝 z] fun _ => (0 : Space) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      simp [cutKernel, cutoff_eq_zero hd (le_of_lt hw)]
    rw [this.fderiv_eq, Set.indicator_of_notMem (show ‖z‖ ∉ Ici (d / 2) from not_le.mpr hz)]
    simp
  · have hz' : d / 2 ≤ ‖z‖ := not_lt.mp hz
    rw [Set.indicator_of_mem (show ‖z‖ ∈ Ici (d / 2) from hz')]
    have hn : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hd) hz'
    have hz0 : z ≠ 0 := norm_pos_iff.mp hn
    obtain ⟨D, hD, hDn⟩ := hasFDerivAt_coulombForce hz0
    have hθ : HasFDerivAt (cutoff d) (fderiv ℝ (cutoff d) z) z :=
      (((contDiff_cutoff hd).differentiable (by norm_num)) z).hasFDerivAt
    have hprod := hθ.smul hD
    have hfd : fderiv ℝ (cutKernel d) z =
        cutoff d z • D + (fderiv ℝ (cutoff d) z).smulRight (coulombForce z) := by
      have : cutKernel d = cutoff d • coulombForce := rfl
      rw [this]; exact hprod.fderiv
    rw [hfd]
    have hpos : 0 ≤ (‖z‖ ^ 3)⁻¹ := by positivity
    have h1 : ‖cutoff d z • D‖ ≤ 4 * (‖z‖ ^ 3)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg d z)]
      calc cutoff d z * ‖D‖ ≤ 1 * (4 * (‖z‖ ^ 3)⁻¹) :=
            mul_le_mul (cutoff_le_one d z) hDn (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 : ‖(fderiv ℝ (cutoff d) z).smulRight (coulombForce z)‖ ≤ 2 * cutLip * (‖z‖ ^ 3)⁻¹ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_coulombForce]
      by_cases hzd : d < ‖z‖
      · rw [fderiv_cutoff_eq_zero_of_gt hd hzd]
        simp only [norm_zero, zero_mul]
        positivity
      · have hzd' : ‖z‖ ≤ d := not_lt.mp hzd
        have := norm_fderiv_cutoff_le hd z
        calc ‖fderiv ℝ (cutoff d) z‖ * (‖z‖ ^ 2)⁻¹ ≤ (2 * cutLip / d) * (‖z‖ ^ 2)⁻¹ := by gcongr
          _ ≤ (2 * cutLip / ‖z‖) * (‖z‖ ^ 2)⁻¹ := by
              gcongr
          _ = 2 * cutLip * (‖z‖ ^ 3)⁻¹ := by field_simp
    calc _ ≤ ‖cutoff d z • D‖ + ‖(fderiv ℝ (cutoff d) z).smulRight (coulombForce z)‖ := norm_add_le _ _
      _ ≤ (4 + 2 * cutLip) * (‖z‖ ^ 3)⁻¹ := by linarith

theorem contDiffAt_coulombForce' {z : Space} (hz : z ≠ 0) : ContDiffAt ℝ 1 coulombForce z := by
  unfold coulombForce
  have h1 : ContDiffAt ℝ 1 (fun w : Space => ‖w‖) z := contDiffAt_norm ℝ hz
  have h2 : ‖z‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 hz)
  exact ((h1.pow 3).inv h2).smul contDiffAt_id

theorem contDiff_cutKernel {d : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (cutKernel d) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < d / 2
  · have : cutKernel d =ᶠ[𝓝 z] fun _ => (0 : Space) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      simp [cutKernel, cutoff_eq_zero hd (le_of_lt hw)]
    exact (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq this
  · have hz0 : z ≠ 0 := by
      intro h; subst h; simp at hz; linarith
    exact (contDiff_cutoff hd).contDiffAt.smul (contDiffAt_coulombForce' hz0)

end TerminalFieldCoulomb.Glassey.Analytic
