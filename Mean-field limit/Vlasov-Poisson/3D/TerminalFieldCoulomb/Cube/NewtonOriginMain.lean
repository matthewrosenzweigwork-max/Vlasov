import Mathlib
import TerminalFieldCoulomb.Cube.RadialCutoff

/-!
# `newton_fundamental_solution`, clause (b): origin term and principal value
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

theorem integral_radial_space (f : ℝ → ℝ) :
    ∫ x : Space, f ‖x‖ = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure Space) f
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  have hb : (volume : Measure Space).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  rw [h3] at h
  rw [h, hb]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- A bounded measurable radial function vanishing for `r > 2` is integrable on `ℝ³`. -/
theorem integrable_radial_bdd {m : ℝ → ℝ} (hm : Measurable m) {C : ℝ} (hC : ∀ r, |m r| ≤ C)
    (h2 : ∀ r, 2 < r → m r = 0) : Integrable (fun x : Space => m ‖x‖) := by
  have hI : Integrable (Set.indicator (closedBall (0 : Space) 2) (fun _ => C)) :=
    (integrableOn_const (isCompact_closedBall (0 : Space) 2).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine hI.mono' (hm.comp measurable_norm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : ‖x‖ ≤ 2
  · rw [Set.indicator_of_mem (by simpa using hx)]; exact hC _
  · rw [Set.indicator_of_notMem (by simpa using hx), h2 _ (not_le.mp hx)]; simp

/-- The radial bump `β = 1 - θ₁`. -/
noncomputable def betaC (x : Space) : ℝ := 1 - thC 1 x

theorem contDiff_betaC : ContDiff ℝ ∞ betaC := contDiff_const.sub (contDiff_thC one_pos)

theorem betaC_of_le {x : Space} (h : ‖x‖ ≤ 1) : betaC x = 1 := by
  simp [betaC, thC_of_le one_pos h]

theorem betaC_of_ge {x : Space} (h : 2 ≤ ‖x‖) : betaC x = 0 := by
  have := thC_of_ge one_pos (x := x) (by linarith)
  simp [betaC, this]

theorem hasCompactSupport_betaC : HasCompactSupport betaC := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) (fun x hx => ?_)
  exact betaC_of_ge (by simpa using le_of_lt (not_le.mp (by simpa using hx)))

/-- radial profile for the origin term -/
noncomputable def m1 (r : ℝ) : ℝ := -(deriv sC r) * ((max r 1) ^ 4)⁻¹

theorem measurable_m1 : Measurable m1 := by
  unfold m1
  exact (continuous_deriv_sC.measurable.neg).mul
    ((((continuous_id.max continuous_const).pow 4).inv₀ (fun r => pow_ne_zero 4 (ne_of_gt (lt_max_of_lt_right one_pos)))).measurable)

theorem m1_mul_sq (r : ℝ) : r ^ 2 * (m1 r * r ^ 2) = -(deriv sC r) := by
  by_cases hr : r < 1
  · simp [m1, deriv_sC_eq_zero (Or.inl hr)]
  · have h1 : 1 ≤ r := not_lt.mp hr
    have hr0 : r ≠ 0 := by positivity
    simp only [m1, max_eq_left h1]
    field_simp

theorem integral_m1 : ∫ x : Space, m1 ‖x‖ * ‖x‖ ^ 2 = -(4 * Real.pi) := by
  rw [integral_radial_space (fun r => m1 r * r ^ 2)]
  have : ∫ r in Ioi (0 : ℝ), r ^ 2 * (m1 r * r ^ 2) = -1 := by
    simp only [m1_mul_sq]
    rw [integral_neg, integral_Ioi_deriv_sC]
  rw [this]; ring

theorem integrable_m1 : Integrable (fun x : Space => m1 ‖x‖ * ‖x‖ ^ 2) := by
  have hm : Measurable (fun r : ℝ => m1 r * r ^ 2) := measurable_m1.mul (by fun_prop)
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_sC
  refine integrable_radial_bdd (m := fun r => m1 r * r ^ 2) hm (C := M * 4) (fun r => ?_) (fun r hr => ?_)
  · show |m1 r * r ^ 2| ≤ M * 4
    by_cases h : r < 1
    · simp [m1, deriv_sC_eq_zero (Or.inl h)]; positivity
    · by_cases h2 : 2 < r
      · simp [m1, deriv_sC_eq_zero (Or.inr h2)]; positivity
      · have h1 : 1 ≤ r := not_lt.mp h
        have h2' : r ≤ 2 := not_lt.mp h2
        have hr0 : 0 < r := by linarith
        simp only [m1, max_eq_left h1, abs_mul, abs_neg, abs_inv, abs_pow, abs_of_pos hr0]
        have h3 : (r ^ 4)⁻¹ * r ^ 2 ≤ 1 := by
          rw [← div_eq_inv_mul, div_le_one (by positivity)]
          nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 4 by norm_num)]
        have h4 : |deriv sC r| * ((r ^ 4)⁻¹ * r ^ 2) ≤ M * 1 :=
          mul_le_mul (hM r) h3 (by positivity) hM0
        rw [mul_assoc]
        linarith
  · show m1 r * r ^ 2 = 0
    simp [m1, deriv_sC_eq_zero (Or.inr hr)]

/-- **The origin term of the `β` part:** `∫ K^w ∂_vβ = -(4π/3)⟨v,w⟩`. -/
theorem integral_Kc_fderiv_betaC (v w : Space) :
    ∫ x, Kc w x * fderiv ℝ betaC x v = -(4 * Real.pi / 3) * ⟪v, w⟫ := by
  have hae : (fun x : Space => Kc w x * fderiv ℝ betaC x v) =ᵐ[volume]
      fun x => m1 ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫) := by
    have : ∀ᵐ x : Space, x ≠ 0 := by
      have := Measure.ae_ne (volume : Measure Space) (0 : Space) |>.symm
      simpa using Measure.ae_ne (volume : Measure Space) (0 : Space)
    filter_upwards [this] with x hx
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hb : fderiv ℝ betaC x v = -(deriv sC (‖x‖ / 1) / 1 * ‖x‖⁻¹ * ⟪x, v⟫) := by
      have h1 := ((contDiff_thC one_pos).differentiable (by simp) x).hasFDerivAt
      have : betaC = fun y => 1 - thC 1 y := rfl
      rw [this, fderiv_const_sub, ContinuousLinearMap.neg_apply, fderiv_thC_apply one_pos hx]
    rw [hb, Kc_eq]
    by_cases hr : ‖x‖ < 1
    · simp [m1, deriv_sC_eq_zero (Or.inl hr)]
    · have h1 : 1 ≤ ‖x‖ := not_lt.mp hr
      simp only [m1, max_eq_left h1, div_one]
      rw [real_inner_comm w x]
      field_simp
  rw [integral_congr_ae hae]
  change radialBil m1 v w = _
  rw [radialBil_eq measurable_m1 integrable_m1, integral_m1]
  ring

section PV

variable {ε : ℝ}

/-- `g_ε(r) = 1_{r>ε} (1 - s(r))`: the radial profile of `1_{|x|>ε} β`. -/
noncomputable def gE (ε r : ℝ) : ℝ := if ε < r then 1 - sC r else 0

theorem measurable_gE (ε : ℝ) : Measurable (gE ε) :=
  Measurable.ite measurableSet_Ioi (measurable_const.sub contDiff_sC.continuous.measurable)
    measurable_const

theorem abs_gE_le (ε r : ℝ) : |gE ε r| ≤ 1 := by
  unfold gE
  split_ifs
  · rw [abs_of_nonneg (by linarith [sC_le_one r])]; linarith [sC_nonneg r]
  · simp

theorem gE_of_gt {ε r : ℝ} (h : 2 < r) : gE ε r = 0 := by
  unfold gE; split_ifs
  · rw [sC_of_ge h.le]; simp
  · rfl

noncomputable def mk (ε : ℝ) (k : ℕ) (r : ℝ) : ℝ := gE ε r * ((max r ε) ^ k)⁻¹

theorem measurable_mk (ε : ℝ) (hε : 0 < ε) (k : ℕ) : Measurable (mk ε k) := by
  unfold mk
  exact (measurable_gE ε).mul
    ((((continuous_id.max continuous_const).pow k).inv₀
      (fun r => pow_ne_zero k (ne_of_gt (lt_max_of_lt_right hε)))).measurable)

theorem abs_mk_le (hε : 0 < ε) (k : ℕ) (r : ℝ) : |mk ε k r| ≤ (ε ^ k)⁻¹ := by
  unfold mk
  have hm : 0 < max r ε := lt_max_of_lt_right hε
  rw [abs_mul, abs_inv, abs_pow, abs_of_pos hm]
  have h1 : (max r ε ^ k)⁻¹ ≤ (ε ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (le_max_right _ _) k)
  calc |gE ε r| * (max r ε ^ k)⁻¹ ≤ 1 * (ε ^ k)⁻¹ :=
        mul_le_mul (abs_gE_le ε r) h1 (by positivity) zero_le_one
    _ = (ε ^ k)⁻¹ := one_mul _

theorem mk_zero_of_gt (k : ℕ) {r : ℝ} (h : 2 < r) : mk ε k r = 0 := by
  simp [mk, gE_of_gt h]

theorem mk_five_mul_sq (hε : 0 < ε) (r : ℝ) : mk ε 5 r * r ^ 2 = mk ε 3 r := by
  unfold mk
  by_cases h : ε < r
  · have hr : 0 < r := hε.trans h
    simp only [max_eq_left h.le]
    field_simp
  · simp [gE, h]

theorem integrable_mk (hε : 0 < ε) (k : ℕ) : Integrable (fun x : Space => mk ε k ‖x‖) :=
  integrable_radial_bdd (measurable_mk ε hε k) (abs_mk_le hε k) (fun r hr => mk_zero_of_gt k hr)

/-- The principal value of the `β` part vanishes: `∫_{|x|>ε} ∂_vK^w β = 0`. -/
theorem integral_dKc_betaC {ε : ℝ} (hε : 0 < ε) (v w : Space) :
    ∫ x in {x : Space | ε < ‖x‖}, dKc v w x * betaC x = 0 := by
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_norm)]
  have hpt : ∀ x : Space, Set.indicator {x : Space | ε < ‖x‖} (fun x => dKc v w x * betaC x) x =
      ⟪v, w⟫ * mk ε 3 ‖x‖ - 3 * (mk ε 5 ‖x‖ * (⟪x, v⟫ * ⟪x, w⟫)) := by
    intro x
    by_cases h : ε < ‖x‖
    · rw [Set.indicator_of_mem (by simpa using h)]
      simp only [dKc, mk, gE, if_pos h, max_eq_left h.le, betaC, thC, div_one]
      ring
    · rw [Set.indicator_of_notMem (by simpa using h)]
      simp [mk, gE, h]
  simp only [hpt]
  have i3 := integrable_mk hε 3
  have h5 : Integrable (fun x : Space => mk ε 5 ‖x‖ * ‖x‖ ^ 2) := by
    simpa [mk_five_mul_sq hε] using i3
  have i5 := integrable_radial_aux (measurable_mk ε hε 5) h5 v w
  rw [integral_sub (i3.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul]
  have := radialBil_eq (measurable_mk ε hε 5) h5 v w
  unfold radialBil at this
  rw [this]
  simp only [mk_five_mul_sq hε]
  ring

end PV

end TerminalFieldCoulomb.Cube
