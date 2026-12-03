import Mathlib
import TerminalFieldCoulomb.Cube.NewtonOrigin

/-!
# Radial cutoffs `θ_ε(x) = s(‖x‖/ε)` (tool for clause (b) of `newton_fundamental_solution`)

`s = 0` on `(-∞,1]`, `s = 1` on `[2,∞)`, `s` smooth with `0 ≤ s ≤ 1`.
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- Smooth profile: `0` on `r ≤ 1`, `1` on `r ≥ 2`. -/
noncomputable def sC (r : ℝ) : ℝ := Real.smoothTransition (r - 1)

theorem contDiff_sC : ContDiff ℝ ∞ sC :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem sC_of_le {r : ℝ} (h : r ≤ 1) : sC r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sC_of_ge {r : ℝ} (h : 2 ≤ r) : sC r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem sC_nonneg (r : ℝ) : 0 ≤ sC r := Real.smoothTransition.nonneg _
theorem sC_le_one (r : ℝ) : sC r ≤ 1 := Real.smoothTransition.le_one _

theorem hasDerivAt_sC (r : ℝ) : HasDerivAt sC (deriv sC r) r :=
  ((contDiff_sC.differentiable (by simp)) r).hasDerivAt

theorem deriv_sC_eq_zero {r : ℝ} (h : r < 1 ∨ 2 < r) : deriv sC r = 0 := by
  rcases h with h | h
  · have : sC =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using sC_of_le (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : sC =ᶠ[𝓝 r] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using sC_of_ge (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem continuous_deriv_sC : Continuous (deriv sC) :=
  contDiff_sC.continuous_deriv (by simp)

theorem exists_bound_deriv_sC : ∃ M : ℝ, 0 ≤ M ∧ ∀ r, |deriv sC r| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_deriv_sC.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Icc (1 : ℝ) 2
  · exact (by simpa using hM r hr : |deriv sC r| ≤ M).trans (le_max_left _ _)
  · rw [deriv_sC_eq_zero (by simp only [mem_Icc, not_and_or, not_le] at hr; tauto)]
    simp

theorem integral_Ioi_deriv_sC : ∫ r in Ioi (0 : ℝ), deriv sC r = 1 := by
  have hint : IntegrableOn (deriv sC) (Ioi (0 : ℝ)) := by
    refine (continuous_deriv_sC.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 2)) (fun r hr => ?_)
    exact deriv_sC_eq_zero (by simp only [mem_Icc, not_and_or, not_le] at hr; tauto)
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (m := 1) (f := sC)
    contDiff_sC.continuous.continuousWithinAt (fun r _ => hasDerivAt_sC r) hint
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr using (sC_of_ge hr).symm))
  rw [this, sC_of_le (by norm_num)]; norm_num

/-- The radial cutoff `θ_ε`. -/
noncomputable def thC (ε : ℝ) (x : Space) : ℝ := sC (‖x‖ / ε)

theorem thC_of_le {ε : ℝ} (hε : 0 < ε) {x : Space} (h : ‖x‖ ≤ ε) : thC ε x = 0 :=
  sC_of_le ((div_le_one hε).mpr h)

theorem thC_of_ge {ε : ℝ} (hε : 0 < ε) {x : Space} (h : 2 * ε ≤ ‖x‖) : thC ε x = 1 :=
  sC_of_ge (by rw [le_div_iff₀ hε]; linarith)

theorem hasFDerivAt_thC {ε : ℝ} (hε : 0 < ε) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (thC ε) ((deriv sC (‖x‖ / ε) / ε * ‖x‖⁻¹) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : Space => ‖y‖ / ε) (ε⁻¹ • ((‖x‖⁻¹) • innerSL ℝ x)) x := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_norm' hx).const_mul ε⁻¹
  have h2 := (hasDerivAt_sC (‖x‖ / ε)).comp_hasFDerivAt x h1
  refine h2.congr_fderiv ?_
  ext v
  simp [div_eq_mul_inv]
  ring

theorem contDiff_thC {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (thC ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have : thC ε =ᶠ[𝓝 (0 : Space)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Space) hε] with y hy
      exact thC_of_le hε (mem_ball_zero_iff.mp hy).le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (contDiff_sC.contDiffAt).comp x
      ((contDiffAt_id.norm ℝ hx).div_const ε)

theorem fderiv_thC_apply {ε : ℝ} (hε : 0 < ε) {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ (thC ε) x v = deriv sC (‖x‖ / ε) / ε * ‖x‖⁻¹ * ⟪x, v⟫ := by
  rw [(hasFDerivAt_thC hε hx).fderiv]; simp

end TerminalFieldCoulomb.Cube
