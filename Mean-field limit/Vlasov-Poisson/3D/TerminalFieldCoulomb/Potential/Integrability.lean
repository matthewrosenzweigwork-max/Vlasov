import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic

/-! Integrability of the singular kernels `‖z‖⁻ᵏ` (`k = 1, 2`) against compactly supported
continuous functions (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal

/-- The radius-`R` truncation of `‖z‖⁻ᵏ` is integrable on `ℝ³` for `k ≤ 2`. -/
theorem integrable_truncInvPow {k : ℕ} (hk : k ≤ 2) (R : ℝ) :
    Integrable (fun z : Space => (Iio R).indicator (fun r : ℝ => (r ^ k)⁻¹) ‖z‖) := by
  rw [integrable_fun_norm_space]
  have h1 : IntegrableOn (fun r : ℝ => r ^ (2 - k)) (Ioc 0 (max R 0)) :=
    (continuous_pow (2 - k)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r : ℝ => (Ioo 0 R).indicator (fun r => r ^ (2 - k)) r) (Ioi 0) := by
    have : IntegrableOn (fun r : ℝ => r ^ (2 - k)) (Ioo 0 R) := by
      refine h1.mono_set ?_
      intro r hr
      exact ⟨hr.1, hr.2.le.trans (le_max_left _ _)⟩
    exact (this.integrable_indicator measurableSet_Ioo).integrableOn
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  by_cases h : r < R
  · have hr' : r ∈ Ioo 0 R := ⟨hr0, h⟩
    simp only [Set.indicator_of_mem hr', Set.indicator_of_mem (show r ∈ Iio R from h)]
    rw [smul_eq_mul, pow_sub₀ _ hr0.ne' hk]
  · have hr' : r ∉ Ioo 0 R := fun h' => h h'.2
    simp [Set.indicator_of_notMem hr', Set.indicator_of_notMem (show r ∉ Iio R from h)]

/-- `y ↦ ‖x - y‖⁻ᵏ g(y)` is integrable for continuous compactly supported `g`, `k ≤ 2`. -/
theorem integrable_inv_pow_mul {k : ℕ} (hk : k ≤ 2) {g : Space → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (x : Space) :
    Integrable (fun y => (‖x - y‖ ^ k)⁻¹ * g y) := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨R0, hR0⟩ := hc.isBounded.subset_closedBall (0 : Space)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set R' : ℝ := ‖x‖ + R0 + 1 with hR'
  have hI : Integrable (fun y : Space => M *
      (Iio R').indicator (fun r : ℝ => (r ^ k)⁻¹) ‖x - y‖) :=
    ((integrable_truncInvPow hk R').comp_sub_left x).const_mul M
  refine hI.mono' (by fun_prop) (Filter.Eventually.of_forall (fun y => ?_))
  by_cases hy : y ∈ tsupport g
  · have h1 : ‖y‖ ≤ R0 := by simpa using hR0 hy
    have h2 : ‖x - y‖ < R' := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < R' := by rw [hR']; linarith
    rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Iio R' from h2), norm_mul, norm_inv, norm_pow,
      norm_norm]
    have h3 := mul_le_mul_of_nonneg_left (hM y) (by positivity : 0 ≤ (‖x - y‖ ^ k)⁻¹)
    linarith
  · rw [image_eq_zero_of_notMem_tsupport hy]
    simp only [mul_zero, norm_zero]
    refine mul_nonneg hM0 ?_
    by_cases h : ‖x - y‖ ∈ Iio R'
    · rw [Set.indicator_of_mem h]; positivity
    · rw [Set.indicator_of_notMem h]

/-- `y ↦ ‖x - y‖⁻ᵏ` is locally integrable for `k ≤ 2`. -/
theorem locallyIntegrable_inv_pow {k : ℕ} (hk : k ≤ 2) (x : Space) :
    LocallyIntegrable (fun y : Space => (‖x - y‖ ^ k)⁻¹) := by
  intro c
  refine ⟨ball c 1, ball_mem_nhds c one_pos, ?_⟩
  have h := ((integrable_truncInvPow hk (‖x - c‖ + 1)).comp_sub_left x).integrableOn
    (s := ball c 1)
  refine h.congr_fun (fun y hy => ?_) measurableSet_ball
  have hy' : dist y c < 1 := hy
  have : ‖x - y‖ < ‖x - c‖ + 1 := by
    calc ‖x - y‖ = ‖(x - c) + (c - y)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖c - y‖ := norm_add_le _ _
      _ < ‖x - c‖ + 1 := by
        have hcy : ‖c - y‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hy'
        linarith
  simp [Set.indicator_of_mem (show ‖x - y‖ ∈ Iio (‖x - c‖ + 1) from this)]

theorem measurable_coulombForce' : Measurable coulombForce := by
  unfold coulombForce
  fun_prop

/-- The Coulomb force is locally integrable. -/
theorem locallyIntegrable_coulombForce : LocallyIntegrable coulombForce := by
  intro c
  refine ⟨closedBall c 1, closedBall_mem_nhds c one_pos, ?_⟩
  have h := (locallyIntegrable_inv_pow (k := 2) (by norm_num) 0).integrableOn_isCompact
    (isCompact_closedBall c 1)
  refine Integrable.mono' h ?_ ?_
  · exact (measurable_coulombForce' ).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_closedBall).mpr (Filter.Eventually.of_forall (fun t _ => ?_))
    rw [norm_coulombForce]
    simp

end TerminalFieldCoulomb.Potential
