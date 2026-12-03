import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce

/-! Radial integration in `Space = ℝ³` (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric

/-- Polar-coordinates formula in `ℝ³`: `∫ f(‖x‖) dx = 4π ∫₀^∞ r² f(r) dr`. -/
theorem integral_fun_norm_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    ∫ x : Space, f ‖x‖ = (4 * Real.pi) • ∫ r in Ioi (0 : ℝ), r ^ 2 • f r := by
  have h := integral_fun_norm_addHaar (volume : Measure Space) f
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [h, h3]
  have hv : (volume : Measure Space).real (ball (0 : Space) 1) = 4 / 3 * Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hv]
  rw [← smul_assoc, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- Integrability in polar coordinates. -/
theorem integrable_fun_norm_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} :
    Integrable (fun x : Space => f ‖x‖) ↔
      IntegrableOn (fun r : ℝ => r ^ 2 • f r) (Ioi (0 : ℝ)) := by
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  have := integrable_fun_norm_addHaar (volume : Measure Space) (f := f)
  rw [h3] at this
  simpa using this

/-- The norm of the Coulomb force is `‖z‖⁻²`. -/
theorem norm_coulombForce (z : Space) : ‖coulombForce z‖ = (‖z‖ ^ 2)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, coulombForce]
  · have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    unfold coulombForce
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- The singular part of `‖K‖`, truncated to the unit ball, as a function of the norm. -/
noncomputable def nearKernel (z : Space) : ℝ :=
  (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖z‖

theorem nearKernel_nonneg (z : Space) : 0 ≤ nearKernel z := by
  unfold nearKernel
  exact Set.indicator_nonneg (fun r _ => by positivity) _

theorem nearKernel_aux_eq {r : ℝ} (hr : 0 < r) :
    r ^ 2 • (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) r =
      (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) r := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  by_cases h1 : r < 1
  · simp [Set.indicator, h1, hr0, hr]
  · simp [Set.indicator, h1]

theorem integrableOn_nearKernel_aux :
    IntegrableOn (fun r : ℝ => r ^ 2 • (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) r)
      (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) := integrableOn_const (by simp)
  have h2 := (h.integrable_indicator measurableSet_Ioo).integrableOn (s := Ioi 0)
  exact h2.congr_fun (fun r hr => (nearKernel_aux_eq hr).symm) measurableSet_Ioi

theorem integrable_nearKernel : Integrable nearKernel :=
  integrable_fun_norm_space.mpr integrableOn_nearKernel_aux

theorem integral_nearKernel : ∫ z, nearKernel z = 4 * Real.pi := by
  unfold nearKernel
  rw [integral_fun_norm_space (fun r => (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) r)]
  have : ∫ r in Ioi (0 : ℝ), r ^ 2 • (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) r = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => nearKernel_aux_eq hr)]
    rw [integral_indicator measurableSet_Ioo]
    simp [Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioi]
  rw [this]
  simp

end TerminalFieldCoulomb.Potential
