module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICLowForce
public import KineticRiesz.Impl.LaneI.X7gIC7Force

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Metric KineticRiesz
open KineticRiesz.Impl.LaneI.X7gIC7Force
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Spatial force decomposition at a fixed time. The low part uses the slab envelope before
applying the inverse-cube majorant to the remaining high part. -/
theorem force_split {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (hsd : s + 1 < (d : ℝ))
    {φ : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity φ)) (hρc : HasCompactSupport (spatialDensity φ))
    (hρ0 : ∀ x, 0 ≤ spatialDensity φ x)
    {G₀ G₁ : Pos d → ℝ≥0∞} (hm₀ : Measurable G₀) (hm₁ : Measurable G₁)
    (hSplit : ∀ y, ENNReal.ofReal (spatialDensity φ y) = G₀ y + G₁ y)
    (hmass₀ : ∫⁻ y, G₀ y ≤ 1) (hmass₁ : ∫⁻ y, G₁ y ≤ 1)
    {C : ℝ≥0∞} {L : ℝ} (hL : 1 ≤ L)
    (hD : ∀ y, G₀ y ≤ C * ENNReal.ofReal (L ^ d))
    (x : Pos d) :
    ‖rieszFieldSmooth s φ x‖ₑ ≤
      (C * (∫⁻ y in ball (0 : Pos d) 1, ‖rieszForce s y‖ₑ) + 1) *
          ENNReal.ofReal (L ^ (3 : ℝ)) + 1 +
        ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G₁ y := by
  have hKm : Measurable (rieszForce (d := d) s) := by
    unfold rieszForce
    exact (measurable_norm.pow_const _).inv.smul measurable_id
  have hKx : Measurable (fun y : Pos d => ‖rieszForce s (x-y)‖ₑ) := (hKm.comp (measurable_const.sub measurable_id : Measurable fun y : Pos d => x - y)).enorm
  rw [KineticRiesz.Impl.LaneE.SingIBP.rieszFieldSmooth_eq_integral hs0.le hsd hρ hρc x]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [enorm_smul, Real.enorm_eq_ofReal (hρ0 _)]
  have hsub : (∫⁻ y, ENNReal.ofReal (spatialDensity φ (x - y)) * ‖rieszForce s y‖ₑ) =
      ∫⁻ y, ‖rieszForce s (x - y)‖ₑ * ENNReal.ofReal (spatialDensity φ y) := by
    have he := lintegral_sub_left_eq_self (μ := (volume : Measure (Pos d)))
      (fun z => ‖rieszForce s (x - z)‖ₑ * ENNReal.ofReal (spatialDensity φ z)) x
    simpa only [sub_sub_cancel, mul_comm] using he
  rw [hsub]
  simp_rw [hSplit, mul_add]
  have hA : Measurable (fun y : Pos d => ‖rieszForce s (x-y)‖ₑ * G₀ y) := hKx.mul hm₀
  rw [lintegral_add_left hA]
  have h₀ := low_force_convolution hs0 hs2 hm₀ hmass₀ hL hD x
  have h₁ : (∫⁻ y, ‖rieszForce s (x - y)‖ₑ * G₁ y) ≤
      1 + ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G₁ y := by
    calc ∫⁻ y, ‖rieszForce s (x - y)‖ₑ * G₁ y ≤
        ∫⁻ y, (1 + ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ))) * G₁ y := by
          refine lintegral_mono fun y => mul_le_mul' ?_ le_rfl
          rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_rieszForce_le hs0 hs2 _)
      _ ≤ 1 + ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G₁ y := by
        simp_rw [add_mul, one_mul]
        rw [lintegral_add_left hm₁]
        exact add_le_add_left hmass₁ _
  exact (add_le_add h₀ h₁).trans_eq (by ac_rfl)

end KineticRiesz.Impl.LaneF.ContinuumUltra
