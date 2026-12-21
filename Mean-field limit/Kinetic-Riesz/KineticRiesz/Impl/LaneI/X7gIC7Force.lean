module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.rieszForce
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.spatialDensity
public import KineticRiesz.Impl.LaneE.SingIBP
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# X7g IC.7a, the force of one slice

For a `C¹_c` mass-one spatial density `ρ` with `E = K_s ⋆ ρ` and `|K_s(y)| ≤ 1 + |y|^{-3}` (`0 < s ≤ 2`):
`∫ ρ |E| ≤ 1 + ∬ ρ(x) ρ(y) |x-y|^{-3}`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC7Force

open MeasureTheory KineticRiesz
open scoped ENNReal

/-- `|K_s(y)| ≤ 1 + |y|^{-3}` for `0 < s ≤ 2`. -/
theorem norm_rieszForce_le {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (y : Pos d) :
    ‖rieszForce s y‖ ≤ 1 + ‖y‖ ^ (-3 : ℝ) := by
  have hnn : 0 ≤ ‖y‖ ^ (-3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hy : y = 0
  · subst hy
    simp [rieszForce]
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hK : ‖rieszForce s y‖ = ‖y‖ ^ (-(s + 1)) := by
    unfold rieszForce
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    have h1 : ‖y‖ ^ (-(s + 1)) = (‖y‖ ^ (s + 2))⁻¹ * ‖y‖ := by
      rw [← Real.rpow_neg hr.le, show -(s + 1) = -(s + 2) + 1 by ring,
        Real.rpow_add hr, Real.rpow_one]
    rw [h1]
  rw [hK]
  by_cases h1 : 1 ≤ ‖y‖
  · have : ‖y‖ ^ (-(s + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    linarith
  · have h1' : ‖y‖ ≤ 1 := (not_le.1 h1).le
    have : ‖y‖ ^ (-(s + 1)) ≤ ‖y‖ ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1' (by linarith)
    linarith

theorem force_slice {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (hsd : s + 1 < d) {φ : Phase d → ℝ}
    (hρ : ContDiff ℝ 1 (spatialDensity φ)) (hρc : HasCompactSupport (spatialDensity φ))
    (hρ0 : ∀ x, 0 ≤ spatialDensity φ x) (hmass : ∫⁻ x, ENNReal.ofReal (spatialDensity φ x) = 1) :
    ∫⁻ x, ENNReal.ofReal (spatialDensity φ x * ‖rieszFieldSmooth s φ x‖) ≤
      1 + ∫⁻ x : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal
        (spatialDensity φ x * spatialDensity φ y * ‖x - y‖ ^ (-3 : ℝ)) := by
  set ρ : Pos d → ℝ := spatialDensity φ with hρdef
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hu : Measurable fun x => ENNReal.ofReal (ρ x) := ENNReal.measurable_ofReal.comp hρm
  -- the inner integral
  set I : Pos d → ℝ≥0∞ := fun x => ∫⁻ z, ENNReal.ofReal (ρ z) * ENNReal.ofReal (‖x - z‖ ^ (-3 : ℝ))
    with hI
  have hE : ∀ x, ‖rieszFieldSmooth s φ x‖ₑ ≤ 1 + I x := by
    intro x
    rw [KineticRiesz.Impl.LaneE.SingIBP.rieszFieldSmooth_eq_integral hs0.le hsd hρ hρc x]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hpt : ∀ y : Pos d, ‖ρ (x - y) • rieszForce s y‖ₑ ≤
        ENNReal.ofReal (ρ (x - y)) + ENNReal.ofReal (ρ (x - y)) * ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) := by
      intro y
      rw [enorm_smul, Real.enorm_eq_ofReal (hρ0 _), ← ofReal_norm (rieszForce s y)]
      calc ENNReal.ofReal (ρ (x - y)) * ENNReal.ofReal ‖rieszForce s y‖
          ≤ ENNReal.ofReal (ρ (x - y)) * ENNReal.ofReal (1 + ‖y‖ ^ (-3 : ℝ)) :=
            by gcongr; exact norm_rieszForce_le hs0 hs2 y
        _ = _ := by
            rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one,
              mul_add, mul_one]
    refine (lintegral_mono hpt).trans ?_
    have hm1 : Measurable fun y : Pos d => ENNReal.ofReal (ρ (x - y)) :=
      ENNReal.measurable_ofReal.comp (hρm.comp (measurable_const.sub measurable_id))
    rw [lintegral_add_left hm1]
    have e1 : ∫⁻ y : Pos d, ENNReal.ofReal (ρ (x - y)) = 1 := by
      rw [lintegral_sub_left_eq_self (μ := (volume : Measure (Pos d))) (fun z => ENNReal.ofReal (ρ z)) x, hmass]
    have e2 : ∫⁻ y : Pos d, ENNReal.ofReal (ρ (x - y)) * ENNReal.ofReal (‖y‖ ^ (-3 : ℝ)) = I x := by
      have := lintegral_sub_left_eq_self (μ := (volume : Measure (Pos d)))
        (fun z : Pos d => ENNReal.ofReal (ρ z) * ENNReal.ofReal (‖x - z‖ ^ (-3 : ℝ))) x
      rw [hI]
      simp only [sub_sub_cancel] at this
      exact this
    rw [e1, e2]
  have hpt : ∀ x, ENNReal.ofReal (ρ x * ‖rieszFieldSmooth s φ x‖) ≤
      ENNReal.ofReal (ρ x) + ENNReal.ofReal (ρ x) * I x := by
    intro x
    rw [ENNReal.ofReal_mul (hρ0 x), ofReal_norm]
    calc ENNReal.ofReal (ρ x) * ‖rieszFieldSmooth s φ x‖ₑ ≤ ENNReal.ofReal (ρ x) * (1 + I x) := by
          gcongr
          exact hE x
      _ = ENNReal.ofReal (ρ x) + ENNReal.ofReal (ρ x) * I x := by rw [mul_add, mul_one]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hu, hmass]
  refine add_le_add le_rfl (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [hI]
  simp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hρ0 x) (hρ0 z)), ENNReal.ofReal_mul (hρ0 x)]
  ring

end KineticRiesz.Impl.LaneI.X7gIC7Force
