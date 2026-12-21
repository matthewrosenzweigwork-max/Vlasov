module

public import KineticRiesz.Pro.MainCSameVolumes

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


variable {d : ℕ} {r τ δ : ℝ}

theorem speed_split (hδ : δ < 1) (hr : 0 < r) (ht : 0 < τ) (v : Pos d) :
    ‖v‖ₑ⁻¹ ≤ ENNReal.ofReal (τ/r) +
      ENNReal.ofReal ((r/τ)^(1-δ)) * ‖v‖ₑ^(-(2-δ)) := by
  by_cases h : ‖v‖ₑ⁻¹ ≤ ENNReal.ofReal (τ/r)
  · exact le_add_right h
  refine le_add_left ?_
  have hv : ‖v‖ₑ ≤ ENNReal.ofReal (r/τ) := by
    have he := ENNReal.inv_le_inv.mpr (le_of_not_ge h)
    rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity),inv_div] at he
    exact he
  by_cases hz : ‖v‖ₑ = 0
  · rw [hz, ENNReal.zero_rpow_of_neg (by linarith : -(2-δ) < 0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hle := ENNReal.rpow_le_rpow hv (sub_nonneg.mpr hδ.le)
  rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
  exact le_trans (le_of_eq (by
    rw [← ENNReal.rpow_add _ _ hz (enorm_ne_top),show 1-δ + -(2-δ) = -1 by ring,
      ENNReal.rpow_neg_one])) (mul_le_mul' hle le_rfl)

#print axioms speed_split

end KineticRiesz.Pro.MainC
