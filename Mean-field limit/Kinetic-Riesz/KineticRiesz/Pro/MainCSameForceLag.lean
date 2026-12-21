module

public import KineticRiesz.Pro.MainCSameForce
public import KineticRiesz.Pro.MainCSameVolumes
public import KineticRiesz.Pro.MainCSamePowers

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {s R α : ℝ}

variable {r τ δ : ℝ} {C A : ℝ≥0∞} {F : Phase d → ℝ≥0∞} {y : Pos d}

theorem lag_force {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel y C α)
    (hχ : d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-y‖ → kernel x = 0) (hF : HitMass d F A r τ 0)
    (hd : 2 ≤ d) (hg : SameGap d α δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1) :
    let J := ∫⁻ z, kernel z.1 * F z
    let B := diagConst C A * ENNReal.ofReal (sameRate r τ α δ)
    J ≤ B ∧ ENNReal.ofReal (τ/r) * J ≤ B := by
  intro J B
  rcases le_total τ r with h|h
  · have hj : J ≤ B := (diag_short hK hF hr hr1).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (short_pow hg hr hr1 ht h)))
    exact ⟨hj,(mul_le_of_le_one_left' (show ENNReal.ofReal (τ/r) ≤ 1 by
      simpa using ENNReal.ofReal_le_ofReal ((div_le_one hr).mpr h))).trans hj⟩
  have hj : ENNReal.ofReal (τ/r) * J ≤ B := by
    have step (M : ℝ) (hm : J ≤ diagConst C A * ENNReal.ofReal M)
        (hp : τ/r * M ≤ sameRate r τ α δ) : ENNReal.ofReal (τ/r) * J ≤ B := by
      refine (mul_le_mul' le_rfl hm).trans ?_
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp)
    rcases eq_or_lt_of_le hd with h2|h3
    · have hR : 0 < r^(0.46:ℝ) := by positivity
      exact step _ (diag_plane hK hF hR (Real.rpow_le_one hr.le hr1 (by norm_num))
        (hχ h2.symm)) (plane_pow hg h2.symm hr h ht1)
    · exact step _ (diag_long hK hF ht ht1 hr) (long_pow hg h3 hr h ht1)
  have hone : 1 ≤ ENNReal.ofReal (τ/r) := by
    simpa using ENNReal.ofReal_le_ofReal ((one_le_div hr).mpr h)
  exact ⟨(le_mul_of_one_le_left' hone).trans hj,hj⟩

theorem lag_inverse {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel y C α)
    (hF : HitMass d F A r τ (2-δ)) (hg : SameGap d α δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : 0 < τ) :
    ENNReal.ofReal ((r/τ)^(1-δ)) * (∫⁻ z, kernel z.1 * F z) ≤
      diagConst C A * ENNReal.ofReal (sameRate r τ α δ) := by
  refine (mul_le_mul' le_rfl (diag_short hK hF hr hr1)).trans ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (inverse_pow hg hr hr1 ht))

#print axioms lag_force

end KineticRiesz.Pro.MainC
