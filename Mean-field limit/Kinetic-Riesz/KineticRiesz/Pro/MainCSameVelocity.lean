module

public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Impl.LaneC.LemFieldderFiber

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux

theorem inverse_velocity (hd : 1 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hpd : p < d)
    (M A : ℝ≥0∞) (hM : M ≠ ⊤) (hA : A ≠ ⊤) :
    ∃ J : ℝ≥0∞, J ≠ ⊤ ∧ ∀ (V : Pos d → Pos d) (m : Pos d → ℝ≥0∞),
      AntilipschitzWith 2 V → Measurable V → (∀ v, m v ≤ M) → (∫⁻ v, m v) ≤ A →
      ∫⁻ v, ‖V v‖ₑ ^ (-p) * m v ≤ J := by
  obtain ⟨B,hB⟩ := pos_lintegral_comp_le_of_antilipschitz d
  let G := (ball (0 : Pos d) 1).indicator (fun v => ‖v‖ₑ ^ (-p))
  have hG : Measurable G := (measurable_enorm.pow_const _).indicator measurableSet_ball
  have hI : (∫⁻ v, G v) ≠ ⊤ := by
    have : Nontrivial (Pos d) := by
      have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
      exact Module.nontrivial_of_finrank_pos this
    rw [show (∫⁻ v, G v) = ∫⁻ v in ball (0:Pos d) 1, ‖v‖ₑ ^ (-p)
      from lintegral_indicator measurableSet_ball _]
    refine ne_of_lt (lt_of_eq_of_lt ?_ (lintegral_ball_rpow_lt_top hd hpd))
    refine lintegral_congr_ae ?_
    have hv : ∀ᵐ v : Pos d, v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hv] with v hv
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hv)]
  let J := ((B*2:ℝ≥0) : ℝ≥0∞)^d * (∫⁻ v, G v) * M + A
  refine ⟨J,by unfold J; finiteness,?_⟩
  intro V m hV hm hmM hmA
  refine le_trans (lintegral_mono (g := fun v => G (V v)*M + m v) ?_) ?_
  · intro v
    dsimp only
    by_cases h : V v ∈ ball (0:Pos d) 1
    · rw [show G (V v) = ‖V v‖ₑ^(-p) from indicator_of_mem h _]
      exact le_add_right (mul_le_mul' le_rfl (hmM v))
    · have hv : 1 ≤ ‖V v‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr h)
      have hle : ‖V v‖ₑ^(-p) ≤ 1 := by
        rw [← ofReal_norm,ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le zero_lt_one hv),
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hv (neg_nonpos.mpr hp))
      exact le_add_left (mul_le_of_le_one_left' hle)
  · have hv : Measurable (fun v => G (V v)) := hG.comp hm
    rw [lintegral_add_left (hv.mul_const M),lintegral_mul_const _ hv]
    exact add_le_add (mul_le_mul' (hB hV hm hG) le_rfl) hmA

#print axioms inverse_velocity

end KineticRiesz.Pro.MainC
