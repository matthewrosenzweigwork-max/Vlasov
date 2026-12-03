import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.FieldSupBound
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.IBP

/-! `K_a = -∇ (g * ψ_a)` for a smooth compactly supported `ψ_a` (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology Convolution
open scoped ENNReal ContDiff RealInnerProductSpace

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

theorem contDiff_mollScale (a : ℝ) : ContDiff ℝ ∞ (mollScale ψ a) := by
  unfold mollScale
  exact contDiff_const.mul (hψ.smooth.comp (contDiff_const_smul _))

theorem hasCompactSupport_mollScale {a : ℝ} (ha : 0 < a) : HasCompactSupport (mollScale ψ a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) a) (fun y hy => ?_)
  by_contra h
  exact hy (by simpa using hψ.norm_le_of_mollScale_ne_zero ha h)

theorem integrable_mollScale {a : ℝ} (ha : 0 < a) : Integrable (mollScale ψ a) :=
  (hψ.continuous_mollScale a).integrable_of_hasCompactSupport (hψ.hasCompactSupport_mollScale ha)

theorem exists_bound_mollScale {a : ℝ} (ha : 0 < a) : ∃ M, ∀ y, |mollScale ψ a y| ≤ M := by
  obtain ⟨M, hM⟩ := (hψ.continuous_mollScale a).bounded_above_of_compact_support
    (hψ.hasCompactSupport_mollScale ha)
  exact ⟨M, fun y => by simpa using hM y⟩

theorem integrable_kernelSmooth_integrand {a : ℝ} (ha : 0 < a) (x : Space) :
    Integrable (fun y => mollScale ψ a y • coulombForce (x - y)) := by
  obtain ⟨M, hM⟩ := hψ.exists_bound_mollScale ha
  exact (field_sup_bound_of_ae_le _ (hψ.integrable_mollScale ha)
    (Filter.Eventually.of_forall hM) x).1

theorem hasFDerivAt_potentialSmooth {a : ℝ} (ha : 0 < a) (x : Space) :
    HasFDerivAt (potentialSmooth ψ a) (-(innerSL ℝ (kernelSmooth ψ a x))) x := by
  have hcs := hψ.hasCompactSupport_mollScale ha
  have hloc : LocallyIntegrable (fun t : Space => ‖t‖⁻¹) := by
    simpa using locallyIntegrable_inv_pow (k := 1) (by norm_num) (0 : Space)
  have hC1 : ContDiff ℝ 1 (mollScale ψ a) :=
    (hψ.contDiff_mollScale a).of_le (by exact_mod_cast le_top)
  have h := hcs.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hC1 hloc x
  have hfun : potentialSmooth ψ a =
      (mollScale ψ a) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t : Space => ‖t‖⁻¹) := by
    funext y
    simp [convolution, potentialSmooth]
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v
  simp only [convolution]
  have hloc' : LocallyIntegrable (fun t : Space => ‖x - t‖⁻¹) := by
    simpa using locallyIntegrable_inv_pow (k := 1) (by norm_num) x
  have hint : Integrable (fun t => (ContinuousLinearMap.precompL Space
      (ContinuousLinearMap.mul ℝ ℝ)) (fderiv ℝ (mollScale ψ a) t) ‖x - t‖⁻¹) := by
    have : (fun t => (ContinuousLinearMap.precompL Space
        (ContinuousLinearMap.mul ℝ ℝ)) (fderiv ℝ (mollScale ψ a) t) ‖x - t‖⁻¹) =
        fun t => ‖x - t‖⁻¹ • fderiv ℝ (mollScale ψ a) t := by
      funext t
      ext w
      simp [mul_comm]
    rw [this]
    exact hloc'.integrable_smul_right_of_hasCompactSupport
      (hC1.continuous_fderiv one_ne_zero) (hcs.fderiv (𝕜 := ℝ))
  rw [ContinuousLinearMap.integral_apply hint v]
  have e1 : ∀ t : Space, ((ContinuousLinearMap.precompL Space (ContinuousLinearMap.mul ℝ ℝ))
      (fderiv ℝ (mollScale ψ a) t) ‖x - t‖⁻¹) v = ‖x - t‖⁻¹ * fderiv ℝ (mollScale ψ a) t v := by
    intro t
    simp [mul_comm]
  simp_rw [e1]
  rw [ibp_potential hC1 hcs x v]
  have hK := hψ.integrable_kernelSmooth_integrand ha x
  have h2 : ⟪kernelSmooth ψ a x, v⟫ = ∫ y, ⟪coulombForce (x - y), v⟫ * mollScale ψ a y := by
    unfold kernelSmooth
    rw [real_inner_comm, ← integral_inner hK v]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only [inner_smul_right]
    rw [real_inner_comm]
    ring
  rw [neg_apply, innerSL_apply_apply, h2]

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
