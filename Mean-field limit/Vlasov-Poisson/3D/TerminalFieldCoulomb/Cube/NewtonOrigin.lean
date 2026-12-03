import Mathlib
import TerminalFieldCoulomb.Cube.RadialMoment
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.Polar2

/-!
# `newton_fundamental_solution`, clause (b): `∂_j K^ℓ = p.v. ∂_j K^ℓ + (4π/3) δ_{jℓ} δ₀`
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- `K^w(x) = ⟨w, K(x)⟩`. -/
noncomputable def Kc (w x : Space) : ℝ := ⟪w, coulombForce x⟫

/-- The pointwise (off-origin) derivative `∂_v K^w (x)`. -/
noncomputable def dKc (v w x : Space) : ℝ :=
  ⟪v, w⟫ * (‖x‖ ^ 3)⁻¹ - 3 * (⟪x, v⟫ * ⟪x, w⟫) * (‖x‖ ^ 5)⁻¹

theorem Kc_eq (w x : Space) : Kc w x = (‖x‖ ^ 3)⁻¹ * ⟪w, x⟫ := by
  unfold Kc coulombForce; rw [inner_smul_right]

theorem hasFDerivAt_norm' {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h2 := h1.sqrt (by positivity)
  have e : (fun y : Space => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  simp only [e] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp [Real.sqrt_sq (norm_nonneg x)]
  field_simp

theorem hasFDerivAt_Kc (w : Space) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (Kc w) (((‖x‖ ^ 3)⁻¹) • innerSL ℝ w - (3 * ⟪w, x⟫ * (‖x‖ ^ 5)⁻¹) • innerSL ℝ x) x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn := (hasFDerivAt_norm' hx).pow 3
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hx0)).comp_hasFDerivAt x hn
  have hw : HasFDerivAt (fun y : Space => ⟪w, y⟫) (innerSL ℝ w) x := (innerSL ℝ w).hasFDerivAt
  have hm := hi.mul hw
  have e : Kc w = fun y => (‖y‖ ^ 3)⁻¹ * ⟪w, y⟫ := funext (Kc_eq w)
  rw [e]
  refine hm.congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

theorem fderiv_Kc_apply (w v : Space) {x : Space} (hx : x ≠ 0) :
    fderiv ℝ (Kc w) x v = dKc v w x := by
  rw [(hasFDerivAt_Kc w hx).fderiv]
  simp [dKc, real_inner_comm]
  ring

theorem continuousAt_Kc (w : Space) {x : Space} (hx : x ≠ 0) : ContinuousAt (Kc w) x :=
  (hasFDerivAt_Kc w hx).continuousAt

theorem continuousAt_dKc (v w : Space) {x : Space} (hx : x ≠ 0) : ContinuousAt (dKc v w) x := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold dKc
  have h3 : ContinuousAt (fun y : Space => (‖y‖ ^ 3)⁻¹) x :=
    (continuousAt_id.norm.pow 3).inv₀ (pow_ne_zero 3 hx0)
  have h5 : ContinuousAt (fun y : Space => (‖y‖ ^ 5)⁻¹) x :=
    (continuousAt_id.norm.pow 5).inv₀ (pow_ne_zero 5 hx0)
  have hv : ContinuousAt (fun y : Space => ⟪y, v⟫) x := continuousAt_id.inner continuousAt_const
  have hw : ContinuousAt (fun y : Space => ⟪y, w⟫) x := continuousAt_id.inner continuousAt_const
  exact (continuousAt_const.mul h3).sub ((continuousAt_const.mul (hv.mul hw)).mul h5)

theorem continuous_of_vanish {f : Space → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ x : Space, ‖x‖ < ρ → f x = 0) (h : ∀ x : Space, x ≠ 0 → ContinuousAt f x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine (continuousAt_const (y := (0 : ℝ)) (x := (0 : Space))).congr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space) hρ] with y hy
    exact (h0 y (by simpa using hy)).symm
  · exact h x hx

theorem ibp_away {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (hz : ∀ x : Space, ‖x‖ < ρ → ψ x = 0) (v w : Space) :
    ∫ x, Kc w x * fderiv ℝ ψ x v = -∫ x, dKc v w x * ψ x := by
  have hdψ : Continuous (fun x => fderiv ℝ ψ x) := hψ.continuous_fderiv one_ne_zero
  have hψc : Continuous ψ := hψ.continuous
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x) := hc.fderiv (𝕜 := ℝ)
  have hz' : ∀ x : Space, ‖x‖ < ρ → fderiv ℝ ψ x = 0 := by
    intro x hx
    have : ψ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
      apply hz
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa [add_comm] using norm_le_insert' y x
        _ < ρ := by linarith
    rw [this.fderiv_eq]; simp
  -- continuity and compact support of the two summands
  have hA : Continuous (fun x => Kc w x * fderiv ℝ ψ x v) := by
    refine continuous_of_vanish hρ (fun x hx => by simp [hz' x hx]) (fun x hx => ?_)
    exact (continuousAt_Kc w hx).mul
      (((hdψ.clm_apply continuous_const).continuousAt))
  have hB : Continuous (fun x => dKc v w x * ψ x) :=
    continuous_of_vanish hρ (fun x hx => by simp [hz x hx])
      (fun x hx => (continuousAt_dKc v w hx).mul hψc.continuousAt)
  have hAc : HasCompactSupport (fun x => Kc w x * fderiv ℝ ψ x v) := by
    have : HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
      hdc.comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
    exact this.mul_left
  have hBc : HasCompactSupport (fun x => dKc v w x * ψ x) := hc.mul_left
  have hAi : Integrable (fun x => Kc w x * fderiv ℝ ψ x v) volume :=
    hA.integrable_of_hasCompactSupport hAc
  have hBi : Integrable (fun x => dKc v w x * ψ x) volume :=
    hB.integrable_of_hasCompactSupport hBc
  have hG : ∀ x, HasLineDerivAt ℝ (fun y => Kc w y * ψ y)
      (Kc w x * fderiv ℝ ψ x v + dKc v w x * ψ x) x v := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : (fun y => Kc w y * ψ y) =ᶠ[𝓝 (0 : Space)] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space) hρ] with y hy
        simp [hz y (by simpa using hy)]
      have := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Space)).congr_of_eventuallyEq h0
      have h1 := this.hasLineDerivAt v
      simpa [hz 0 (by simpa using hρ), hz' 0 (by simpa using hρ)] using h1
    · have := (hasFDerivAt_Kc w hx).mul (hψd x).hasFDerivAt
      have h1 := this.hasLineDerivAt v
      convert h1 using 1
      simp [dKc, real_inner_comm]
      ring
  have hGc : Continuous (fun y => Kc w y * ψ y) := by
    refine continuous_of_vanish hρ (fun x hx => by simp [hz x hx]) (fun x hx => ?_)
    exact (continuousAt_Kc w hx).mul hψc.continuousAt
  have hGi : Integrable (fun y => Kc w y * ψ y) :=
    hGc.integrable_of_hasCompactSupport hc.mul_left
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ))
    (f := fun _ => (1 : ℝ)) (f' := fun _ => (0 : ℝ)) (g := fun y => Kc w y * ψ y)
    (g' := fun x => Kc w x * fderiv ℝ ψ x v + dKc v w x * ψ x) (v := v)
    (by simp)
    (by simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul]; exact hAi.add hBi) (by simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul]; exact hGi)
    (fun x _ => by simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).hasLineDerivAt v) (fun x _ => hG x)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul, zero_mul, integral_zero,
    neg_zero] at key
  rw [integral_add hAi hBi] at key
  linarith

end TerminalFieldCoulomb.Cube
