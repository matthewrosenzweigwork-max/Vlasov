import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability

/-! Integration by parts against the Newtonian potential:
`∫ ‖x - y‖⁻¹ ∂_v ψ(y) dy = - ∫ ⟪K(x - y), v⟫ ψ(y) dy` for `ψ ∈ C¹_c` (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace

/-- The softened potential `y ↦ (‖x - y‖² + ε²)^{-1/2}`. -/
noncomputable def softPot (x : Space) (ε : ℝ) (y : Space) : ℝ := (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹

theorem hasFDerivAt_softPot (x : Space) {ε : ℝ} (y : Space) (hw : 0 < ‖x - y‖ ^ 2 + ε ^ 2) :
    HasFDerivAt (softPot x ε) (((√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3) • innerSL ℝ (x - y)) y := by
  have h0 : HasFDerivAt (fun y : Space => x - y) (-(ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_id y).const_sub x
  have h1 := h0.norm_sq
  have h2 := (h1.add_const (ε ^ 2)).sqrt hw.ne'
  have hs : 0 < √(‖x - y‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hw
  have h3 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt y h2
  have hfun : softPot x ε = (fun y : ℝ => y⁻¹) ∘ fun y : Space => √(‖x - y‖ ^ 2 + ε ^ 2) := rfl
  rw [hfun]
  refine h3.congr_fderiv ?_
  ext v
  simp
  field_simp
  ring

theorem continuous_softPot (x : Space) {ε : ℝ} (hε : ε ≠ 0) : Continuous (softPot x ε) := by
  unfold softPot
  have : ∀ y : Space, √(‖x - y‖ ^ 2 + ε ^ 2) ≠ 0 := fun y =>
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact Continuous.inv₀ (by fun_prop) this

theorem fderiv_softPot_apply (x : Space) {ε : ℝ} (hε : ε ≠ 0) (y v : Space) :
    fderiv ℝ (softPot x ε) y v = (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫ := by
  rw [(hasFDerivAt_softPot x y (by positivity)).fderiv]
  simp [innerSL_apply_apply, inner_sub_left]

/-- Integration by parts for the softened potential. -/
theorem ibp_soft {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x v : Space)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∫ y, softPot x ε y * fderiv ℝ ψ y v =
      -∫ y, ((√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫) * ψ y := by
  have hf := continuous_softPot x hε
  have hψc := hψ.continuous
  have hψd : Continuous (fun y => fderiv ℝ ψ y v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : ∀ y, ((√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫) =
      fderiv ℝ (softPot x ε) y v := fun y => (fderiv_softPot_apply x hε y v).symm
  have hcont : Continuous (fun y => (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫) := by
    have : ∀ y : Space, √(‖x - y‖ ^ 2 + ε ^ 2) ≠ 0 := fun y =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (Continuous.inv₀ (by fun_prop) this).pow 3 |>.mul (by fun_prop)
  have h1 : Integrable (fun y => fderiv ℝ (softPot x ε) y v * ψ y) := by
    simp_rw [← hcs]
    exact (hcont.mul hψc).integrable_of_hasCompactSupport hc.mul_left
  have h2 : Integrable (fun y => softPot x ε y * fderiv ℝ ψ y v) := by
    refine (hf.mul hψd).integrable_of_hasCompactSupport ?_
    exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L v)
      (by simp) |>.mul_left
  have h3 : Integrable (fun y => softPot x ε y * ψ y) :=
    (hf.mul hψc).integrable_of_hasCompactSupport hc.mul_left
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := softPot x ε)
    (g := ψ) (v := v) h1 h2 h3 (fun y _ => (hasFDerivAt_softPot x y (by positivity)).differentiableAt)
    (fun y _ => (hψ.differentiable one_ne_zero) y)
  rw [this]
  simp_rw [← hcs]

theorem ae_ne_point (x : Space) : ∀ᵐ y : Space, y ≠ x := by
  have : (volume : Measure Space) {x} = 0 := measure_singleton x
  simp [ae_iff, this]

theorem tendsto_softPot {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ => (√(r ^ 2 + ε ^ 2))⁻¹) (𝓝[>] 0) (𝓝 r⁻¹) := by
  have h1 : Tendsto (fun ε : ℝ => r ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2 + 0 ^ 2)) :=
    ((continuous_const.add (continuous_id.pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := (h1.sqrt).inv₀ (by simp [Real.sqrt_sq hr.le, hr.ne'])
  simpa [Real.sqrt_sq hr.le] using h2

theorem softPot_le {r ε : ℝ} (hr : 0 < r) : (√(r ^ 2 + ε ^ 2))⁻¹ ≤ r⁻¹ := by
  apply inv_anti₀ hr
  calc r = √(r ^ 2) := (Real.sqrt_sq hr.le).symm
    _ ≤ √(r ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

/-- Integration by parts against the Newtonian potential, for `ψ ∈ C¹_c`:
`∫ ‖x - y‖⁻¹ ∂_v ψ(y) dy = -∫ ⟪K(x - y), v⟫ ψ(y) dy`. -/
theorem ibp_potential {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (x v : Space) :
    ∫ y, ‖x - y‖⁻¹ * fderiv ℝ ψ y v = -∫ y, ⟪coulombForce (x - y), v⟫ * ψ y := by
  set l : Filter ℝ := 𝓝[>] 0 with hl
  have hψc := hψ.continuous
  have hψd : Continuous (fun y => fderiv ℝ ψ y v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψdc : HasCompactSupport (fun y => fderiv ℝ ψ y v) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Space →L[ℝ] ℝ => L v) (by simp)
  have hε : ∀ᶠ ε in l, ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε
  -- first limit
  have T1 : Tendsto (fun ε => ∫ y, softPot x ε y * fderiv ℝ ψ y v) l
      (𝓝 (∫ y, ‖x - y‖⁻¹ * fderiv ℝ ψ y v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (‖x - y‖ ^ 1)⁻¹ * ‖fderiv ℝ ψ y v‖) ?_ ?_ ?_ ?_
    · filter_upwards [hε] with ε hε'
      exact ((continuous_softPot x hε').mul hψd).aestronglyMeasurable
    · filter_upwards [hε] with ε hε'
      filter_upwards [ae_ne_point x] with y hy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      rw [norm_mul, pow_one]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by unfold softPot; positivity)]
      exact softPot_le hr
    · exact integrable_inv_pow_mul (k := 1) (by norm_num) (g := fun y => ‖fderiv ℝ ψ y v‖)
        hψd.norm hψdc.norm x
    · filter_upwards [ae_ne_point x] with y hy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      exact (tendsto_softPot hr).mul_const _
  -- second limit
  have T2 : Tendsto (fun ε => ∫ y, ((√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫) * ψ y) l
      (𝓝 (∫ y, ⟪coulombForce (x - y), v⟫ * ψ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (‖x - y‖ ^ 2)⁻¹ * (‖v‖ * ‖ψ y‖)) ?_ ?_ ?_ ?_
    · filter_upwards [hε] with ε hε'
      have : ∀ y : Space, √(‖x - y‖ ^ 2 + ε ^ 2) ≠ 0 := fun y =>
        (Real.sqrt_pos.mpr (by positivity)).ne'
      exact ((((Continuous.inv₀ (by fun_prop) this).pow 3).mul (by fun_prop)).mul
        hψc).aestronglyMeasurable
    · filter_upwards [hε] with ε hε'
      filter_upwards [ae_ne_point x] with y hy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3)]
      have hinner : ‖⟪x - y, v⟫‖ ≤ ‖x - y‖ * ‖v‖ := norm_inner_le_norm _ _
      have hs : (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 ≤ (‖x - y‖⁻¹) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (softPot_le hr) 3
      calc (√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ‖⟪x - y, v⟫‖ * ‖ψ y‖
          ≤ (‖x - y‖⁻¹) ^ 3 * (‖x - y‖ * ‖v‖) * ‖ψ y‖ := by
            gcongr
        _ = (‖x - y‖ ^ 2)⁻¹ * (‖v‖ * ‖ψ y‖) := by
            field_simp
    · exact integrable_inv_pow_mul (k := 2) (by norm_num) (g := fun y => ‖v‖ * ‖ψ y‖)
        (continuous_const.mul hψc.norm) (hc.norm.mul_left) x
    · filter_upwards [ae_ne_point x] with y hy
      have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      have h3 := ((tendsto_softPot hr).pow 3).mul_const ⟪x - y, v⟫ |>.mul_const (ψ y)
      have e : ⟪coulombForce (x - y), v⟫ * ψ y = (‖x - y‖⁻¹ ^ 3 * ⟪x - y, v⟫) * ψ y := by
        unfold coulombForce
        rw [inner_smul_left]
        simp [inv_pow]
      rw [e]
      exact h3
  have heq : ∀ᶠ ε in l, ∫ y, softPot x ε y * fderiv ℝ ψ y v =
      -∫ y, ((√(‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ^ 3 * ⟪x - y, v⟫) * ψ y := by
    filter_upwards [hε] with ε hε'
    exact ibp_soft hψ hc x v hε'
  have T2' := T2.neg
  have : Tendsto (fun ε => ∫ y, softPot x ε y * fderiv ℝ ψ y v) l
      (𝓝 (-∫ y, ⟪coulombForce (x - y), v⟫ * ψ y)) := T2'.congr' (heq.mono fun ε h => h.symm)
  exact tendsto_nhds_unique T1 this

end TerminalFieldCoulomb.Potential
