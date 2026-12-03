import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability
import TerminalFieldCoulomb.Potential.FieldSupBound
import TerminalFieldCoulomb.Potential.IBP
import TerminalFieldCoulomb.Glassey.Analytic.RadialKernel
import TerminalFieldCoulomb.Glassey.Analytic.FieldDerivative

/-!
# Potential and field of a compactly supported density: gradient and decay (supporting estimate `g_energy`)

For `ρ ∈ C¹_c(ℝ³)`: the Newtonian potential `potOf ρ x = ∫ ρ(y) ‖x-y‖⁻¹ dy` is Fréchet
differentiable with gradient `-fieldOf ρ`; far from the support `‖fieldOf ρ x‖ ≤ 4 ‖ρ‖₁ / ‖x‖²`
and `|potOf ρ x| ≤ 2 ‖ρ‖₁ / ‖x‖`.  These give integrability of `|K*ρ|²` and of products of fields.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Convolution

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- Newtonian potential `x ↦ ∫ ρ(y) ‖x - y‖⁻¹ dy`. -/
noncomputable def potOf (ρ : Space → ℝ) (x : Space) : ℝ := ∫ y, ρ y * ‖x - y‖⁻¹

/-- `‖z‖⁻⁴ · 1_{‖z‖ > R}`. -/
noncomputable def farInv4 (R : ℝ) (z : Space) : ℝ :=
  (Ioi R).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖z‖

theorem farInv4_nonneg (R : ℝ) (z : Space) : 0 ≤ farInv4 R z :=
  Set.indicator_nonneg (fun r _ => by positivity) _

theorem measurable_farInv4 (R : ℝ) : Measurable (farInv4 R) := by
  unfold farInv4
  have : Measurable ((Ioi R).indicator (fun r : ℝ => (r ^ 4)⁻¹)) :=
    (by fun_prop : Measurable fun r : ℝ => (r ^ 4)⁻¹).indicator measurableSet_Ioi
  exact this.comp measurable_norm

theorem integrable_farInv4 {R : ℝ} (hR : 0 < R) : Integrable (farInv4 R) := by
  unfold farInv4
  rw [integrable_fun_norm_space]
  have h : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have h2 := (h.integrable_indicator measurableSet_Ioi).integrableOn (s := Ioi 0)
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  by_cases hrR : r ∈ Ioi R
  · simp only [Set.indicator_of_mem hrR, smul_eq_mul]
    rw [Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  · simp [Set.indicator_of_notMem hrR]

section Decay

variable {ρ : Space → ℝ}

theorem integrable_of_cc (hρ : Continuous ρ) (hc : HasCompactSupport ρ) : Integrable ρ :=
  hρ.integrable_of_hasCompactSupport hc

/-- Global bound on the field. -/
theorem norm_fieldOf_le (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (x : Space) :
    ∃ B : ℝ, ‖fieldOf ρ x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hc
  exact ⟨_, (field_sup_bound_of_ae_le ρ (integrable_of_cc hρ hc) (M := M)
    (Filter.Eventually.of_forall (fun y => by simpa using hM y)) x).2⟩

theorem exists_field_bound (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∃ B : ℝ, ∀ x, ‖fieldOf ρ x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hc
  exact ⟨_, fun x => (field_sup_bound_of_ae_le ρ (integrable_of_cc hρ hc) (M := M)
    (Filter.Eventually.of_forall (fun y => by simpa using hM y)) x).2⟩

theorem integrable_field_integrand (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (x : Space) :
    Integrable (fun y => ρ y • coulombForce (x - y)) := by
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hc
  exact (field_sup_bound_of_ae_le ρ (integrable_of_cc hρ hc) (M := M)
    (Filter.Eventually.of_forall (fun y => by simpa using hM y)) x).1

theorem norm_fieldOf_le_far (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {R0 : ℝ} (hR0 : 0 < R0)
    (hs : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ R0) {x : Space} (hx : 2 * R0 ≤ ‖x‖) :
    ‖fieldOf ρ x‖ ≤ 4 * (∫ y, |ρ y|) / ‖x‖ ^ 2 := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hint : Integrable (fun y => 4 / ‖x‖ ^ 2 * |ρ y|) := ((integrable_of_cc hρ hc).abs).const_mul _
  have := norm_integral_le_of_norm_le hint (μ := (volume : Measure Space))
    (f := fun y => ρ y • coulombForce (x - y))
    (Filter.Eventually.of_forall (fun y => ?_))
  · unfold fieldOf
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  · by_cases hy : ρ y = 0
    · simp [hy]
    · have h1 := hs y hy
      have h2 : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      rw [norm_smul, norm_coulombForce, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hxy : 0 < ‖x - y‖ := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (x - y)]

theorem abs_potOf_le_far (hρ : Continuous ρ) (hc : HasCompactSupport ρ) {R0 : ℝ} (hR0 : 0 < R0)
    (hs : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ R0) {x : Space} (hx : 2 * R0 ≤ ‖x‖) :
    |potOf ρ x| ≤ 2 * (∫ y, |ρ y|) / ‖x‖ := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hint : Integrable (fun y => 2 / ‖x‖ * |ρ y|) := ((integrable_of_cc hρ hc).abs).const_mul _
  have := norm_integral_le_of_norm_le hint (μ := (volume : Measure Space))
    (f := fun y => ρ y * ‖x - y‖⁻¹)
    (Filter.Eventually.of_forall (fun y => ?_))
  · unfold potOf
    rw [← Real.norm_eq_abs]
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  · by_cases hy : ρ y = 0
    · simp [hy]
    · have h1 := hs y hy
      have h2 : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      rw [norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hxy : 0 < ‖x - y‖ := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (x - y)]

/-- Gradient of the Newtonian potential of a `C¹_c` density. -/
theorem hasFDerivAt_potOf (hρ : ContDiff ℝ 1 ρ) (hcs : HasCompactSupport ρ) (x : Space) :
    HasFDerivAt (potOf ρ) (-(innerSL ℝ (fieldOf ρ x))) x := by
  have hloc : LocallyIntegrable (fun t : Space => ‖t‖⁻¹) := by
    simpa using locallyIntegrable_inv_pow (k := 1) (by norm_num) (0 : Space)
  have h := hcs.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ hloc x
  have hfun : potOf ρ = ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t : Space => ‖t‖⁻¹) := by
    funext y
    simp [convolution, potOf]
  rw [hfun]
  refine h.congr_fderiv ?_
  ext v
  simp only [convolution]
  have hloc' : LocallyIntegrable (fun t : Space => ‖x - t‖⁻¹) := by
    simpa using locallyIntegrable_inv_pow (k := 1) (by norm_num) x
  have hint : Integrable (fun t => (ContinuousLinearMap.precompL Space
      (ContinuousLinearMap.mul ℝ ℝ)) (fderiv ℝ ρ t) ‖x - t‖⁻¹) := by
    have : (fun t => (ContinuousLinearMap.precompL Space
        (ContinuousLinearMap.mul ℝ ℝ)) (fderiv ℝ ρ t) ‖x - t‖⁻¹) =
        fun t => ‖x - t‖⁻¹ • fderiv ℝ ρ t := by
      funext t
      ext w
      simp [mul_comm]
    rw [this]
    exact hloc'.integrable_smul_right_of_hasCompactSupport
      (hρ.continuous_fderiv one_ne_zero) (hcs.fderiv (𝕜 := ℝ))
  rw [ContinuousLinearMap.integral_apply hint v]
  have e1 : ∀ t : Space, ((ContinuousLinearMap.precompL Space (ContinuousLinearMap.mul ℝ ℝ))
      (fderiv ℝ ρ t) ‖x - t‖⁻¹) v = ‖x - t‖⁻¹ * fderiv ℝ ρ t v := by
    intro t
    simp [mul_comm]
  simp_rw [e1]
  rw [ibp_potential hρ hcs x v]
  have hK := integrable_field_integrand hρ.continuous hcs x
  have h2 : ⟪fieldOf ρ x, v⟫ = ∫ y, ⟪coulombForce (x - y), v⟫ * ρ y := by
    unfold fieldOf
    rw [real_inner_comm, ← integral_inner hK v]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only [inner_smul_right]
    rw [real_inner_comm]
    ring
  rw [neg_apply, innerSL_apply_apply, h2]

end Decay

end TerminalFieldCoulomb.Glassey.Analytic
