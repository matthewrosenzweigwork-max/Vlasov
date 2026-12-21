module
public import KineticRiesz.Ext.KRRec.Code
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open Real
variable {h ℓ τ t U C : ℝ}

@[expose] def rad (ℓ τ t : ℝ) : ℝ := ℓ * √(1 + ((t-τ)/ℓ)^2)
@[expose] def radial (ℓ τ t : ℝ) : ℝ := (t-τ)/rad ℓ τ t

lemma rad_sq (hℓ : 0 < ℓ) (τ t : ℝ) : rad ℓ τ t ^ 2 = ℓ ^ 2 + (t-τ)^2 := by
  rw [rad,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma rad_le (hℓ : 0 < ℓ) (τ t : ℝ) : rad ℓ τ t ≤ ℓ + |t-τ| := by
  have := rad_sq hℓ τ t
  nlinarith [sq_abs (t-τ), mul_nonneg hℓ.le (abs_nonneg (t-τ)), abs_nonneg (t-τ)]

lemma ell_le_rad (hℓ : 0 < ℓ) (τ t : ℝ) : ℓ ≤ rad ℓ τ t := by
  unfold rad
  exact le_mul_of_one_le_right hℓ.le (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

lemma rad_pos (hℓ : 0 < ℓ) (τ t : ℝ) : 0 < rad ℓ τ t := hℓ.trans_le (ell_le_rad hℓ _ _)

lemma radial_le (hℓ : 0 < ℓ) (τ t : ℝ) : |radial ℓ τ t| ≤ 1 := by
  rw [radial,abs_div,abs_of_pos (rad_pos hℓ _ _),div_le_iff₀ (rad_pos hℓ _ _),one_mul]
  nlinarith [rad_sq hℓ τ t, rad_pos hℓ τ t, sq_abs (t-τ), sq_nonneg ℓ]

lemma rad_deriv (hℓ : 0 < ℓ) (τ t : ℝ) : HasDerivAt (rad ℓ τ) (radial ℓ τ t) t := by
  have e := (((((hasDerivAt_id' t).sub_const τ).div_const ℓ).pow 2).const_add 1).sqrt
    (show 1 + ((t-τ)/ℓ)^2 ≠ 0 by positivity)
  convert e.const_mul ℓ using 1 <;> try rfl
  dsimp [radial,rad]
  field_simp
  <;> ring

@[expose] def clock (h ℓ τ U C t : ℝ) :=
  C * (arsinh ((t-τ)/ℓ) - arsinh ((-h-τ)/ℓ) + U*(t+h))

@[expose] def rate (ℓ τ U C t : ℝ) := C * ((rad ℓ τ t)⁻¹ + U)

lemma clock_zero : clock h ℓ τ U C (-h) = 0 := by simp [clock]

lemma clock_deriv (hℓ : 0 < ℓ) (h τ U C t : ℝ) :
    HasDerivAt (clock h ℓ τ U C) (rate ℓ τ U C t) t := by
  have e := ((((hasDerivAt_id' t).sub_const τ).div_const ℓ).arsinh.sub_const
    (arsinh ((-h-τ)/ℓ))).add (((hasDerivAt_id' t).add_const h).const_mul U)
  convert e.const_mul C using 1 <;> try rfl
  simp [rate,rad,smul_eq_mul,mul_inv_rev]

lemma clock_mono (hℓ : 0 < ℓ) (hU : 0 ≤ U) (hC : 0 < C) :
    StrictMono (clock h ℓ τ U C) := by
  intro x y hxy
  unfold clock
  apply mul_lt_mul_of_pos_left _ hC
  apply add_lt_add_of_lt_of_le
  · apply sub_lt_sub_right; apply Real.arsinh_strictMono; gcongr
  · gcongr

lemma clock_end (hℓ : 0 < ℓ) (hh : 0 < h) (ht : |τ| ≤ h)
    (hC : 0 < C) (hU : h * U ≤ 1) :
    clock h ℓ τ U C h ≤ C * (2 * log (1+4*h/ℓ) + 2) := by
  have hb : arsinh (2*h/ℓ) ≤ log (1+4*h/ℓ) := by
    rw [Real.arsinh]
    apply Real.log_le_log (by positivity)
    have ha := Real.sqrt_le_iff.mpr (show 0 ≤ 1 + 2*h/ℓ ∧ 1 + (2*h/ℓ)^2 ≤ (1 + 2*h/ℓ)^2 from
      ⟨by positivity, by nlinarith [show 0 < 2*h/ℓ by positivity]⟩)
    linarith [show 4*h/ℓ = 2*(2*h/ℓ) by ring]
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  have hp := (Real.arsinh_le_arsinh.mpr (show (h-τ)/ℓ ≤ 2*h/ℓ from
    div_le_div_of_nonneg_right (by linarith) hℓ.le)).trans hb
  have hn := Real.arsinh_le_arsinh.mpr (show -(2*h/ℓ) ≤ (-h-τ)/ℓ by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hℓ.le)
  rw [Real.arsinh_neg] at hn
  unfold clock
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith

end KineticRiesz.Pro.Round.Recovery

