module

public import KineticRiesz.Pro.EstAvgDom

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst

variable {d n q : ℕ} {hq : 2*q ≤ d} {Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}


open KineticRiesz.Pro.Est

theorem const_avg_le {f : ℝ → ℝ} {τ C : ℝ} (hτ : 0 < τ)
    (h : ∀ u ∈ Ioc 0 τ, |f u| ≤ C) : |τ⁻¹ * ∫ u in (0 : ℝ)..τ, f u| ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
    (C := C) (f := f) (fun u hu => by
      rw [uIoc_of_le hτ.le] at hu
      rw [Real.norm_eq_abs]
      exact h u hu)
  rw [sub_zero, abs_of_pos hτ, Real.norm_eq_abs] at h1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ]
  simpa only [mul_comm] using h1

theorem log_mono {C D : ℝ} (hD : 0 ≤ D) (h : C ≤ D) (n : ℕ) :
    C * (1 + Real.log n)^C ≤ D * (1 + Real.log n)^D := by
  have hl := Real.log_natCast_nonneg n
  exact mul_le_mul h (Real.rpow_le_rpow_of_exponent_le (by linarith) h) (by positivity) hD

theorem avgV_sup {χ φ : ℝ → ℝ} {b C H M D t : ℝ} {i j : Fin n}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M) (hb : 0 < b) (hb1 : b ≤ 1)
    (hpt : PointBounds s hq f₀ h χ H φ N side Ψ b i j t C M)
    (hD : 3 ≤ D) (hD' : C * (2*H)^2 * (1+M) ≤ D)
    {z y : Phase d} (hz : 0 < compDens f₀ Ψ i t z) (hy : 0 < compDens f₀ Ψ j t y) :
    |avgV s hq f₀ h χ H φ N side Ψ b i j t z y| ≤
      D * (1 + Real.log n)^D * b ^ (-(((d-q : ℕ) : ℝ)/2+orbitExcess d q s)) := by
  let a := ((d-q : ℕ) : ℝ)/2 + orbitExcess d q s
  have hL := Real.log_natCast_nonneg n
  have hpow : (Real.log n)^2 ≤ (1 + Real.log n)^3 :=
    (show (Real.log n)^2 ≤ (1 + Real.log n)^2 by gcongr; linarith).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  refine const_avg_le (Real.sqrt_pos.mpr hb) (fun u hu => ?_)
  have hprofile : profile hq Ψ i j M b t u z y ≤ 1 + M := by
    refine (profile_bounds hq Ψ i j hM hb t u z y).2.trans (by
      gcongr
      exact mul_le_of_le_one_right hM (Real.rpow_le_one hb.le hb1 (by positivity)))
  refine (hpt u hu.1.le hu.2 z y hz hy).1.2.trans ?_
  calc
    _ ≤ C * (2 * (H * Real.log n))^2 * b^(-a) * (1+M) :=
      mul_le_mul_of_nonneg_left hprofile (by positivity)
    _ = C * (2*H)^2 * (1+M) * (Real.log n)^2 * b^(-a) := by ring
    _ ≤ C * (2*H)^2 * (1+M) * (1 + Real.log n)^3 * b^(-a) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (logAbsorb hD hD' hL) (by positivity)

end KineticRiesz.Pro.Class
