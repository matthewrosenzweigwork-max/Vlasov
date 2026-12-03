import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.RadialIntegrals
import TerminalFieldCoulomb.Potential.Basic

/-! Radial integrals behind `pres_kernel_integrals` (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- The truncation to the unit ball of `(‖z‖ ∨ a)^{-k}`. -/
noncomputable def truncKernel (a : ℝ) (k : ℕ) (z : Space) : ℝ :=
  (Iio (1 : ℝ)).indicator (fun r : ℝ => ((max r a) ^ k)⁻¹) ‖z‖

theorem truncKernel_nonneg (a : ℝ) (k : ℕ) (z : Space) : 0 ≤ truncKernel a k z := by
  unfold truncKernel
  by_cases h : ‖z‖ ∈ Iio (1 : ℝ)
  · rw [Set.indicator_of_mem h]
    exact inv_nonneg.mpr (pow_nonneg (le_trans (norm_nonneg z) (le_max_left _ _)) _)
  · rw [Set.indicator_of_notMem h]

theorem truncKernel_aux_eq {a : ℝ} (e : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 • (Iio (1 : ℝ)).indicator (fun r : ℝ => ((max r a) ^ (e + 2))⁻¹) r =
      (Ioo (0 : ℝ) 1).indicator (fun r => r ^ 2 * ((max r a) ^ (e + 2))⁻¹) r := by
  by_cases h1 : r < 1
  · have hm : r ∈ Ioo (0 : ℝ) 1 := ⟨hr, h1⟩
    simp [Set.indicator_of_mem hm, Set.indicator_of_mem (show r ∈ Iio (1 : ℝ) from h1)]
  · have hm : r ∉ Ioo (0 : ℝ) 1 := fun h => h1 h.2
    simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show r ∉ Iio (1 : ℝ) from h1)]

theorem truncKernel_bound {a : ℝ} (ha : 0 < a) (e : ℕ) :
    Integrable (truncKernel a (e + 2)) ∧
      ∫ z, truncKernel a (e + 2) z ≤ 4 * Real.pi * ∫ r in (0 : ℝ)..1, ((max r a) ^ e)⁻¹ := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * ((max r a) ^ (e + 2))⁻¹) :=
    (continuous_pow 2).mul (continuous_maxInvPow a ha (e + 2))
  have hIoo : IntegrableOn (fun r : ℝ => r ^ 2 * ((max r a) ^ (e + 2))⁻¹) (Ioo 0 1) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hon : IntegrableOn (fun r : ℝ => r ^ 2 •
      (Iio (1 : ℝ)).indicator (fun r : ℝ => ((max r a) ^ (e + 2))⁻¹) r) (Ioi (0 : ℝ)) := by
    have h2 := (hIoo.integrable_indicator measurableSet_Ioo).integrableOn (s := Ioi 0)
    exact h2.congr_fun (fun r hr => (truncKernel_aux_eq e hr).symm) measurableSet_Ioi
  refine ⟨integrable_fun_norm_space.mpr hon, ?_⟩
  unfold truncKernel
  rw [integral_fun_norm_space (fun r => (Iio (1 : ℝ)).indicator
    (fun r : ℝ => ((max r a) ^ (e + 2))⁻¹) r)]
  rw [smul_eq_mul]
  gcongr
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ 2 • (Iio (1 : ℝ)).indicator
      (fun r : ℝ => ((max r a) ^ (e + 2))⁻¹) r =
      ∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator
        (fun r => r ^ 2 * ((max r a) ^ (e + 2))⁻¹) r :=
    setIntegral_congr_fun measurableSet_Ioi (fun r hr => truncKernel_aux_eq e hr)
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
    ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto
  rw [h1, setIntegral_indicator measurableSet_Ioo, hinter,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hh : IntegrableOn (fun r : ℝ => ((max r a) ^ e)⁻¹) (Ioo 0 1) :=
    (continuous_maxInvPow a ha e).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine setIntegral_mono_on hIoo hh measurableSet_Ioo (fun r hr => ?_)
  have hm : 0 < max r a := lt_max_of_lt_right ha
  have hrm : r ≤ max r a := le_max_left _ _
  have : r ^ 2 ≤ (max r a) ^ 2 := pow_le_pow_left₀ hr.1.le hrm 2
  calc r ^ 2 * ((max r a) ^ (e + 2))⁻¹ ≤ (max r a) ^ 2 * ((max r a) ^ (e + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = ((max r a) ^ e)⁻¹ := by
        rw [pow_add]; field_simp

/-- Weighted bound: for a nonnegative density `η` with `∫ η ≤ M₁` and `η ≤ Minf` a.e. -/
theorem weighted_maxInv_bound {a : ℝ} (ha : 0 < a) (e : ℕ) (x : Space) {η : Space → ℝ}
    (hη : Integrable η) (hη0 : ∀ y, 0 ≤ η y) {M₁ Minf : ℝ} (h1 : ∫ y, η y ≤ M₁)
    (hinf : ∀ᵐ y, η y ≤ Minf) :
    Integrable (fun y => ((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y) ∧
      ∫ y, ((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y ≤
        M₁ + Minf * (4 * Real.pi * ∫ r in (0 : ℝ)..1, ((max r a) ^ e)⁻¹) := by
  have : (MeasureTheory.ae (volume : Measure Space)).NeBot :=
    MeasureTheory.ae_neBot.2 (NeZero.ne _)
  have hM : 0 ≤ Minf := by
    obtain ⟨y, hy⟩ := hinf.exists
    exact (hη0 y).trans hy
  obtain ⟨hTint, hTbound⟩ := truncKernel_bound ha e
  have hTcomp : Integrable (fun y => truncKernel a (e + 2) (x - y)) := hTint.comp_sub_left x
  have hTc : ∫ y, truncKernel a (e + 2) (x - y) = ∫ z, truncKernel a (e + 2) z :=
    integral_sub_left_eq_self (fun z => truncKernel a (e + 2) z) volume x
  have hRint : Integrable (fun y => Minf * truncKernel a (e + 2) (x - y) + η y) :=
    (hTcomp.const_mul Minf).add hη
  have hΦ : Continuous (fun y : Space => ((max ‖x - y‖ a) ^ (e + 2))⁻¹) :=
    continuous_maxInvPow a ha (e + 2) |>.comp (by fun_prop)
  have hbound : ∀ᵐ y, ‖((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y‖ ≤
      Minf * truncKernel a (e + 2) (x - y) + η y := by
    filter_upwards [hinf] with y hy
    have hΦ0 : 0 ≤ ((max ‖x - y‖ a) ^ (e + 2))⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) _)
    rw [norm_mul, Real.norm_of_nonneg hΦ0, Real.norm_of_nonneg (hη0 y)]
    by_cases hn : ‖x - y‖ < 1
    · have : truncKernel a (e + 2) (x - y) = ((max ‖x - y‖ a) ^ (e + 2))⁻¹ := by
        unfold truncKernel
        rw [Set.indicator_of_mem (show ‖x - y‖ ∈ Iio (1 : ℝ) from hn)]
      rw [this]
      have := mul_le_mul_of_nonneg_left hy hΦ0
      linarith [hη0 y]
    · have h0 : truncKernel a (e + 2) (x - y) = 0 := by
        unfold truncKernel
        rw [Set.indicator_of_notMem (show ‖x - y‖ ∉ Iio (1 : ℝ) from hn)]
      rw [h0, mul_zero, zero_add]
      have hm : 1 ≤ max ‖x - y‖ a := le_trans (not_lt.mp hn) (le_max_left _ _)
      have : ((max ‖x - y‖ a) ^ (e + 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hm)
      calc ((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y ≤ 1 * η y :=
            mul_le_mul_of_nonneg_right this (hη0 y)
        _ = η y := one_mul _
  have hint : Integrable (fun y => ((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y) :=
    hRint.mono' ((hΦ.aestronglyMeasurable).mul hη.aestronglyMeasurable) hbound
  refine ⟨hint, ?_⟩
  calc ∫ y, ((max ‖x - y‖ a) ^ (e + 2))⁻¹ * η y
      ≤ ∫ y, (Minf * truncKernel a (e + 2) (x - y) + η y) := by
        refine integral_mono_ae hint hRint ?_
        filter_upwards [hbound] with y hy
        exact (le_abs_self _).trans (by simpa using hy)
    _ = Minf * (∫ z, truncKernel a (e + 2) z) + ∫ y, η y := by
        rw [integral_add (hTcomp.const_mul Minf) hη, MeasureTheory.integral_const_mul, hTc]
    _ ≤ Minf * (4 * Real.pi * (∫ r in (0 : ℝ)..1, ((max r a) ^ e)⁻¹)) + M₁ := by
        have := mul_le_mul_of_nonneg_left hTbound hM
        linarith
    _ = _ := by ring

end TerminalFieldCoulomb.Potential
