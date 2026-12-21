module

public import KineticRiesz.Pro.ClassExitYoung
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

/-- A trajectory with integral exit must spend at least one unit of excess
above the comparison ODE. The time integrand D is frozen at zero after exit. -/
theorem integral_exit_residual {I D : ℝ → ℝ} {T c C L r : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : IntervalIntegrable D volume 0 T)
    (hI : ∀ t ∈ Icc (0 : ℝ) T, I t = ∫ u in (0 : ℝ)..t, D u)
    (hr : ((C + 3*L/c)*T + 1/c) * Real.exp ((2/c)*T) < r) (he : r ≤ I T) :
    1 ≤ ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (residual c C L (I t) (D t)) := by
  let F := fun t => residual c C L (I t) (D t)
  have hi : ContinuousOn I (Icc (0 : ℝ) T) := by
    have hh := intervalIntegral.continuousOn_primitive_interval' hD
      (left_mem_uIcc (a := (0 : ℝ)) (b := T))
    rw [uIcc_of_le hT] at hh
    exact hh.congr hI
  have hF : IntervalIntegrable F volume 0 T := by
    have hD' := (hD.sub (intervalIntegrable_const (c := C))).const_mul c
    have hI' := (hi.intervalIntegrable_of_Icc (μ := volume) hT).const_mul 2
    have h := (hD'.sub hI').sub (intervalIntegrable_const (c := 3*L))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at h ⊢
    exact Integrable.pos_part h
  have hF0 : ∀ t, 0 ≤ F t := fun _ => le_max_right _ _
  have hF' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hF
  change 1 ≤ ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (F t)
  rw [← ofReal_integral_eq_lintegral_ofReal hF' (Eventually.of_forall hF0),
      ← intervalIntegral.integral_of_le hT]
  suffices h : 1 ≤ ∫ t in (0 : ℝ)..T, F t by simpa using ENNReal.ofReal_le_ofReal h
  by_contra! hsmall
  have hstep : ∀ t ∈ Icc (0 : ℝ) T, I t ≤ (C + 3*L/c)*T + 1/c + (2/c) * ∫ u in (0 : ℝ)..t, I u := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hFi := (hF.mono_set hsub).const_mul (1/c)
    have hIi := ((hi.intervalIntegrable_of_Icc (μ := volume) hT).mono_set hsub).const_mul (2/c)
    have hq : (∫ u in (0 : ℝ)..t, D u) ≤
        ∫ u in (0 : ℝ)..t, ((C + 3*L/c) + (1/c)*F u + (2/c)*I u) := by
      refine intervalIntegral.integral_mono_on ht.1 (hD.mono_set hsub)
        ((intervalIntegrable_const.add hFi).add hIi) (fun u _ => ?_)
      have hu : c * (D u - C) - 2*I u - 3*L ≤ F u := le_max_left _ _
      field_simp
      linarith
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hFi) hIi,
      intervalIntegral.integral_add intervalIntegrable_const hFi, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hq
    have hmo := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall hF0) hF
    rw [hI t ht]
    linarith only [hq, mul_le_mul_of_nonneg_left (hmo.trans hsmall.le) (show 0 ≤ 1/c by positivity),
      mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ C + 3*L/c by positivity)]
  exact (not_le.mpr hr) (he.trans (Impl.Holtsmark.gronwall_integral (by positivity) hi hstep T ⟨hT, le_rfl⟩))

end KineticRiesz.Pro.Class
