import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.Integrability

/-!
# Radial truncations of the Coulomb kernel on `ℝ³`

Elementary radial integrals used for Glassey's field estimates (§4.2.4–4.2.5):
the kernel modulus `‖z‖⁻²` truncated to `‖z‖ ≤ R` (`nearTrunc`), to `‖z‖ > R` (`farTrunc`), and
the `5/2`-power of the latter.
-/

namespace TerminalFieldCoulomb.Glassey.Analytic

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

open TerminalFieldCoulomb TerminalFieldCoulomb.Potential

/-- `‖z‖⁻² · 1_{‖z‖ ≤ R}`. -/
noncomputable def nearTrunc (R : ℝ) (z : Space) : ℝ :=
  (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖z‖

/-- `‖z‖⁻² · 1_{‖z‖ > R}`. -/
noncomputable def farTrunc (R : ℝ) (z : Space) : ℝ :=
  (Ioi R).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖z‖

theorem nearTrunc_nonneg (R : ℝ) (z : Space) : 0 ≤ nearTrunc R z :=
  Set.indicator_nonneg (fun r _ => by positivity) _

theorem farTrunc_nonneg (R : ℝ) (z : Space) : 0 ≤ farTrunc R z :=
  Set.indicator_nonneg (fun r _ => by positivity) _

theorem nearTrunc_add_farTrunc (R : ℝ) (z : Space) :
    nearTrunc R z + farTrunc R z = (‖z‖ ^ 2)⁻¹ := by
  unfold nearTrunc farTrunc
  by_cases h : ‖z‖ ≤ R
  · simp [Set.indicator, h, not_lt.mpr h]
  · simp [Set.indicator, h, lt_of_not_ge h]

theorem measurable_nearTrunc (R : ℝ) : Measurable (nearTrunc R) := by
  unfold nearTrunc
  have : Measurable ((Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹)) :=
    (by fun_prop : Measurable fun r : ℝ => (r ^ 2)⁻¹).indicator measurableSet_Iic
  exact this.comp measurable_norm

theorem measurable_farTrunc (R : ℝ) : Measurable (farTrunc R) := by
  unfold farTrunc
  have : Measurable ((Ioi R).indicator (fun r : ℝ => (r ^ 2)⁻¹)) :=
    (by fun_prop : Measurable fun r : ℝ => (r ^ 2)⁻¹).indicator measurableSet_Ioi
  exact this.comp measurable_norm

theorem integrable_nearTrunc (R : ℝ) : Integrable (nearTrunc R) := by
  unfold nearTrunc
  rw [integrable_fun_norm_space]
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 R) := integrableOn_const (by simp)
  have h2 := (h.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)
  refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := hr
  by_cases hrR : r ≤ R
  · have hm : r ∈ Ioc 0 R := ⟨hr0, hrR⟩
    simp only [Set.indicator_of_mem hm, Set.indicator_of_mem (show r ∈ Iic R from hrR), smul_eq_mul]
    field_simp
  · have hm : r ∉ Ioc 0 R := fun h => hrR h.2
    simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show r ∉ Iic R from hrR)]

theorem integral_nearTrunc {R : ℝ} (hR : 0 < R) : ∫ z, nearTrunc R z = 4 * Real.pi * R := by
  unfold nearTrunc
  rw [integral_fun_norm_space (fun r => (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) r)]
  have : ∫ r in Ioi (0 : ℝ), r ^ 2 • (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) r = R := by
    have e : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 • (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) r =
        (Ioc 0 R).indicator (fun _ => (1 : ℝ)) r := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases hrR : r ≤ R
      · have hm : r ∈ Ioc 0 R := ⟨hr0, hrR⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem (show r ∈ Iic R from hrR),
          smul_eq_mul]
        field_simp
      · have hm : r ∉ Ioc 0 R := fun h => hrR h.2
        simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show r ∉ Iic R from hrR)]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_indicator measurableSet_Ioc]
    simp [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, hR.le]
  rw [this, smul_eq_mul]

/-- `(‖z‖⁻² 1_{‖z‖>R})^{5/2} = ‖z‖⁻⁵ 1_{‖z‖>R}`. -/
noncomputable def farPow (R : ℝ) (z : Space) : ℝ :=
  (Ioi R).indicator (fun r : ℝ => r ^ (-5 : ℝ)) ‖z‖

theorem farTrunc_rpow {R : ℝ} (hR : 0 < R) (z : Space) :
    farTrunc R z ^ (5 / 2 : ℝ) = farPow R z := by
  unfold farTrunc farPow
  by_cases h : ‖z‖ ∈ Ioi R
  · simp only [Set.indicator_of_mem h]
    have hr : 0 < ‖z‖ := lt_trans hR h
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hr.le]
    norm_num
  · simp only [Set.indicator_of_notMem h]
    rw [Real.zero_rpow (by norm_num)]

theorem measurable_farPow (R : ℝ) : Measurable (farPow R) := by
  unfold farPow
  have : Measurable ((Ioi R).indicator (fun r : ℝ => r ^ (-5 : ℝ))) :=
    (by fun_prop : Measurable fun r : ℝ => r ^ (-5 : ℝ)).indicator measurableSet_Ioi
  exact this.comp measurable_norm

theorem farPow_aux {R : ℝ} {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ 2 • (Ioi R).indicator (fun r : ℝ => r ^ (-5 : ℝ)) r =
      (Ioi R).indicator (fun r : ℝ => r ^ (-3 : ℝ)) r := by
  have hr0 : 0 < r := hr
  by_cases h : r ∈ Ioi R
  · simp only [Set.indicator_of_mem h, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    norm_num
  · simp [Set.indicator_of_notMem h]

theorem integrable_farPow {R : ℝ} (hR : 0 < R) : Integrable (farPow R) := by
  unfold farPow
  rw [integrable_fun_norm_space]
  have h : IntegrableOn (fun r : ℝ => r ^ (-3 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have h2 := (h.integrable_indicator measurableSet_Ioi).integrableOn (s := Ioi 0)
  exact h2.congr_fun (fun r hr => (farPow_aux hr).symm) measurableSet_Ioi

theorem integral_farPow {R : ℝ} (hR : 0 < R) : ∫ z, farPow R z = 2 * Real.pi * (R ^ 2)⁻¹ := by
  unfold farPow
  rw [integral_fun_norm_space (fun r => (Ioi R).indicator (fun r : ℝ => r ^ (-5 : ℝ)) r)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => farPow_aux hr),
    integral_indicator measurableSet_Ioi]
  rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,
    sup_eq_left.mpr hR.le, integral_Ioi_rpow_of_lt (by norm_num) hR]
  rw [smul_eq_mul]
  have : R ^ (-3 + 1 : ℝ) = (R ^ 2)⁻¹ := by
    rw [show (-3 + 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [this]
  ring

end TerminalFieldCoulomb.Glassey.Analytic
