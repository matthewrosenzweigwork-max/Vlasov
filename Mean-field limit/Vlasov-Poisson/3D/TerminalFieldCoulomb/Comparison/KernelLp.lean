import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.KernelSplit
import TerminalFieldCoulomb.Comparison.Weights

/-!
# `L^p` norm of the local kernel `K_L` and `σ`-integrals (inputs to `eq:allflux`)

For a kernel `K` with `‖K(x)‖ ≤ ‖x‖⁻² 1_{‖x‖<a}` (`x ≠ 0`, the `prep_kernel_split` bound for `K_L`
and for its `ζ`-regularization) and `1 ≤ p < 3/2`:
`∫ ‖K‖^p ≤ 4π a^{3-2p}/(3-2p)`.  For `p = q/(q-1)`, `q ≥ 4` this gives `‖K‖_p ≤ 12π a^{1-3/q} = 12π κ`.
-/

namespace TerminalFieldCoulomb.Comparison

open MeasureTheory Set
open scoped ENNReal

section LocalKernel

/-- The radial majorant `r ↦ r^{-2p} 1_{0<r<a}`. -/
noncomputable def localMajorant (a p : ℝ) (r : ℝ) : ℝ :=
  (Ioo 0 a).indicator (fun r : ℝ => r ^ (-2 * p)) r

theorem localMajorant_nonneg (a p r : ℝ) : 0 ≤ localMajorant a p r := by
  unfold localMajorant
  exact Set.indicator_nonneg (fun r hr => Real.rpow_nonneg hr.1.le _) _

theorem localMajorant_aux {a p : ℝ} {r : ℝ} (hr : 0 < r) :
    r ^ 2 • localMajorant a p r = (Ioo 0 a).indicator (fun r : ℝ => r ^ (2 - 2 * p)) r := by
  unfold localMajorant
  by_cases h : r ∈ Ioo 0 a
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul]
    have : r ^ (2 - 2 * p) = r ^ (2 : ℝ) * r ^ (-2 * p) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    rw [this, Real.rpow_two]
  · simp [Set.indicator_of_notMem h]

theorem integrableOn_localMajorant_aux {a p : ℝ} (hp : p < 3 / 2) :
    IntegrableOn (fun r : ℝ => r ^ 2 • localMajorant a p r) (Ioi 0) := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (2 - 2 * p)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntegrableOn (fun r : ℝ => r ^ (2 - 2 * p)) (Ioo 0 a) := by
    rcases le_or_gt 0 a with ha | ha
    · exact h1.1.mono_set Ioo_subset_Ioc_self
    · simp [Set.Ioo_eq_empty (by linarith : ¬ 0 < a)] 
  have h3 := (h2.integrable_indicator measurableSet_Ioo).integrableOn (s := Ioi 0)
  exact h3.congr_fun (fun r hr => (localMajorant_aux hr).symm) measurableSet_Ioi

theorem integrable_localMajorant {a p : ℝ} (hp : p < 3 / 2) :
    Integrable fun x : Space => localMajorant a p ‖x‖ :=
  Potential.integrable_fun_norm_space.mpr (integrableOn_localMajorant_aux hp)

theorem integral_localMajorant {a p : ℝ} (ha : 0 < a) (hp : p < 3 / 2) :
    ∫ x : Space, localMajorant a p ‖x‖ = 4 * Real.pi * (a ^ (3 - 2 * p) / (3 - 2 * p)) := by
  rw [Potential.integral_fun_norm_space (fun r => localMajorant a p r)]
  have : ∫ r in Ioi (0 : ℝ), r ^ 2 • localMajorant a p r =
      a ^ (3 - 2 * p) / (3 - 2 * p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => localMajorant_aux hr)]
    rw [setIntegral_indicator measurableSet_Ioo]
    have hint : Ioi (0 : ℝ) ∩ Ioo 0 a = Ioo 0 a := by
      ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; tauto
    rw [hint, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by linarith))]
    have hz : (0 : ℝ) ^ (2 - 2 * p + 1) = 0 := Real.zero_rpow (by linarith)
    have e : 2 - 2 * p + 1 = 3 - 2 * p := by ring
    rw [hz, sub_zero, e]
  rw [this, smul_eq_mul]

/-- **`L^p` bound for the local kernel**: if `‖K x‖ ≤ ‖x‖⁻² 1_{‖x‖<a}` for `x ≠ 0` and
`1 ≤ p < 3/2` (so `p > 0`), then `∫ ‖K‖^p ≤ 4π a^{3-2p}/(3-2p)`. -/
theorem lintegral_localKernel_rpow {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {a p : ℝ} (ha : 0 < a) (hp1 : 1 ≤ p) (hp2 : p < 3 / 2) (K : Space → E)
    (hK : ∀ x : Space, x ≠ 0 → ‖K x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0) :
    ∫⁻ x, ‖K x‖ₑ ^ p ≤
      ENNReal.ofReal (4 * Real.pi * (a ^ (3 - 2 * p) / (3 - 2 * p))) := by
  have hp0 : 0 < p := by linarith
  have hae : ∀ᵐ x : Space, x ≠ 0 := by
    have := (Set.countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)
    filter_upwards [this] with x hx using hx
  calc ∫⁻ x, ‖K x‖ₑ ^ p ≤ ∫⁻ x : Space, ENNReal.ofReal (localMajorant a p ‖x‖) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hKx := hK x hx
        unfold localMajorant
        by_cases hxa : ‖x‖ < a
        · rw [Set.indicator_of_mem (show ‖x‖ ∈ Ioo 0 a from ⟨hx0, hxa⟩)]
          simp only [hxa, ite_true] at hKx
          calc ‖K x‖ ^ p ≤ ((‖x‖ ^ 2)⁻¹) ^ p := Real.rpow_le_rpow (norm_nonneg _) hKx hp0.le
            _ = ‖x‖ ^ (-2 * p) := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
                ← Real.rpow_neg (by positivity)]
              congr 1; push_cast; ring
        · simp only [hxa, ite_false] at hKx
          have : ‖K x‖ = 0 := le_antisymm hKx (norm_nonneg _)
          rw [this, Real.zero_rpow hp0.ne']
          exact Set.indicator_nonneg (fun r hr => Real.rpow_nonneg hr.1.le _) _
    _ = ENNReal.ofReal (∫ x : Space, localMajorant a p ‖x‖) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_localMajorant hp2)
          (Filter.Eventually.of_forall fun x => localMajorant_nonneg _ _ _)).symm
    _ = _ := by rw [integral_localMajorant ha hp2]

end LocalKernel

/-- `κ = a^{1-3/q}`. -/
noncomputable def kappa (a q : ℝ) : ℝ := a ^ (1 - 3 / q)

theorem holder_facts {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 4 ≤ q) :
    1 < p ∧ p ≤ 4 / 3 ∧ p = q / (q - 1) ∧ (1 - 3 / q) * p = 3 - 2 * p := by
  have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hp1 : 1 < p := hpq.lt
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have e : p + q = p * q := by
    field_simp at h1; linarith
  refine ⟨hp1, ?_, ?_, ?_⟩
  · -- p = q/(q-1) ≤ 4/3
    have : p * (q - 1) = q := by nlinarith
    nlinarith
  · have : p * (q - 1) = q := by nlinarith
    exact eq_div_of_mul_eq (by linarith) this
  · field_simp
    nlinarith

/-- **`‖K_L‖_p ≤ C κ`** (the corresponding source passage): for `1/p + 1/q = 1`, `q ≥ 4`, `a > 0` and a kernel with
`‖K x‖ ≤ ‖x‖⁻² 1_{‖x‖<a}` (`x ≠ 0`):
`∫ ‖K‖^p ≤ (12π κ)^p`, `κ = a^{1-3/q}`, i.e. `‖K‖_p ≤ 12π κ`. -/
theorem lintegral_localKernel_le_kappa {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {a p q : ℝ} (ha : 0 < a) (hpq : p.HolderConjugate q) (hq : 4 ≤ q)
    (K : Space → E)
    (hK : ∀ x : Space, x ≠ 0 → ‖K x‖ ≤ if ‖x‖ < a then (‖x‖ ^ 2)⁻¹ else 0) :
    ∫⁻ x, ‖K x‖ₑ ^ p ≤ ENNReal.ofReal ((12 * Real.pi * kappa a q) ^ p) := by
  obtain ⟨hp1, hp43, -, hexp⟩ := holder_facts hpq hq
  refine (lintegral_localKernel_rpow ha hp1.le (by linarith) K hK).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hκ : kappa a q ^ p = a ^ (3 - 2 * p) := by
    unfold kappa
    rw [← Real.rpow_mul ha.le, hexp]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.mul_rpow (by positivity) (show 0 ≤ kappa a q from Real.rpow_nonneg ha.le _), hκ]
  have h3 : (0 : ℝ) < 3 - 2 * p := by linarith
  have h12 : 12 * Real.pi ≤ (12 * Real.pi) ^ p :=
    Real.self_le_rpow_of_one_le (by nlinarith [Real.pi_gt_three]) hp1.le
  have hr : 0 < a ^ (3 - 2 * p) := Real.rpow_pos_of_pos ha _
  have h4 : 4 * Real.pi / (3 - 2 * p) ≤ 12 * Real.pi := by
    rw [div_le_iff₀ h3]; nlinarith
  calc 4 * Real.pi * (a ^ (3 - 2 * p) / (3 - 2 * p))
      = (4 * Real.pi / (3 - 2 * p)) * a ^ (3 - 2 * p) := by ring
    _ ≤ (12 * Real.pi) * a ^ (3 - 2 * p) := mul_le_mul_of_nonneg_right h4 hr.le
    _ ≤ (12 * Real.pi) ^ p * a ^ (3 - 2 * p) := mul_le_mul_of_nonneg_right h12 hr.le

end TerminalFieldCoulomb.Comparison
