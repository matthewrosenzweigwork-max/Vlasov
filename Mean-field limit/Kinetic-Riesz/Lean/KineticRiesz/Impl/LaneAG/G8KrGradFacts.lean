module

public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.LemFieldderKsharp
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# prop:gradient G8 leaf `g8_Kr_grad_facts` (lane AG)

Kernel facts for `κ = D K_r` feeding `g8_conv_lip_bounds` (with `R = 2 r`, `A = C r^(ρ - 1)`):
`D K_r` is measurable, vanishes for `2 r < ‖y‖`, has `‖D K_r‖₁ ≤ C r^(ρ d e - 1)` (`Kr_quant`, the
support in `closedBall 0 (2 r)`, `Measure.addHaar_closedBall`), and `∫ D K_r = 0`
(integration by parts against the constant `1`, `K_r` being `C²` with compact support).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneAG

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ}

theorem g8_Kr_grad_facts (hd : 2 ≤ d) (hs : 0 ≤ s) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hKb : KernelBounds s CK K)
    {χ : Pos d → ℝ} (hχ : IsRadialCutoff χ) {e : ℝ} (hαs : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      Measurable (fderiv ℝ (Kr K χ r)) ∧
      (∀ y : Pos d, 2 * r < ‖y‖ → fderiv ℝ (Kr K χ r) y = 0) ∧
      ∫⁻ y, ‖fderiv ℝ (Kr K χ r) y‖ₑ ≤ ENNReal.ofReal (C * r ^ (rho d e - 1)) ∧
      ∫ y, fderiv ℝ (Kr K χ r) y = 0 := by
  obtain ⟨A, hA0, hA⟩ := Kr_quant hd hs hK2 hKb hχ hαs (r₀ := 1 / 2) (by norm_num)
  set Vb : ℝ := (volume (ball (0 : Pos d) 1)).toReal with hVb
  have hV0 : 0 ≤ Vb := ENNReal.toReal_nonneg
  refine ⟨A * 2 ^ d * Vb, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hcd : ContDiff ℝ 2 (Kr K χ r) := KineticRiesz.Impl.LaneC.LemFieldderAux.Kr_contDiff hχ hK2 hr0
  have hcont : Continuous (fderiv ℝ (Kr K χ r)) := hcd.continuous_fderiv (by norm_num)
  have hfar : ∀ y : Pos d, 2 * r < ‖y‖ → Kr K χ r y = 0 ∧ fderiv ℝ (Kr K χ r) y = 0 :=
    fun y hy => (hA r hr0 hr.2 y).2.2 (Or.inr hy)
  refine ⟨hcont.measurable, fun y hy => (hfar y hy).2, ?_, ?_⟩
  · set A' : ℝ := A * r ^ (-(alpha d e + 1)) with hA'
    have hA'0 : 0 ≤ A' := by positivity
    have hpt : ∀ y, ENNReal.ofReal ‖fderiv ℝ (Kr K χ r) y‖ ≤
        ENNReal.ofReal A' * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := fun y => by
      by_cases hy : y ∈ closedBall (0 : Pos d) (2 * r)
      · rw [indicator_of_mem hy, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal (hA r hr0 hr.2 y).2.1
      · have hy' : 2 * r < ‖y‖ := by
          simpa [mem_closedBall, dist_zero_right] using hy
        rw [(hfar y hy').2, norm_zero, ENNReal.ofReal_zero]
        exact zero_le
    have hball : volume (closedBall (0 : Pos d) (2 * r)) =
        ENNReal.ofReal ((2 * r) ^ d) * ENNReal.ofReal Vb := by
      rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, hVb,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    calc ∫⁻ y, ‖fderiv ℝ (Kr K χ r) y‖ₑ = ∫⁻ y, ENNReal.ofReal ‖fderiv ℝ (Kr K χ r) y‖ := by
          simp only [ofReal_norm]
      _ ≤ ∫⁻ y, ENNReal.ofReal A' * (closedBall (0 : Pos d) (2 * r)).indicator 1 y := lintegral_mono hpt
      _ = ENNReal.ofReal A' * volume (closedBall (0 : Pos d) (2 * r)) := by
          rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
            lintegral_indicator_one measurableSet_closedBall]
      _ = ENNReal.ofReal (A' * ((2 * r) ^ d * Vb)) := by
          rw [hball, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA'0]
      _ = ENNReal.ofReal (A * 2 ^ d * Vb * r ^ (rho d e - 1)) := by
          congr 1
          have hrp : r ^ (-(alpha d e + 1)) * r ^ d = r ^ (rho d e - 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
            congr 1
            unfold rho
            ring
          calc A' * ((2 * r) ^ d * Vb)
              = A * 2 ^ d * Vb * (r ^ (-(alpha d e + 1)) * r ^ d) := by rw [hA', mul_pow]; ring
            _ = A * 2 ^ d * Vb * r ^ (rho d e - 1) := by rw [hrp]
  · have hcs : HasCompactSupport (Kr K χ r) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) (2 * r)) (fun y hy => ?_)
      have hy' : 2 * r < ‖y‖ := by
        simpa [mem_closedBall, dist_zero_right] using hy
      exact (hfar y hy').1
    have hcs' : HasCompactSupport (fderiv ℝ (Kr K χ r)) := hcs.fderiv ℝ
    have hint : Integrable (fderiv ℝ (Kr K χ r)) volume := hcont.integrable_of_hasCompactSupport hcs'
    have hintK : Integrable (Kr K χ r) volume := hcd.continuous.integrable_of_hasCompactSupport hcs
    refine ContinuousLinearMap.ext fun c => ?_
    rw [ContinuousLinearMap.integral_apply hint c]
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := fun _ : Pos d => (1 : ℝ)) (g := Kr K χ r) (v := c)
      (by simp)
      (by simpa using (ContinuousLinearMap.apply ℝ (Pos d) c).integrable_comp hint)
      (by simpa using hintK)
      (fun x _ => differentiableAt_const _)
      (fun x _ => (hcd.differentiable (by norm_num)) x)
    simpa using hibp

end KineticRiesz.Impl.LaneAG
