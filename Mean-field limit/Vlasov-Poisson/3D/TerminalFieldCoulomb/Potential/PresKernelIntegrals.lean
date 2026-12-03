import Mathlib
import TerminalFieldCoulomb.Frozen.Space
import TerminalFieldCoulomb.Frozen.CoulombForce
import TerminalFieldCoulomb.Potential.Basic
import TerminalFieldCoulomb.Potential.NewtonFormula
import TerminalFieldCoulomb.Potential.KernelSplit
import TerminalFieldCoulomb.Potential.KernelBounds
import TerminalFieldCoulomb.Potential.RadialIntegrals
import TerminalFieldCoulomb.Potential.KernelIntegrals

/-! `pres_kernel_integrals` (the manuscript). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal ContDiff

/-- The `ℓ`-th component of `y ↦ K_a(x - y)`. -/
noncomputable def kernelComponent (ψ : Space → ℝ) (a : ℝ) (x : Space) (ℓ : Fin 3) (y : Space) : ℝ :=
  kernelSmooth ψ a (x - y) ℓ

namespace IsRadialMollifier

variable {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ)
include hψ

theorem contDiff_kernelComponent {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) :
    ContDiff ℝ ∞ (kernelComponent ψ a x ℓ) := by
  have h1 := hψ.contDiff_kernelSmooth ha
  have h2 : ContDiff ℝ ∞ (fun y : Space => x - y) := by fun_prop
  have h3 : ContDiff ℝ ∞ (⇑(EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff _
  exact h3.comp (h1.comp h2)

theorem norm_fderiv_kernelComponent_le {a : ℝ} (ha : 0 < a) (x : Space) (ℓ : Fin 3) (y : Space) :
    ‖fderiv ℝ (kernelComponent ψ a x ℓ) y‖ ≤ ‖fderiv ℝ (kernelSmooth ψ a) (x - y)‖ := by
  have hK : DifferentiableAt ℝ (kernelSmooth ψ a) (x - y) :=
    ((hψ.contDiff_kernelSmooth ha).differentiable (by simp)) _
  have h0 : HasFDerivAt (fun y : Space => x - y) (-(ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_id y).const_sub x
  have h1 := hK.hasFDerivAt.comp y h0
  have h2 := (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).hasFDerivAt.comp y h1
  have hfun : kernelComponent ψ a x ℓ =
      ((EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) ∘ (kernelSmooth ψ a) ∘ fun y : Space => x - y) := by
    funext y; rfl
  rw [hfun, h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun w => ?_)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply]
  calc ‖(EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) ((fderiv ℝ (kernelSmooth ψ a) (x - y)) (-w))‖
      ≤ ‖(fderiv ℝ (kernelSmooth ψ a) (x - y)) (-w)‖ := by
        simpa using PiLp.norm_apply_le ((fderiv ℝ (kernelSmooth ψ a) (x - y)) (-w)) ℓ
    _ ≤ ‖fderiv ℝ (kernelSmooth ψ a) (x - y)‖ * ‖-w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (kernelSmooth ψ a) (x - y)‖ * ‖w‖ := by rw [norm_neg]

theorem exists_bound_kernelSmooth_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z : Space,
      ‖kernelSmooth ψ a z‖ ≤ C * ((max ‖z‖ a) ^ 2)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 0
  exact ⟨C, hC0, fun a ha z => by simpa using hC a ha z⟩

theorem exists_bound_fderiv_kernelSmooth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ z : Space,
      ‖fderiv ℝ (kernelSmooth ψ a) z‖ ≤ C * ((max ‖z‖ a) ^ (1 + 2))⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := hψ.exists_bound_iteratedFDeriv_kernelSmooth 1
  exact ⟨C, hC0, fun a ha z => by
    have := hC a ha z
    rw [norm_iteratedFDeriv_one] at this
    simpa [add_comm] using this⟩

/-- **Node `pres_kernel_integrals`.** `C` depends only on `M₁`, `Minf` and the mollifier `ψ`
(it is chosen before `a`, `x`, `ℓ` and `η`); `h(y) = K_a^ℓ(x - y)`. -/
theorem pres_kernel_integrals (M₁ Minf : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a < 1 → ∀ (x : Space) (ℓ : Fin 3) (η : Space → ℝ),
      Integrable η → (∀ y, 0 ≤ η y) → ∫ y, η y ≤ M₁ → (∀ᵐ y, η y ≤ Minf) →
      (Integrable (fun y => |kernelComponent ψ a x ℓ y| * η y) ∧
        ∫ y, |kernelComponent ψ a x ℓ y| * η y ≤ C) ∧
      (Integrable (fun y => |kernelComponent ψ a x ℓ y| ^ 2 * η y) ∧
        ∫ y, |kernelComponent ψ a x ℓ y| ^ 2 * η y ≤ C / a) ∧
      (Integrable (fun y => ‖fderiv ℝ (kernelComponent ψ a x ℓ) y‖ * η y) ∧
        ∫ y, ‖fderiv ℝ (kernelComponent ψ a x ℓ) y‖ * η y ≤ C * Real.log (2 / a)) := by
  obtain ⟨C₀, hC₀, hK0⟩ := hψ.exists_bound_kernelSmooth_zero
  obtain ⟨C₁, hC₁, hK1⟩ := hψ.exists_bound_fderiv_kernelSmooth
  set m₁ : ℝ := max M₁ 0 with hm₁
  set mi : ℝ := max Minf 0 with hmi
  have hm₁0 : 0 ≤ m₁ := le_max_right _ _
  have hmi0 : 0 ≤ mi := le_max_right _ _
  set B₁ : ℝ := C₀ * (m₁ + 4 * Real.pi * mi) with hB₁
  set B₂ : ℝ := C₀ ^ 2 * (m₁ + 8 * Real.pi * mi) with hB₂
  set B₃ : ℝ := C₁ * (2 * m₁ + 8 * Real.pi * mi) with hB₃
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hB₃0 : 0 ≤ B₃ := by positivity
  refine ⟨B₁ + B₂ + B₃, by positivity, fun a ha ha1 x ℓ η hη hη0 h1 hinf => ?_⟩
  set h := kernelComponent ψ a x ℓ with hh
  have hcd : ContDiff ℝ ∞ h := hψ.contDiff_kernelComponent ha x ℓ
  have hhc : Continuous h := hcd.continuous
  have hdc : Continuous (fun y => ‖fderiv ℝ h y‖) :=
    (hcd.continuous_fderiv (by simp)).norm
  -- pointwise bounds
  have hp0 : ∀ y, |h y| ≤ C₀ * ((max ‖x - y‖ a) ^ 2)⁻¹ := fun y => by
    have h' := PiLp.norm_apply_le (kernelSmooth ψ a (x - y)) ℓ
    rw [Real.norm_eq_abs] at h'
    exact h'.trans (hK0 a ha (x - y))
  have hp1 : ∀ y, ‖fderiv ℝ h y‖ ≤ C₁ * ((max ‖x - y‖ a) ^ (1 + 2))⁻¹ := fun y =>
    (hψ.norm_fderiv_kernelComponent_le ha x ℓ y).trans (hK1 a ha (x - y))
  have hlog : (1 : ℝ) / 2 ≤ Real.log (2 / a) := by
    have h2 : Real.log 2 ≤ Real.log (2 / a) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ ha]; linarith)
    have := Real.log_two_gt_d9
    linarith
  -- the three weighted bounds
  obtain ⟨I2, I2b⟩ := weighted_maxInv_bound ha 0 x hη hη0 h1 hinf
  obtain ⟨I4, I4b⟩ := weighted_maxInv_bound ha 2 x hη hη0 h1 hinf
  obtain ⟨I3, I3b⟩ := weighted_maxInv_bound ha 1 x hη hη0 h1 hinf
  have hJ0 : ∫ r in (0 : ℝ)..1, ((max r a) ^ 0)⁻¹ = 1 := by simp
  have hJ2 := integral_maxInv_two ha ha1.le
  have hJ1 := integral_maxInv_one ha ha1.le
  rw [hJ0] at I2b
  rw [hJ2] at I4b
  rw [hJ1] at I3b
  have hM : 0 ≤ Minf := by
    have : (MeasureTheory.ae (volume : Measure Space)).NeBot :=
      MeasureTheory.ae_neBot.2 (NeZero.ne _)
    obtain ⟨y, hy⟩ := hinf.exists
    exact (hη0 y).trans hy
  have hMi : Minf = mi := (max_eq_left hM).symm
  have hM1 : M₁ ≤ m₁ := le_max_left _ _
  have hlog2 : Real.log (2 / a) = Real.log 2 - Real.log a := Real.log_div (by norm_num) ha.ne'
  have hloga : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1.le
  have hl2 := Real.log_two_gt_d9
  have hinva : (1 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hcont2 : Continuous (fun y : Space => |h y| ^ 2) := hhc.abs.pow 2
  -- integrability
  have hI1 : Integrable (fun y => |h y| * η y) := by
    refine (I2.const_mul C₀).mono' ((hhc.abs.aestronglyMeasurable).mul hη.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hη0 y)]
    calc |h y| * η y ≤ (C₀ * ((max ‖x - y‖ a) ^ (0 + 2))⁻¹) * η y :=
          mul_le_mul_of_nonneg_right (by simpa using hp0 y) (hη0 y)
      _ = C₀ * (((max ‖x - y‖ a) ^ (0 + 2))⁻¹ * η y) := by ring
  have hpow : ∀ y, |h y| ^ 2 ≤ C₀ ^ 2 * ((max ‖x - y‖ a) ^ (2 + 2))⁻¹ := fun y => by
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hp0 y) 2
    refine h0.trans (le_of_eq ?_)
    rw [mul_pow, inv_pow, ← pow_mul]
  have hI2 : Integrable (fun y => |h y| ^ 2 * η y) := by
    refine (I4.const_mul (C₀ ^ 2)).mono' ((hcont2.aestronglyMeasurable).mul hη.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hη0 y)]
    calc |h y| ^ 2 * η y ≤ (C₀ ^ 2 * ((max ‖x - y‖ a) ^ (2 + 2))⁻¹) * η y :=
          mul_le_mul_of_nonneg_right (hpow y) (hη0 y)
      _ = C₀ ^ 2 * (((max ‖x - y‖ a) ^ (2 + 2))⁻¹ * η y) := by ring
  have hI3 : Integrable (fun y => ‖fderiv ℝ h y‖ * η y) := by
    refine (I3.const_mul C₁).mono' ((hdc.aestronglyMeasurable).mul hη.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hη0 y)]
    calc ‖fderiv ℝ h y‖ * η y ≤ (C₁ * ((max ‖x - y‖ a) ^ (1 + 2))⁻¹) * η y :=
          mul_le_mul_of_nonneg_right (hp1 y) (hη0 y)
      _ = C₁ * (((max ‖x - y‖ a) ^ (1 + 2))⁻¹ * η y) := by ring
  refine ⟨⟨hI1, ?_⟩, ⟨hI2, ?_⟩, ⟨hI3, ?_⟩⟩
  · calc ∫ y, |h y| * η y ≤ ∫ y, C₀ * (((max ‖x - y‖ a) ^ (0 + 2))⁻¹ * η y) := by
          refine integral_mono hI1 (I2.const_mul C₀) (fun y => ?_)
          calc |h y| * η y ≤ (C₀ * ((max ‖x - y‖ a) ^ (0 + 2))⁻¹) * η y :=
                mul_le_mul_of_nonneg_right (by simpa using hp0 y) (hη0 y)
            _ = _ := by ring
      _ = C₀ * ∫ y, ((max ‖x - y‖ a) ^ (0 + 2))⁻¹ * η y := integral_const_mul _ _
      _ ≤ C₀ * (M₁ + Minf * (4 * Real.pi * 1)) := mul_le_mul_of_nonneg_left I2b hC₀
      _ ≤ B₁ := by
          rw [hB₁, hMi]
          refine mul_le_mul_of_nonneg_left ?_ hC₀
          nlinarith [Real.pi_pos]
      _ ≤ B₁ + B₂ + B₃ := by linarith
  · calc ∫ y, |h y| ^ 2 * η y ≤ ∫ y, C₀ ^ 2 * (((max ‖x - y‖ a) ^ (2 + 2))⁻¹ * η y) := by
          refine integral_mono hI2 (I4.const_mul _) (fun y => ?_)
          calc |h y| ^ 2 * η y ≤ (C₀ ^ 2 * ((max ‖x - y‖ a) ^ (2 + 2))⁻¹) * η y :=
                mul_le_mul_of_nonneg_right (hpow y) (hη0 y)
            _ = _ := by ring
      _ = C₀ ^ 2 * ∫ y, ((max ‖x - y‖ a) ^ (2 + 2))⁻¹ * η y := integral_const_mul _ _
      _ ≤ C₀ ^ 2 * (M₁ + Minf * (4 * Real.pi * (2 / a - 1))) :=
          mul_le_mul_of_nonneg_left I4b (by positivity)
      _ ≤ B₂ / a := by
          rw [hB₂, hMi]
          have h2a : 0 ≤ 2 / a - 1 := by
            have : 1 ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
            linarith
          have h3 : M₁ + mi * (4 * Real.pi * (2 / a - 1)) ≤ (m₁ + 8 * Real.pi * mi) / a := by
            have e1 : m₁ ≤ m₁ / a := by
              rw [le_div_iff₀ ha]
              nlinarith
            have e2 : mi * (4 * Real.pi * (2 / a - 1)) ≤ 8 * Real.pi * mi / a := by
              have : 2 / a - 1 ≤ 2 / a := by linarith
              have h4 : 0 ≤ mi * (4 * Real.pi) := by positivity
              calc mi * (4 * Real.pi * (2 / a - 1)) = (mi * (4 * Real.pi)) * (2 / a - 1) := by ring
                _ ≤ (mi * (4 * Real.pi)) * (2 / a) := mul_le_mul_of_nonneg_left this h4
                _ = 8 * Real.pi * mi / a := by ring
            calc M₁ + mi * (4 * Real.pi * (2 / a - 1)) ≤ m₁ / a + 8 * Real.pi * mi / a := by
                  linarith
              _ = (m₁ + 8 * Real.pi * mi) / a := by ring
          calc C₀ ^ 2 * (M₁ + mi * (4 * Real.pi * (2 / a - 1)))
              ≤ C₀ ^ 2 * ((m₁ + 8 * Real.pi * mi) / a) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = C₀ ^ 2 * (m₁ + 8 * Real.pi * mi) / a := by ring
      _ ≤ (B₁ + B₂ + B₃) / a := by
          gcongr
          linarith
  · calc ∫ y, ‖fderiv ℝ h y‖ * η y ≤ ∫ y, C₁ * (((max ‖x - y‖ a) ^ (1 + 2))⁻¹ * η y) := by
          refine integral_mono hI3 (I3.const_mul C₁) (fun y => ?_)
          calc ‖fderiv ℝ h y‖ * η y ≤ (C₁ * ((max ‖x - y‖ a) ^ (1 + 2))⁻¹) * η y :=
                mul_le_mul_of_nonneg_right (hp1 y) (hη0 y)
            _ = _ := by ring
      _ = C₁ * ∫ y, ((max ‖x - y‖ a) ^ (1 + 2))⁻¹ * η y := integral_const_mul _ _
      _ ≤ C₁ * (M₁ + Minf * (4 * Real.pi * (1 - Real.log a))) :=
          mul_le_mul_of_nonneg_left I3b hC₁
      _ ≤ B₃ * Real.log (2 / a) := by
          rw [hB₃, hMi]
          have e1 : M₁ ≤ 2 * m₁ * Real.log (2 / a) := by
            have : m₁ ≤ 2 * m₁ * Real.log (2 / a) := by nlinarith
            linarith
          have e2 : mi * (4 * Real.pi * (1 - Real.log a)) ≤ 8 * Real.pi * mi * Real.log (2 / a) := by
            have : 1 - Real.log a ≤ 2 * Real.log (2 / a) := by rw [hlog2]; linarith
            have h4 : 0 ≤ mi * (4 * Real.pi) := by positivity
            calc mi * (4 * Real.pi * (1 - Real.log a)) = (mi * (4 * Real.pi)) * (1 - Real.log a) := by ring
              _ ≤ (mi * (4 * Real.pi)) * (2 * Real.log (2 / a)) :=
                  mul_le_mul_of_nonneg_left this h4
              _ = 8 * Real.pi * mi * Real.log (2 / a) := by ring
          calc C₁ * (M₁ + mi * (4 * Real.pi * (1 - Real.log a)))
              ≤ C₁ * ((2 * m₁ + 8 * Real.pi * mi) * Real.log (2 / a)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hC₁
            _ = C₁ * (2 * m₁ + 8 * Real.pi * mi) * Real.log (2 / a) := by ring
      _ ≤ (B₁ + B₂ + B₃) * Real.log (2 / a) := by
          gcongr
          linarith

end IsRadialMollifier

end TerminalFieldCoulomb.Potential
