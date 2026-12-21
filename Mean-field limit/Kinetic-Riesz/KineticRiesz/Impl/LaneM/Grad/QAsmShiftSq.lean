module

public import KineticRiesz.Impl.LaneM.Grad.QAsmYoung
public import KineticRiesz.Impl.LaneC.PairFlow
public import KineticRiesz.Frozen.Shared.Pos

/-!
# prop:gradient G8, node B1': the `L²` bound of the shift defect `T(y) = ∫ B(κ(y - Ξ c))(D c) dc`

Author M (Lane M). Generic. Combines the weighted Cauchy-Schwarz/Tonelli step `lintegral_sq_kernel_le` (B1) with an
image-density hypothesis for `Ξ = X ∘ Φ`:
`∫_y ‖T(y)‖² dy ≤ ‖B‖² · Cim · A² · ∫ ‖D‖²/ω`
where `A ≥ ‖κ‖₁` and `∫ ω · g ∘ Ξ ≤ Cim ∫ g` for every measurable `g ≥ 0`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq

open MeasureTheory KineticRiesz KineticRiesz.Impl.LaneM.Grad.QAsmYoung
open scoped ENNReal

variable {d : ℕ} {S : Type*} [MeasurableSpace S]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Reflected-translated `L¹` norm of the kernel: `∫⁻ x ‖κ (y - x)‖ₑ = ∫⁻ ‖κ‖ₑ`. -/
theorem lintegral_enorm_sub_left (κ : Pos d → F) (hκ : Measurable κ) (y : Pos d) :
    ∫⁻ x, ‖κ (y - x)‖ₑ = ∫⁻ x, ‖κ x‖ₑ :=
  KineticRiesz.Impl.LaneC.PairFlow.lintegral_sub_left_eq_self' (m := fun x => ‖κ x‖ₑ) hκ.enorm y

/-- Translation invariance of the `L¹` norm: `∫⁻ y ‖κ (y - x)‖ₑ = ∫⁻ ‖κ‖ₑ`. -/
theorem lintegral_enorm_sub_right (κ : Pos d → F) (x : Pos d) :
    ∫⁻ y, ‖κ (y - x)‖ₑ = ∫⁻ y, ‖κ y‖ₑ := by
  have := lintegral_add_right_eq_self (μ := (volume : Measure (Pos d))) (fun y => ‖κ y‖ₑ) (-x)
  simpa [sub_eq_add_neg] using this

/-- **B1'.** `L²` bound of the shift defect from an image-density bound, with a measurable majorant
`τ y ≥ ∫⁻ ‖B (κ (y - Ξ c)) (D c)‖ₑ` (so that the image-density hypothesis can be applied to `τ²`, and `‖T y‖ₑ ≤ τ y`
for the Bochner integral `T y`, also after evaluation at a fixed vector). -/
theorem shift_defect_tau (μ : Measure S) [SFinite μ] (B : F →L[ℝ] E →L[ℝ] G) (κ : Pos d → F)
    (hκ : Measurable κ) (Ξ : S → Pos d) (hΞ : Measurable Ξ) (D : S → E) (hD : Measurable D)
    (ω : S → ℝ≥0∞) (hω : Measurable ω) (hω0 : ∀ c, ω c ≠ 0) (hωt : ∀ c, ω c ≠ ⊤)
    (Cim A : ℝ≥0∞) (hκ1 : ∫⁻ x, ‖κ x‖ₑ ≤ A)
    (him : ∀ g : Pos d → ℝ≥0∞, Measurable g → ∫⁻ c, ω c * g (Ξ c) ∂μ ≤ Cim * ∫⁻ x, g x) :
    ∃ τ : Pos d → ℝ≥0∞, Measurable τ ∧
      (∀ y, ∫⁻ c, ‖B (κ (y - Ξ c)) (D c)‖ₑ ∂μ ≤ τ y) ∧
      ∫⁻ y, τ y ^ 2 ≤ ‖B‖ₑ ^ 2 * (Cim * A ^ 2) * ∫⁻ c, ‖D c‖ₑ ^ 2 / ω c ∂μ := by
  set a : S → ℝ≥0∞ := fun c => ‖B‖ₑ * ‖D c‖ₑ with ha
  set Gk : Pos d → S → ℝ≥0∞ := fun y c => ‖κ (y - Ξ c)‖ₑ with hGk
  have ham : Measurable a := measurable_const.mul hD.enorm
  have hGm : Measurable (Function.uncurry Gk) :=
    (hκ.comp (measurable_fst.sub (hΞ.comp measurable_snd))).enorm
  have hτm : Measurable fun y => ∫⁻ c, a c * Gk y c ∂μ := by
    have : Measurable (Function.uncurry fun (y : Pos d) (c : S) => a c * Gk y c) :=
      (ham.comp measurable_snd).mul hGm
    exact this.lintegral_prod_right'
  have hpt : ∀ y, ∫⁻ c, ‖B (κ (y - Ξ c)) (D c)‖ₑ ∂μ ≤ ∫⁻ c, a c * Gk y c ∂μ := fun y => by
    refine lintegral_mono fun c => ?_
    calc ‖B (κ (y - Ξ c)) (D c)‖ₑ ≤ ‖B (κ (y - Ξ c))‖ₑ * ‖D c‖ₑ :=
          (B (κ (y - Ξ c))).le_opENorm _
      _ ≤ ‖B‖ₑ * ‖κ (y - Ξ c)‖ₑ * ‖D c‖ₑ := mul_le_mul' (B.le_opENorm _) le_rfl
      _ = a c * Gk y c := by simp only [ha, hGk]; ring
  have hB : ∀ y, ∫⁻ c, ω c * Gk y c ∂μ ≤ Cim * A := fun y => by
    have hgy : Measurable fun x : Pos d => ‖κ (y - x)‖ₑ :=
      (hκ.comp (measurable_const.sub measurable_id)).enorm
    calc ∫⁻ c, ω c * Gk y c ∂μ = ∫⁻ c, ω c * (fun x : Pos d => ‖κ (y - x)‖ₑ) (Ξ c) ∂μ := rfl
      _ ≤ Cim * ∫⁻ x, ‖κ (y - x)‖ₑ := him _ hgy
      _ = Cim * ∫⁻ x, ‖κ x‖ₑ := by rw [lintegral_enorm_sub_left κ hκ y]
      _ ≤ Cim * A := mul_le_mul' le_rfl hκ1
  have hmain := lintegral_sq_kernel_le μ (volume : Measure (Pos d)) hGm ham hω hω0 hωt hB
  have hinner : ∀ c, ∫⁻ y, Gk y c = ∫⁻ y, ‖κ y‖ₑ := fun c => by
    simp only [hGk]
    exact lintegral_enorm_sub_right κ (Ξ c)
  refine ⟨fun y => ∫⁻ c, a c * Gk y c ∂μ, hτm, hpt, ?_⟩
  calc ∫⁻ y, (∫⁻ c, a c * Gk y c ∂μ) ^ 2
      ≤ Cim * A * ∫⁻ c, a c ^ 2 / ω c * (∫⁻ y, Gk y c) ∂μ := hmain
    _ ≤ Cim * A * ∫⁻ c, a c ^ 2 / ω c * A ∂μ := by
        refine mul_le_mul' le_rfl (lintegral_mono fun c => ?_)
        rw [hinner c]
        exact mul_le_mul' le_rfl hκ1
    _ = ‖B‖ₑ ^ 2 * (Cim * A ^ 2) * ∫⁻ c, ‖D c‖ₑ ^ 2 / ω c ∂μ := by
        have hfm : Measurable fun c => ‖D c‖ₑ ^ 2 / ω c := by
          simp only [div_eq_mul_inv]; exact (hD.enorm.pow_const 2).mul hω.inv
        have : ∀ c, a c ^ 2 / ω c * A = A * (‖B‖ₑ ^ 2 * (‖D c‖ₑ ^ 2 / ω c)) := fun c => by
          simp only [ha]
          rw [mul_pow, mul_div_assoc]; ring
        simp_rw [this]
        rw [lintegral_const_mul _ (hfm.const_mul _), lintegral_const_mul _ hfm]
        ring

end KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq
