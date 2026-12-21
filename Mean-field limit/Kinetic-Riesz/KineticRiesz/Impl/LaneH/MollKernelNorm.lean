module

public import KineticRiesz.Impl.LaneD.FieldConv
public import Mathlib.Analysis.Convolution

/-!
# lem:local, node N3d-c2: convolution with a probability density is a contraction (author H)

Interface Workers/H/shared/N3d_interface.lean.txt (v3, 80c1ac85…), statements copied byte-for-byte.
Source l.9629-9633 (`‖χ_ε ⋆ h‖_∞ ≤ ‖h‖_∞`, `‖χ_ε ⋆ h‖_1 ≤ ‖h‖_1`, used for bounds uniform in `ε`).
-/

set_option autoImplicit false

public section

noncomputable section

namespace KineticRiesz.Impl.LaneH.MollKernel

open MeasureTheory
open KineticRiesz.Impl.LaneD.FieldConv

theorem integrable_of_integral_eq_one {d : ℕ} {χ : Pos d → ℝ} (hχ1 : ∫ x, χ x = 1) :
    Integrable χ := by
  by_contra h
  rw [integral_undef h] at hχ1
  norm_num at hχ1

/-- **N3d-c2 (sup).** Convolution with a probability density does not increase the sup norm. -/
theorem norm_conv_le_of_mollifier {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : Pos d → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∫ x, χ x = 1) {G : Pos d → F} {A : ℝ}
    (hA : ∀ y, ‖G y‖ ≤ A) (x : Pos d) : ‖conv χ G x‖ ≤ A := by
  have hχi := integrable_of_integral_eq_one hχ1
  unfold conv
  calc ‖∫ y, χ y • G (x - y)‖ ≤ ∫ y, χ y * A :=
        norm_integral_le_of_norm_le (hχi.mul_const A) (ae_of_all _ fun y => by
          rw [norm_smul, Real.norm_of_nonneg (hχ0 y)]
          exact mul_le_mul_of_nonneg_left (hA _) (hχ0 y))
    _ = A := by rw [integral_mul_const, hχ1, one_mul]

theorem conv_eq_convolution {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : Pos d → ℝ) (G : Pos d → F) :
    conv χ G = convolution χ G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  simp [conv, convolution_def]

/-- **N3d-c2 (`L¹`).** Convolution with a probability density does not increase the `L¹` norm. -/
theorem integral_norm_conv_le_of_mollifier {d : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {χ : Pos d → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∫ x, χ x = 1)
    {G : Pos d → F} (hG : Integrable G) :
    Integrable (conv χ G) ∧ ∫ x, ‖conv χ G x‖ ≤ ∫ x, ‖G x‖ := by
  have hχi := integrable_of_integral_eq_one hχ1
  have hint : Integrable (conv χ G) := by
    rw [conv_eq_convolution]
    exact hχi.integrable_convolution _ hG
  have hnG : Integrable fun x => ‖G x‖ := hG.norm
  have hint2 : Integrable (conv χ fun x => ‖G x‖) := by
    rw [conv_eq_convolution]
    exact hχi.integrable_convolution _ hnG
  refine ⟨hint, ?_⟩
  have hpt : ∀ x, ‖conv χ G x‖ ≤ conv χ (fun x => ‖G x‖) x := fun x => by
    unfold conv
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (ae_of_all _ fun y => ?_)))
    simp only [norm_smul, Real.norm_of_nonneg (hχ0 y), smul_eq_mul]
  calc ∫ x, ‖conv χ G x‖ ≤ ∫ x, conv χ (fun x => ‖G x‖) x :=
        integral_mono hint.norm hint2 hpt
    _ = ∫ x, ‖G x‖ := by
        rw [conv_eq_convolution, integral_convolution _ hχi hnG]
        simp [hχ1]

end KineticRiesz.Impl.LaneH.MollKernel
