module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# prop:gradient G8 leaf `g8_conv_lip_bounds` (lane AG)

Generic bounds for the convolution-type form `F(y) = ∫ B (κ w) (p0 (y - w)) dw` with `p0` Lipschitz,
`κ` supported in the ball of radius `R`, `‖κ‖₁ ≤ A` and `∫ κ = 0`:
`‖F y‖ ≤ ‖B‖ (L R A)` and `‖F y - F y'‖ ≤ ‖B‖ (A L ‖y - y'‖)`.

Proof. `∫ B (κ w) (p0 y) dw = B (∫ κ) (p0 y) = 0`, so `F y = ∫ B (κ w) (p0 (y - w) - p0 y) dw`, and the
integrand has norm at most `‖B‖ ‖κ w‖ L R` (it vanishes off the ball). For the difference, the
integrand is `B (κ w) (p0 (y - w) - p0 (y' - w))` of norm at most `‖B‖ ‖κ w‖ L ‖y - y'‖`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneAG

open MeasureTheory Set Metric KineticRiesz

/-- Domination by a multiple of `‖κ‖` and `‖κ‖₁ ≤ A` bounds the integral by `c * A`. -/
theorem g8_norm_integral_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : Type*}
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : α → F} {g : α → G}
    (hκm : AEStronglyMeasurable κ μ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hL1 : ∫⁻ y, ‖κ y‖ₑ ∂μ ≤ ENNReal.ofReal A) (hg : ∀ w, ‖g w‖ ≤ c * ‖κ w‖) :
    ‖∫ w, g w ∂μ‖ ≤ c * A := by
  have hκi : Integrable κ μ := ⟨hκm, lt_of_le_of_lt hL1 ENNReal.ofReal_lt_top⟩
  calc ‖∫ w, g w ∂μ‖ ≤ ∫ w, c * ‖κ w‖ ∂μ :=
        norm_integral_le_of_norm_le (hκi.norm.const_mul c) (Filter.Eventually.of_forall hg)
    _ = c * ∫ w, ‖κ w‖ ∂μ := integral_const_mul _ _
    _ ≤ c * A := by
        apply mul_le_mul_of_nonneg_left _ hc
        rw [integral_norm_eq_lintegral_enorm hκm]
        exact ENNReal.toReal_le_of_le_ofReal hA hL1

theorem g8_conv_lip_bounds {d : ℕ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : F →L[ℝ] E →L[ℝ] G) (κ : Pos d → F) (hκm : AEStronglyMeasurable κ volume) (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hsupp : ∀ y : Pos d, R < ‖y‖ → κ y = 0) (hL1 : ∫⁻ y, ‖κ y‖ₑ ≤ ENNReal.ofReal A)
    (hint0 : ∫ y, κ y = 0) (p0 : Pos d → E) (L : ℝ) (hL : 0 ≤ L)
    (hp0 : ∀ x x' : Pos d, ‖p0 x - p0 x'‖ ≤ L * ‖x - x'‖) :
    (∀ y : Pos d, ‖∫ w, B (κ w) (p0 (y - w))‖ ≤ ‖B‖ * (L * R * A)) ∧
    (∀ y y' : Pos d, ‖(∫ w, B (κ w) (p0 (y - w))) - ∫ w, B (κ w) (p0 (y' - w))‖ ≤
      ‖B‖ * (A * L * ‖y - y'‖)) := by
  have hκi : Integrable κ volume := ⟨hκm, lt_of_le_of_lt hL1 ENNReal.ofReal_lt_top⟩
  have hLip : LipschitzWith (Real.toNNReal L) p0 :=
    LipschitzWith.of_dist_le' (fun x x' => by simpa [dist_eq_norm] using hp0 x x')
  have hp0c : Continuous p0 := hLip.continuous
  have hgi : ∀ y : Pos d, Integrable (fun w => B (κ w) (p0 (y - w))) volume := by
    intro y
    have hm : AEStronglyMeasurable (fun w => B (κ w) (p0 (y - w))) volume :=
      B.aestronglyMeasurable_comp₂ hκm
        (hp0c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    refine Integrable.mono' (g := fun w => ‖B‖ * (‖p0 y‖ + L * R) * ‖κ w‖)
      (hκi.norm.const_mul _) hm (Filter.Eventually.of_forall ?_)
    intro w
    by_cases hw : R < ‖w‖
    · simp [hsupp w hw]
    · replace hw := not_lt.mp hw
      have h1 : ‖p0 (y - w)‖ ≤ ‖p0 y‖ + L * R := by
        have h2 : ‖p0 y - p0 (y - w)‖ ≤ L * ‖w‖ := by
          have := hp0 y (y - w)
          rwa [sub_sub_cancel] at this
        calc ‖p0 (y - w)‖ = ‖p0 y - (p0 y - p0 (y - w))‖ := by rw [sub_sub_cancel]
          _ ≤ ‖p0 y‖ + ‖p0 y - p0 (y - w)‖ := norm_sub_le _ _
          _ ≤ ‖p0 y‖ + L * R := by nlinarith [norm_nonneg w]
      calc ‖B (κ w) (p0 (y - w))‖ ≤ ‖B‖ * ‖κ w‖ * ‖p0 (y - w)‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * ‖κ w‖ * (‖p0 y‖ + L * R) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg B.opNorm_nonneg (norm_nonneg _))
        _ = ‖B‖ * (‖p0 y‖ + L * R) * ‖κ w‖ := by ring
  have hkey : ∀ y : Pos d, ∫ w, B (κ w) (p0 (y - w)) = ∫ w, B (κ w) (p0 (y - w) - p0 y) := by
    intro y
    have h0 : ∫ w, B (κ w) (p0 y) = 0 := by
      have := (B.flip (p0 y)).integral_comp_comm hκi
      simp only [ContinuousLinearMap.flip_apply] at this
      rw [this, hint0, map_zero]; simp
    have hdi : Integrable (fun w => B (κ w) (p0 y)) volume := (B.flip (p0 y)).integrable_comp hκi
    have hfun : (fun w => B (κ w) (p0 (y - w) - p0 y)) =
        fun w => B (κ w) (p0 (y - w)) - B (κ w) (p0 y) := by
      ext w; rw [map_sub]
    rw [hfun, integral_sub (hgi y) hdi, h0, sub_zero]
  refine ⟨fun y => ?_, fun y y' => ?_⟩
  · rw [hkey y]
    have := g8_norm_integral_le_mul (μ := volume) (g := fun w => B (κ w) (p0 (y - w) - p0 y)) hκm hA
      (mul_nonneg B.opNorm_nonneg (mul_nonneg hL hR)) hL1 (fun w => by
        by_cases hw : R < ‖w‖
        · simp [hsupp w hw]
        · replace hw := not_lt.mp hw
          have h2 : ‖p0 (y - w) - p0 y‖ ≤ L * R := by
            have := hp0 (y - w) y
            rw [sub_sub_cancel_left, norm_neg] at this
            nlinarith [norm_nonneg w]
          calc ‖B (κ w) (p0 (y - w) - p0 y)‖ ≤ ‖B‖ * ‖κ w‖ * ‖p0 (y - w) - p0 y‖ := B.le_opNorm₂ _ _
            _ ≤ ‖B‖ * ‖κ w‖ * (L * R) :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg B.opNorm_nonneg (norm_nonneg _))
            _ = ‖B‖ * (L * R) * ‖κ w‖ := by ring)
    calc _ ≤ ‖B‖ * (L * R) * A := this
      _ = ‖B‖ * (L * R * A) := by ring
  · rw [← integral_sub (hgi y) (hgi y')]
    have := g8_norm_integral_le_mul (μ := volume)
      (g := fun w => B (κ w) (p0 (y - w)) - B (κ w) (p0 (y' - w))) hκm hA
      (mul_nonneg B.opNorm_nonneg (mul_nonneg hL (norm_nonneg _))) hL1 (fun w => by
        have h2 : ‖p0 (y - w) - p0 (y' - w)‖ ≤ L * ‖y - y'‖ := by
          have := hp0 (y - w) (y' - w)
          rwa [sub_sub_sub_cancel_right] at this
        calc ‖B (κ w) (p0 (y - w)) - B (κ w) (p0 (y' - w))‖
            = ‖B (κ w) (p0 (y - w) - p0 (y' - w))‖ := by rw [map_sub]
          _ ≤ ‖B‖ * ‖κ w‖ * ‖p0 (y - w) - p0 (y' - w)‖ := B.le_opNorm₂ _ _
          _ ≤ ‖B‖ * ‖κ w‖ * (L * ‖y - y'‖) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg B.opNorm_nonneg (norm_nonneg _))
          _ = ‖B‖ * (L * ‖y - y'‖) * ‖κ w‖ := by ring)
    calc _ ≤ ‖B‖ * (L * ‖y - y'‖) * A := this
      _ = ‖B‖ * (A * L * ‖y - y'‖) := by ring

end KineticRiesz.Impl.LaneAG
