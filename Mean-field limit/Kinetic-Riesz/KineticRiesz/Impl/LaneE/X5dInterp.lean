module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# th:main approximation chain, X5d.7 (part I): Lipschitz / L¹ interpolation (PRD-51)

A function `f : Pos d → ℝ` that is `Λ`-Lipschitz at unit scale and has `∫ |f| ≤ δ` is uniformly small:
`|f x| ≤ interpConst d Λ · (δ + δ^{1/(d+1)})`. If `a = |f x|`, then `|f| ≥ a/2` on the ball of radius
`ρ = min(1, a/(2(Λ+1)))` about `x`, so `δ ≥ (a/2) |B₁| ρ^d`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.X5d

open MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Volume of the unit ball of `Pos d`, as a real number. -/
noncomputable def unitBallVol (d : ℕ) : ℝ := volume.real (ball (0 : Pos d) 1)

theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The interpolation constant. -/
noncomputable def interpConst (d : ℕ) (Λ : ℝ) : ℝ :=
  2 / unitBallVol d + (2 ^ (d + 1) * (|Λ| + 1) ^ d / unitBallVol d) ^ ((1 : ℝ) / (d + 1))

theorem interpConst_nonneg (d : ℕ) (Λ : ℝ) : 0 ≤ interpConst d Λ := by
  have := unitBallVol_pos d
  unfold interpConst; positivity

theorem volume_real_ball (x : Pos d) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball x ρ) = ρ ^ d * unitBallVol d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Lower bound for the integral from a lower bound on a ball. -/
theorem mul_le_integral_abs {f : Pos d → ℝ} (hfi : Integrable f) (x : Pos d) {ρ c : ℝ}
    (hρ : 0 < ρ) (hc : ∀ y ∈ ball x ρ, c ≤ |f y|) :
    c * (ρ ^ d * unitBallVol d) ≤ ∫ y, |f y| := by
  have h1 := setIntegral_ge_of_const_le_real (μ := volume) (f := fun y => |f y|) (c := c)
    measurableSet_ball measure_ball_lt_top.ne hc hfi.abs.integrableOn
  rw [volume_real_ball x hρ] at h1
  exact h1.trans (setIntegral_le_integral hfi.abs (Filter.Eventually.of_forall fun y => abs_nonneg _))

/-- Two-case bound. -/
theorem abs_le_interp_aux {f : Pos d → ℝ} (hfi : Integrable f) {Λ δ : ℝ}
    (hlip : ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → |f x - f x'| ≤ Λ * ‖x - x'‖)
    (hδ : ∫ y, |f y| ≤ δ) (x : Pos d) :
    |f x| ≤ 2 * δ / unitBallVol d +
      (2 ^ (d + 1) * (|Λ| + 1) ^ d * δ / unitBallVol d) ^ ((1 : ℝ) / (d + 1)) := by
  have hc := unitBallVol_pos d
  set a := |f x| with ha
  set L := |Λ| + 1 with hL
  have hL0 : 0 < L := by positivity
  have hδ0 : 0 ≤ δ := (integral_nonneg fun y => abs_nonneg (f y)).trans hδ
  have hT0 : 0 ≤ (2 ^ (d + 1) * L ^ d * δ / unitBallVol d) ^ ((1 : ℝ) / (d + 1)) :=
    Real.rpow_nonneg (by positivity) _
  rcases (abs_nonneg (f x)).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by rw [ha]; exact h0.symm
    rw [ha0]; positivity
  set ρ := min 1 (a / (2 * L)) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  have hball : ∀ y ∈ ball x ρ, a / 2 ≤ |f y| := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hy1 : ‖y - x‖ ≤ 1 := hy.le.trans (min_le_left _ _)
    have hy2 : ‖y - x‖ ≤ a / (2 * L) := hy.le.trans (min_le_right _ _)
    have h1 := hlip y x hy1
    have h2 : Λ * ‖y - x‖ ≤ L * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self Λ).trans (by linarith)) (norm_nonneg _)
    have h3 : L * ‖y - x‖ ≤ a / 2 := by
      calc L * ‖y - x‖ ≤ L * (a / (2 * L)) := mul_le_mul_of_nonneg_left hy2 hL0.le
        _ = a / 2 := by field_simp
    have h4 : |f x| - |f y| ≤ |f y - f x| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have hI := (mul_le_integral_abs hfi x hρ0 hball).trans hδ
  by_cases hcase : 1 ≤ a / (2 * L)
  · have hρ1 : ρ = 1 := min_eq_left hcase
    rw [hρ1, one_pow, one_mul] at hI
    have : a ≤ 2 * δ / unitBallVol d := by
      rw [le_div_iff₀ hc]; linarith
    linarith
  · replace hcase := not_le.mp hcase
    have hρa : ρ = a / (2 * L) := min_eq_right hcase.le
    rw [hρa] at hI
    have hpow : a ^ (d + 1) ≤ 2 ^ (d + 1) * L ^ d * δ / unitBallVol d := by
      rw [le_div_iff₀ hc]
      have e : a / 2 * ((a / (2 * L)) ^ d * unitBallVol d) * (2 ^ (d + 1) * L ^ d) =
          a ^ (d + 1) * unitBallVol d := by
        have hLd : L ^ d ≠ 0 := pow_ne_zero _ hL0.ne'
        have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
        rw [div_pow, mul_pow, pow_succ, pow_succ]
        field_simp
      have hk : 0 ≤ 2 ^ (d + 1) * L ^ d := by positivity
      have := mul_le_mul_of_nonneg_right hI hk
      rw [e] at this; linarith
    have hroot : a ≤ (2 ^ (d + 1) * L ^ d * δ / unitBallVol d) ^ ((1 : ℝ) / (d + 1)) := by
      have hn : (d + 1 : ℕ) ≠ 0 := by omega
      have h5 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ)⁻¹)
      rw [Real.pow_rpow_inv_natCast hpos.le hn] at h5
      have e2 : ((1 : ℝ) / (d + 1)) = ((d + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
      rw [e2]; exact h5
    have : 0 ≤ 2 * δ / unitBallVol d := by positivity
    linarith

/-- X5d.7 part I: Lipschitz / L¹ interpolation. -/
theorem abs_le_interp {f : Pos d → ℝ} (hfi : Integrable f) {Λ δ : ℝ}
    (hlip : ∀ x x' : Pos d, ‖x - x'‖ ≤ 1 → |f x - f x'| ≤ Λ * ‖x - x'‖)
    (hδ : ∫ y, |f y| ≤ δ) (x : Pos d) :
    |f x| ≤ interpConst d Λ * (δ + δ ^ ((1 : ℝ) / (d + 1))) := by
  have hc := unitBallVol_pos d
  have hδ0 : 0 ≤ δ := (integral_nonneg fun y => abs_nonneg (f y)).trans hδ
  have h := abs_le_interp_aux hfi hlip hδ x
  set K := 2 ^ (d + 1) * (|Λ| + 1) ^ d / unitBallVol d with hK
  have hK0 : 0 ≤ K := by positivity
  set e := (1 : ℝ) / (d + 1) with he
  have hsplit : (2 ^ (d + 1) * (|Λ| + 1) ^ d * δ / unitBallVol d) ^ e = K ^ e * δ ^ e := by
    rw [← Real.mul_rpow hK0 hδ0, hK]; ring_nf
  rw [hsplit] at h
  have hKe : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  have hde : 0 ≤ δ ^ e := Real.rpow_nonneg hδ0 _
  have h2 : 2 * δ / unitBallVol d = (2 / unitBallVol d) * δ := by ring
  rw [h2] at h
  have h2c : 0 ≤ 2 / unitBallVol d := by positivity
  calc |f x| ≤ 2 / unitBallVol d * δ + K ^ e * δ ^ e := h
    _ ≤ (2 / unitBallVol d + K ^ e) * (δ + δ ^ e) := by
        have h3 := mul_nonneg h2c hde
        have h4 := mul_nonneg hKe hδ0
        have e5 : (2 / unitBallVol d + K ^ e) * (δ + δ ^ e) =
            2 / unitBallVol d * δ + K ^ e * δ ^ e + (2 / unitBallVol d * δ ^ e + K ^ e * δ) := by ring
        linarith
    _ = interpConst d Λ * (δ + δ ^ e) := by rw [interpConst]

end KineticRiesz.Impl.LaneE.X5d
