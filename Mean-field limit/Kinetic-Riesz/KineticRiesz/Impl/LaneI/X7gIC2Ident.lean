module

public import KineticRiesz.Impl.LaneI.X7gIC2Basic
public import KineticRiesz.Impl.LaneI.X7gIC2Schur

set_option autoImplicit false

/-!
# X7g IC.2 step (b'): `det A_h = m * det (centred second moments)` (source l.8936-8939)

For a nonnegative integrable phase density `h` with finite second moment and positive mass `m = int h`,
`A_h = phaseMat h` has Schur complement `Pi - j j^T / m`, which equals the centred second-moment matrix
`centCov h = int (v - mu) (v - mu)^T h` with `mu = j / m`. Hence `det A_h = m * det (centCov h)`;
`centCov h = m * Sigma` in the source's notation, so `det A_h = m^(d+1) det Sigma`.
-/

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC2

open MeasureTheory

/-- First moment (momentum) coordinate `j_k = int v_k h dv`. -/
noncomputable def mom1 {d : ℕ} (h : Pos d → ℝ) (k : Fin d) : ℝ := ∫ v : Pos d, v k * h v

/-- Mean velocity `mu_k = j_k / m`. -/
noncomputable def cmean {d : ℕ} (h : Pos d → ℝ) (k : Fin d) : ℝ := mom1 h k / ∫ v : Pos d, h v

/-- Centred second-moment matrix `int (v - mu) (v - mu)^T h dv` (equal to `m * Sigma`). -/
noncomputable def centCov {d : ℕ} (h : Pos d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l => ∫ v : Pos d, (v k - cmean h k) * (v l - cmean h l) * h v

theorem coord_continuous {d : ℕ} (k : Fin d) : Continuous fun v : Pos d => v k :=
  PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k

theorem integrable_coord_mul {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume)
    (k : Fin d) : Integrable (fun v : Pos d => v k * h v) volume := by
  refine Integrable.mono' (hint.add hint2)
    ((coord_continuous k).aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
  filter_upwards with v
  have h1 : |v k| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v k
    simpa [Real.norm_eq_abs] using this
  have h2 : |v k| ≤ 1 + ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  have h3 := h0 v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h3, Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

theorem integrable_coord_mul_coord_mul {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume)
    (k l : Fin d) : Integrable (fun v : Pos d => v k * v l * h v) volume := by
  refine Integrable.mono' hint2
    (((coord_continuous k).aestronglyMeasurable.mul
      (coord_continuous l).aestronglyMeasurable).mul hint.aestronglyMeasurable) ?_
  filter_upwards with v
  have h1 : |v k| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v k
    simpa [Real.norm_eq_abs] using this
  have h2 : |v l| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v l
    simpa [Real.norm_eq_abs] using this
  have h3 := h0 v
  have h4 : |v k| * |v l| ≤ ‖v‖ ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h3]
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]

theorem integrable_centred_mul {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v)
    (hint : Integrable h volume) (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume)
    (k l : Fin d) (a c : ℝ) :
    Integrable (fun v : Pos d => (v k - a) * (v l - c) * h v) volume := by
  have e : ∀ v : Pos d, (v k - a) * (v l - c) * h v =
      v k * v l * h v - c * (v k * h v) - a * (v l * h v) + a * c * h v := by
    intro v; ring
  simp only [e]
  exact ((((integrable_coord_mul_coord_mul h0 hint hint2 k l).sub
    ((integrable_coord_mul h0 hint hint2 k).const_mul c)).sub
    ((integrable_coord_mul h0 hint hint2 l).const_mul a)).add (hint.const_mul (a * c)))

theorem augVec_zero {d : ℕ} (v : Pos d) : augVec v 0 = 1 := by simp [augVec]

theorem augVec_succ {d : ℕ} (v : Pos d) (k : Fin d) : augVec v k.succ = v k := by simp [augVec]

theorem phaseMat_zero_zero {d : ℕ} (h : Pos d → ℝ) : phaseMat h 0 0 = ∫ v : Pos d, h v := by
  simp [phaseMat, augVec_zero]

theorem phaseMat_zero_succ {d : ℕ} (h : Pos d → ℝ) (k : Fin d) : phaseMat h 0 k.succ = mom1 h k := by
  simp [phaseMat, augVec_zero, augVec_succ, mom1]

theorem phaseMat_succ_zero {d : ℕ} (h : Pos d → ℝ) (k : Fin d) : phaseMat h k.succ 0 = mom1 h k := by
  simp [phaseMat, augVec_zero, augVec_succ, mom1]

theorem phaseMat_succ_succ {d : ℕ} (h : Pos d → ℝ) (k l : Fin d) :
    phaseMat h k.succ l.succ = ∫ v : Pos d, v k * v l * h v := by
  simp [phaseMat, augVec_succ]

/-- The centred second moment equals `Pi_kl - j_k j_l / m`. -/
theorem centCov_apply {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (hm : ∫ v : Pos d, h v ≠ 0)
    (k l : Fin d) :
    centCov h k l = (∫ v : Pos d, v k * v l * h v) - mom1 h k * mom1 h l / ∫ v : Pos d, h v := by
  have e : ∀ v : Pos d, (v k - cmean h k) * (v l - cmean h l) * h v =
      v k * v l * h v - cmean h l * (v k * h v) - cmean h k * (v l * h v) +
        cmean h k * cmean h l * h v := by
    intro v; ring
  have i1 := integrable_coord_mul_coord_mul h0 hint hint2 k l
  have i2 := (integrable_coord_mul h0 hint hint2 k).const_mul (cmean h l)
  have i3 := (integrable_coord_mul h0 hint hint2 l).const_mul (cmean h k)
  have i4 := hint.const_mul (cmean h k * cmean h l)
  have i12 : Integrable (fun v : Pos d => v k * v l * h v - cmean h l * (v k * h v)) volume :=
    i1.sub i2
  have i123 : Integrable (fun v : Pos d => v k * v l * h v - cmean h l * (v k * h v) -
      cmean h k * (v l * h v)) volume := i12.sub i3
  simp only [centCov, Matrix.of_apply, e]
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have e2 : cmean h l * (∫ v : Pos d, v k * h v) = mom1 h l * mom1 h k / ∫ v : Pos d, h v := by
    simp only [cmean, mom1]; ring
  have e3 : cmean h k * (∫ v : Pos d, v l * h v) = mom1 h k * mom1 h l / ∫ v : Pos d, h v := by
    simp only [cmean, mom1]; ring
  have e4 : cmean h k * cmean h l * (∫ v : Pos d, h v) = mom1 h k * mom1 h l / ∫ v : Pos d, h v := by
    simp only [cmean]; field_simp
  rw [e2, e3, e4]
  ring

/-- Step (b'): `det A_h = m * det (centCov h)` for positive mass. -/
theorem det_phaseMat_eq {d : ℕ} {h : Pos d → ℝ} (h0 : ∀ v, 0 ≤ h v) (hint : Integrable h volume)
    (hint2 : Integrable (fun v : Pos d => ‖v‖ ^ 2 * h v) volume) (hm : ∫ v : Pos d, h v ≠ 0) :
    (phaseMat h).det = (∫ v : Pos d, h v) * (centCov h).det := by
  have hA : phaseMat h 0 0 ≠ 0 := by rw [phaseMat_zero_zero]; exact hm
  rw [det_eq_schur (phaseMat h) hA, phaseMat_zero_zero]
  congr 2
  ext k l
  rw [Matrix.of_apply, phaseMat_succ_succ, phaseMat_succ_zero, phaseMat_zero_succ,
    centCov_apply h0 hint hint2 hm]

end KineticRiesz.Impl.LaneI.X7gIC2
