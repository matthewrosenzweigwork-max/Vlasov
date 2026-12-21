module

public import KineticRiesz.Impl.LaneI.X7gHLSBilinear
public import KineticRiesz.Impl.LaneD.X7gExp

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Filter KineticRiesz
open KineticRiesz.Impl.LaneI.X7gHLS
open scoped ENNReal

/-- Norm interpolation in moment variables, avoiding any finiteness premise on the norms. -/
theorem interp_moment_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ≥0∞} (hF : AEMeasurable F μ) {p r θ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (he : 1 / r = (1 - θ) + θ / p) :
    (∫⁻ x, F x ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ x, F x ∂μ) ^ (1 - θ) * (∫⁻ x, F x ^ p ∂μ) ^ (θ / p) := by
  set u := r * (1 - θ) with hu
  set v := r * (θ / p) with hv
  have hu0 : 0 ≤ u := mul_nonneg hr.le (sub_nonneg.2 hθ')
  have hv0 : 0 ≤ v := by positivity
  have huv : u + v = 1 := by
    rw [hu, hv, ← mul_add, ← he, mul_one_div_cancel hr.ne']
  have hr' : u + p * v = r := by
    rw [hu, hv, show p * (r * (θ / p)) = r * θ by field_simp]
    ring
  have hh := ENNReal.lintegral_mul_norm_pow_le hF (hF.pow_const p) hu0 hv0 huv
  have hpoint : ∀ x, F x ^ u * (F x ^ p) ^ v = F x ^ r := fun x => by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ hu0 (mul_nonneg hp.le hv0), hr']
  simp_rw [hpoint] at hh
  refine (ENNReal.rpow_le_rpow hh (one_div_nonneg.2 hr.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, hu, hv]
  congr 2 <;> field_simp

/-- The mixed HLS step used twice by IC.8. The two density factors are allowed different
time-dependent supports. A uniform slice mass bound is needed only for the first factor. -/
theorem inversecube_mixed_HLS {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : Measure ℝ) (F G : ℝ × Pos d → ℝ≥0∞),
      Measurable F → Measurable G → ∀ m : ℝ≥0∞,
      (∀ᵐ t ∂τ, ∫⁻ x, F (t, x) ≤ m) →
      ∫⁻ t, (∫⁻ x, F (t, x) * ∫⁻ y,
          ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t, y)) ∂τ ≤
        ENNReal.ofReal C * m ^ (1 - 3 / (d : ℝ)) *
          (∫⁻ t, (∫⁻ x, F (t, x) ^ (((d : ℝ) + 3) / (d : ℝ))) ∂τ)
            ^ ((3 / (d : ℝ)) / (((d : ℝ) + 3) / (d : ℝ))) *
          (∫⁻ t, (∫⁻ y, G (t, y) ^ (((d : ℝ) + 3) / (d : ℝ))) ∂τ)
            ^ (1 / (((d : ℝ) + 3) / (d : ℝ))) := by
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set θ := 3 / (d : ℝ) with hθ
  set p := ((d : ℝ) + 3) / (d : ℝ) with hp
  set a := (1 - θ) + θ / p with ha
  set r := 1 / a with hr
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hd0).2 (by linarith)
  have hp1 : 1 < p := (one_lt_div hd0).2 (by linarith)
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have ha0 : 0 < a := add_pos_of_pos_of_nonneg (sub_pos.2 hθ1) (by positivity)
  have help : θ / p < θ := (div_lt_iff₀ hp0).2 (lt_mul_of_one_lt_right hθ0 hp1)
  have ha1 : a < 1 := by linarith
  have hr1 : 1 < r := (one_lt_div ha0).2 ha1
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hra : 1 / r = a := by rw [hr, one_div_one_div]
  have ha' : a = 1 - 3 * θ / ((d : ℝ) + 3) := by
    rw [ha, hp]
    field_simp; ring
  obtain ⟨hsp, htm, -⟩ := KineticRiesz.Impl.LaneD.X7g.inversecube_boost_exponents hd
  have hHLS : 1 / r + 1 / p + 3 / (d : ℝ) = 2 := by
    rw [hra, ha', hp]
    simpa only [hθ, one_div_div] using hsp
  have htime : θ / p + 1 / p = 1 := by
    simpa only [hθ, hp, one_div_div] using htm
  obtain ⟨C, hC, hhs⟩ := hls_enn_core hd hr1 hp1 hHLS
  refine ⟨C, hC, fun τ F G hF hG m hmass => ?_⟩
  set A := fun t => ∫⁻ x, F (t, x) ^ p
  set B := fun t => ∫⁻ x, G (t, x) ^ p
  have hAm : Measurable A := (hF.pow_const p).lintegral_prod_right'
  have hBm : Measurable B := (hG.pow_const p).lintegral_prod_right'
  have hi : ∀ᵐ t ∂τ, (∫⁻ x, F (t, x) ^ r) ^ (1 / r) ≤
      m ^ (1 - θ) * A t ^ (θ / p) := by
    filter_upwards [hmass] with t ht
    exact (interp_moment_inv ((hF.comp measurable_prodMk_left).aemeasurable)
      hp0 hr0 hθ0.le hθ1.le (hra.trans ha)).trans
        (mul_le_mul_left (ENNReal.rpow_le_rpow ht (sub_nonneg.2 hθ1.le)) _)
  have hs : ∀ᵐ t ∂τ, (∫⁻ x, F (t, x) * ∫⁻ y,
        ENNReal.ofReal (‖x - y‖ ^ (-3 : ℝ)) * G (t, y)) ≤
      (ENNReal.ofReal C * m ^ (1 - θ)) * (A t ^ (θ / p) * B t ^ (1 / p)) := by
    filter_upwards [hi] with t ht
    calc _ ≤ ENNReal.ofReal C * ((∫⁻ x, F (t, x) ^ r) ^ (1 / r)) * B t ^ (1 / p) :=
          hhs _ _ (hF.comp measurable_prodMk_left) (hG.comp measurable_prodMk_left)
      _ ≤ ENNReal.ofReal C * (m ^ (1 - θ) * A t ^ (θ / p)) * B t ^ (1 / p) :=
        mul_le_mul_left (mul_le_mul_right ht _) _
      _ = _ := by ac_rfl
  calc _ ≤ ∫⁻ t, (ENNReal.ofReal C * m ^ (1 - θ)) * (A t ^ (θ / p) * B t ^ (1 / p)) ∂τ :=
        lintegral_mono_ae hs
    _ = (ENNReal.ofReal C * m ^ (1 - θ)) * ∫⁻ t, (A t ^ (θ / p) * B t ^ (1 / p)) ∂τ := by
        exact lintegral_const_mul (μ := τ) _
          ((hAm.pow_const (θ / p)).mul (hBm.pow_const (1 / p)))
    _ ≤ _ := by
      rw [mul_assoc (ENNReal.ofReal C * m ^ (1 - θ))]
      exact mul_le_mul_right (ENNReal.lintegral_mul_norm_pow_le (μ := τ) hAm.aemeasurable hBm.aemeasurable
        (by positivity) (by positivity) htime) _

end KineticRiesz.Impl.LaneF.ContinuumUltra
