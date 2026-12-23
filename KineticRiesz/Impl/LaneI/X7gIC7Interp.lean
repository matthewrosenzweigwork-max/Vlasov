module

public import KineticRiesz.Frozen.Shared.Pos
public import KineticRiesz.Impl.LaneI.X7gHLSBilinear
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# X7g IC.7a, interpolation step

`‖ρ‖_{2d/(2d-3)}^2 ≤ ∫ ρ^{(d+3)/d}` for a probability density `ρ` (Hölder interpolation between `L^1` and `L^{p_*}`,
`θ = p_*/2`), and the resulting bound of the bilinear form with the kernel `|x-y|^{-3}` by `C ∫ ρ^{p_*}`
(`hls_kernel_three`).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneI.X7gIC7Interp

open MeasureTheory KineticRiesz
open scoped ENNReal

/-- Hölder interpolation in lintegral form: `∫ u^{(1-l)+l p} ≤ (∫ u)^{1-l} (∫ u^p)^l`. -/
theorem lintegral_interp {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) {l p : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hp : 0 ≤ p) :
    ∫⁻ a, u a ^ ((1 - l) + l * p) ∂μ ≤ (∫⁻ a, u a ∂μ) ^ (1 - l) * (∫⁻ a, u a ^ p ∂μ) ^ l := by
  have hpq := Real.HolderConjugate.one_sub_inv_inv hl0 hl1
  have h1l : 1 - l ≠ 0 := (sub_pos.2 hl1).ne'
  have hF : AEMeasurable (fun a => u a ^ (1 - l)) μ := hu.pow_const _
  have hG : AEMeasurable (fun a => u a ^ (l * p)) μ := hu.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF hG
  have e1 : ∀ a, (u a ^ (1 - l)) ^ (1 - l)⁻¹ = u a := fun a => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h1l, ENNReal.rpow_one]
  have e2 : ∀ a, (u a ^ (l * p)) ^ l⁻¹ = u a ^ p := fun a => by
    rw [← ENNReal.rpow_mul, show l * p * l⁻¹ = p by field_simp]
  have e3 : ∀ a, u a ^ (1 - l) * u a ^ (l * p) = u a ^ ((1 - l) + l * p) := fun a => by
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hl1.le) (mul_nonneg hl0.le hp)]
  simp only [Pi.mul_apply, e1, e2, e3, one_div, inv_inv] at h
  exact h

/-- The interpolation inequality `‖ρ‖_q^2 ≤ ∫ ρ^{(d+3)/d}` for `q = 2d/(2d-3)` and mass one. -/
theorem eLpNorm_sq_le {d : ℕ} (hd : 4 ≤ d) {ρ : Pos d → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (hmass : ∫⁻ x, ENNReal.ofReal (ρ x) = 1) :
    (eLpNorm ρ (ENNReal.ofReal (2 * (d : ℝ) / (2 * (d : ℝ) - 3))) volume) ^ 2 ≤
      ∫⁻ x, ENNReal.ofReal (ρ x ^ (((d : ℝ) + 3) / d)) := by
  have hd' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * (d : ℝ) - 3 := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; linarith
  have hDne : D ≠ 0 := hDpos.ne'
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = 2 * (d : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = (d : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = ((d : ℝ) + 3) / d := ⟨_, rfl⟩
  rw [← hD, ← hqdef, ← hpdef]
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hl0 : 0 < l := by rw [hldef]; positivity
  have hl1 : l < 1 := by
    rw [hldef]
    exact (div_lt_one hDpos).2 (by rw [hD]; linarith)
  have hp0 : 0 ≤ p := by rw [hpdef]; positivity
  have hqe : (1 - l) + l * p = q := by
    rw [hldef, hpdef, hqdef]
    field_simp
    rw [hD]
    ring
  have hlq : l * (2 / q) = 1 := by
    rw [hqdef, hldef]
    field_simp
  set u : Pos d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x) with hudef
  have hu : Measurable u := ENNReal.measurable_ofReal.comp hm
  have hint := lintegral_interp (μ := volume) hu.aemeasurable hl0 hl1 hp0
  rw [hqe] at hint
  have hup : ∀ x, u x ^ p = ENNReal.ofReal (ρ x ^ p) := fun x => by
    rw [hudef]
    exact ENNReal.ofReal_rpow_of_nonneg (h0 x) hp0
  have hmu : ∫⁻ x, u x = 1 := hmass
  rw [hmu, ENNReal.one_rpow, one_mul] at hint
  simp_rw [hup] at hint
  have hne0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnet : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm : eLpNorm ρ (ENNReal.ofReal q) volume = (∫⁻ x, u x ^ q) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hnet hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal (h0 x)]
  rw [hnorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  calc (∫⁻ x, u x ^ q) ^ (1 / q * ((2 : ℕ) : ℝ))
      ≤ ((∫⁻ x, ENNReal.ofReal (ρ x ^ p)) ^ l) ^ (1 / q * ((2 : ℕ) : ℝ)) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ∫⁻ x, ENNReal.ofReal (ρ x ^ p) := by
        rw [← ENNReal.rpow_mul]
        have : l * (1 / q * ((2 : ℕ) : ℝ)) = 1 := by
          calc l * (1 / q * ((2 : ℕ) : ℝ)) = l * (2 / q) := by push_cast; ring
            _ = 1 := hlq
        rw [this, ENNReal.rpow_one]

/-- `∬ ρ(x) ρ(y) |x-y|^{-3} ≤ C ∫ ρ^{(d+3)/d}` for a probability density `ρ`, `d ≥ 4`. -/
theorem kernel_interp {d : ℕ} (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : Pos d → ℝ, (∀ x, 0 ≤ ρ x) → Measurable ρ →
      ∫⁻ x, ENNReal.ofReal (ρ x) = 1 →
      ∫⁻ x : Pos d, ∫⁻ y : Pos d, ENNReal.ofReal (ρ x * ρ y * ‖x - y‖ ^ (-3 : ℝ)) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (ρ x ^ (((d : ℝ) + 3) / d)) := by
  obtain ⟨C, hC, h⟩ := KineticRiesz.Impl.LaneI.X7gHLS.hls_kernel_three hd
  refine ⟨C, hC, fun ρ h0 hm hmass => (h ρ h0 hm).trans ?_⟩
  exact mul_le_mul_right (eLpNorm_sq_le hd h0 hm hmass) _

end KineticRiesz.Impl.LaneI.X7gIC7Interp
