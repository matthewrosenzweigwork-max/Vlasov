import Mathlib
import TerminalFieldCoulomb.Cube.RieszQRegular

/-!
# The named `‖Q_{s,t}‖_p` bound (manuscript the corresponding source passage)

`eLpNorm_rieszQ_le`: under the occupation bound `N⁻¹ ∑ᵢ wᵢ(x) ≤ A` for all `x` (sup form of
`A_{s,t} ≤ 2C₁`; `A` is arbitrary here), for every `p ≥ 1`,

  `‖Q_{s,t}‖_p ≤ C_Tτ · A^{1-1/p} · (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}`,  `C_Tτ = (t-s) e^{(1+B)(t-s)}`.

This is the composition of `norm_rieszQ_le`, `cube_riesz_Q_bound`, `continuous_rieszQ`,
`continuous_rieszWeight`, `lintegral_rieszWeight` and `rieszWeight_nonneg` (A114 residual).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
  {DE : ℝ → Space → Space →L[ℝ] Space} {φ : Space → ℝ}

/-- **`‖Q_{s,t}‖_p ≤ C_Tτ A^{1-1/p} (N⁻¹ ∑ᵢ |cᵢ|^p)^{1/p}`** (the corresponding source passage) for `p ≥ 1`, under the
sup-form occupation bound `∀ x, N⁻¹ ∑ᵢ wᵢ(x) ≤ A`. -/
theorem eLpNorm_rieszQ_le (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) (hφ : IsRadialMollifier φ) {a : ℝ}
    (ha : 0 < a) {s t : ℝ} (hst : s ≤ t) (N : ℕ) (Z : Fin N → Phase) (c : Fin N → Space)
    {A : ℝ} (hA : ∀ x, (N : ℝ)⁻¹ * ∑ i, rieszWeight P Bm ν E φ a s t (Z i) x ≤ A)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (rieszQ P Bm ν E φ a s t N Z c) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((t - s) * Real.exp ((1 + B) * (t - s)) * A ^ (1 - 1 / p) *
        ((N : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hK : 0 ≤ (t - s) * Real.exp ((1 + B) * (t - s)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp0) ENNReal.ofReal_ne_top
    (continuous_rieszQ hE hB hDE hBm hBc hφ ha hst N Z c).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact cube_riesz_Q_bound (fun i => rieszWeight P Bm ν E φ a s t (Z i))
    (fun i x => rieszWeight_nonneg hφ ha s t (Z i) x)
    (fun i => (continuous_rieszWeight hE.toIsLipSpaceField hBm hBc hφ ha s t (Z i)
      ).measurable.aemeasurable)
    (fun i => le_of_eq (lintegral_rieszWeight hE.toIsLipSpaceField hBm hBc hφ ha s t (Z i)))
    hA c hK (fun x => norm_rieszQ_le hE hB hDE hBm hBc hφ ha hst N Z c x) hp

end TerminalFieldCoulomb.Cube
