import Mathlib
import TerminalFieldCoulomb.Cube.CubeGpDeriv
import TerminalFieldCoulomb.Cube.CubeDiffSym

/-!
# The retained clip compensator at the cube profile (A84 5c, i3; the corresponding source passage, the corresponding source passage)

`cubeCompSrc_le_cubeGp`: with `Gv = C τ a⁻³` from `cubeGp_fderiv_vel_le`, the retained-label
compensator source satisfies `|cubeCompSrc| ≤ 2 k |d| b(s) · (C τ a⁻³) · H_k` a.e.
(the source's "`≤ 2k|d|b‖∇_vu‖_∞ H_k`" with `‖∇_vu‖_∞ ≤ Cτa⁻³`), for `s ∈ [0,t]`, `τ = t - s`.
`abs_integral_pow_mul_le`: the `L^q` step, `|∫ F^{q-1} S'| ≤ c ∫ F^q` from `|S'| ≤ c F`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed

universe u

set_option maxHeartbeats 1600000 in
/-- **i3** `cubeCompSrc_le_cubeGp` (the corresponding source passage): the retained clip compensator costs at most
`2 C k |d| b(s) τ a⁻³ H_k` (almost every retained `Z_k`); `C` depends only on `T, f₀, χ, M, B`. -/
theorem cubeCompSrc_le_cubeGp {T : ℝ} {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ (ρ : Space → ℝ)
      (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space),
      IsC1SpaceField (spaceMollify ρ E) DE →
      (∀ r x, ‖spaceMollify ρ E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3), ∀ s ∈ Icc 0 t,
      ∀ {k m : ℕ} {ψ : Space → ℝ} {ξ : ℝ → ℝ} {b : ℝ → ℝ} {E₀ : ℝ → Space → Space},
        IsClipProfile ξ → ∀ {G : PS (k + m) → ℝ}, Integrable G → (∀ y, 0 ≤ G y) →
        ∀ {w' : Phase1 → ℝ}, Measurable w' → (∀ z, 0 ≤ w' z) → ∀ {Bw : ℝ},
        (∀ z, |w' z| ≤ Bw) → 0 < b s → ∀ d : ℝ,
          ∀ᵐ Z, |cubeCompSrc ψ ξ a b E₀ d (cubeGp P Bm ν ρ E χ a x ℓ t) s G w' Z| ≤
            2 * k * |d| * b s * (C * (t - s) * (a ^ 3)⁻¹) * markedMarginal k m G w' Z := by
  obtain ⟨C, hC0, hC⟩ := cubeGp_fderiv_vel_le.{u} (T := T) hf₀ hχ M B hB
  refine ⟨C, hC0, ?_⟩
  intro Ω _ P _ Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs k m ψ ξ b E₀ hξ G hG hG0 w'
    hwm hw0 Bw hwB hbs d
  have hts : 0 ≤ t - s := by linarith [hs.2]
  exact abs_cubeCompSrc_le_ae hξ hG hG0 hwm hw0 hwB hbs (g := cubeGp P Bm ν ρ E χ a x ℓ t)
    (Gv := C * (t - s) * (a ^ 3)⁻¹) (by positivity)
    (fun z c => hC P Bm hBm ν hν ρ E DE hE hM hDE a ha ha1 t ht x ℓ s hs z c) d

/-- The `L^q` step: if `0 ≤ F`, `F^q` integrable, `F^{q-1} S'` a.e. strongly measurable and
`|S'| ≤ c F` a.e., then `|∫ F^{q-1} S'| ≤ c ∫ F^q`. -/
theorem abs_integral_rpow_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {F S' : α → ℝ}
    {q c : ℝ} (hq : 1 ≤ q) (hF : ∀ x, 0 ≤ F x) (hFi : Integrable (fun x => F x ^ q) μ)
    (hm : AEStronglyMeasurable (fun x => F x ^ (q - 1) * S' x) μ)
    (hS : ∀ᵐ x ∂μ, |S' x| ≤ c * F x) :
    |∫ x, F x ^ (q - 1) * S' x ∂μ| ≤ c * ∫ x, F x ^ q ∂μ := by
  have hpt : ∀ᵐ x ∂μ, ‖F x ^ (q - 1) * S' x‖ ≤ c * F x ^ q := by
    filter_upwards [hS] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hF x) _)]
    calc F x ^ (q - 1) * |S' x| ≤ F x ^ (q - 1) * (c * F x) :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (hF x) _)
      _ = c * F x ^ q := by
          have : F x ^ q = F x ^ (q - 1) * F x := by
            rw [← Real.rpow_add_one' (hF x) (by linarith)]; congr 1; ring
          rw [this]; ring
  have hint : Integrable (fun x => F x ^ (q - 1) * S' x) μ :=
    Integrable.mono' (hFi.const_mul c) hm hpt
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, F x ^ (q - 1) * S' x ∂μ‖ ≤ ∫ x, c * F x ^ q ∂μ :=
        norm_integral_le_of_norm_le (hFi.const_mul c) hpt
    _ = c * ∫ x, F x ^ q ∂μ := integral_const_mul _ _

end TerminalFieldCoulomb.Cube
