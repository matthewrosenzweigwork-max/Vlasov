import Mathlib
import TerminalFieldCoulomb.Cube.RieszTIntegrable
import TerminalFieldCoulomb.Cube.SignedEstimate
import TerminalFieldCoulomb.Prescribed.PresNormalizer
import TerminalFieldCoulomb.Hierarchy.RecNoclipInterp

/-!
# The residual ↔ `cubeSignedD`/`rieszTVec` bridge (for `cube_volterra`, the corresponding source passage)

`cube_residual_uniform` controls, per component `ℓ`,
`D_t^ℓ(x) = N⁻¹ ∑ⱼ (K∗φ_a)^ℓ(x - Xⱼ) - ∫ f_t h` minus `∫₀ᵗ (T_{s,t}c)^ℓ(x) ds`, while
`volterra_core` consumes the vector residual `‖D_t(x) - ∫₀ᵗ T_{s,t}c(x) ds‖` with
`D_t = cubeSignedD φ a N X ρ_t` and `T_{s,t}c = rieszTVec`.

* `cubeSignedD_apply_eq_residualD`: `(cubeSignedD φ a N X ρ_t x)^ℓ` is exactly the residual's
  `N⁻¹ ∑ⱼ kernelComponent φ a x ℓ (Xⱼ) - ∫ f t z * testH φ a x ℓ z` (`t ≥ 0`, VP solution `f`);
* `norm_cubeSignedD_sub_intervalIntegral_le`: componentwise residual `≤ ρ` and interval
  integrability give the vector residual `≤ √3 ρ`;
* `norm_cubeSignedD_sub_intervalIntegral_clip_le`: the same along a measurable phase path with
  the clip `cᵢ(s) = clipTerm ψ ξ a b E N s X(s)` (`ψ` arbitrary, e.g. `selfConv φ`; constant
  `b > 0`), with interval integrability discharged by `intervalIntegrable_rieszTVec`
  (`‖cᵢ‖ ≤ 2b` from `norm_clipTerm_le`).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory Set Function
open scoped ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Hierarchy

/-- **The bridge**: the `ℓ`-th component of `D_t = (K∗φ_a) ∗ (μ^x - ρ_t)` at `x` is the
residual's signed quantity `N⁻¹ ∑ⱼ (K∗φ_a)^ℓ(x - Xⱼ) - ∫ f_t h`. -/
theorem cubeSignedD_apply_eq_residualD {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (N : ℕ) (X : Existence.Cfg N) (x : Space) (ℓ : Fin 3) :
    cubeSignedD φ a N X (spatialDensity f t) x ℓ =
      (N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ (X j) - ∫ z, f t z * testH φ a x ℓ z := by
  rw [integral_phase_testH (T := t) hf hfs hφ ha ⟨ht, le_rfl⟩ x ℓ]
  have e : (cubeSignedD φ a N X (spatialDensity f t) x) ℓ =
      (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) (cubeSignedD φ a N X (spatialDensity f t) x) :=
    rfl
  rw [e, cubeSignedD, empSmoothField, map_sub, map_smul, map_sum]
  simp [kernelComponent]

/-- **Component residuals give the vector residual**: if `s ↦ T_{s,t}[c(s)](x)` is interval
integrable on `[0, t]` and every component of `D_t(x) - ∫₀ᵗ T c` (in the residual's form) is at
most `ρ`, then `‖D_t(x) - ∫₀ᵗ T_{s,t}[c(s)](x) ds‖ ≤ √3 ρ`. -/
theorem norm_cubeSignedD_sub_intervalIntegral_le {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {φ : Space → ℝ} (hφ : IsRadialMollifier φ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Bm : ℝ≥0 → Ω → Space} {ν : ℝ}
    {E : ℝ → Space → Space} (N : ℕ) (X : Existence.Cfg N) {Z : ℝ → Fin N → Phase}
    {c : ℝ → Fin N → Space} (x : Space)
    (hI : IntervalIntegrable (fun s => rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) volume 0 t)
    {ρ : ℝ}
    (hres : ∀ ℓ : Fin 3, |((N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ (X j) -
        ∫ z, f t z * testH φ a x ℓ z) -
        ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N (Z s) (c s) x ℓ| ≤ ρ) :
    ‖cubeSignedD φ a N X (spatialDensity f t) x -
        ∫ s in (0 : ℝ)..t, rieszTVec P Bm ν E φ a s t N (Z s) (c s) x‖ ≤ √3 * ρ := by
  refine norm_le_sqrt_three_mul fun ℓ => ?_
  have hcomm := (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ).intervalIntegral_comp_comm hI
  have e1 : (cubeSignedD φ a N X (spatialDensity f t) x -
      ∫ s in (0 : ℝ)..t, rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) ℓ =
      cubeSignedD φ a N X (spatialDensity f t) x ℓ -
        (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ)
          (∫ s in (0 : ℝ)..t, rieszTVec P Bm ν E φ a s t N (Z s) (c s) x) := rfl
  rw [e1, ← hcomm, cubeSignedD_apply_eq_residualD hf hfs hφ ha ht N X x ℓ]
  simpa [rieszTVec] using hres ℓ

/-- **The vector residual along a clipped path** (`ψ` the clip mollifier, e.g. `selfConv φ`,
constant `b > 0`, the same field `E` in the clip and the flow): for a measurable phase path `Z`
with positions `X(s) = (Z s ·).pos`, component residuals `≤ ρ` at `t` give
`‖D_t(x) - ∫₀ᵗ T_{s,t}[c(s)](x) ds‖ ≤ √3 ρ`, for every `x`. -/
theorem norm_cubeSignedD_sub_intervalIntegral_clip_le {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Bm : ℝ≥0 → Ω → Space} {ν : ℝ} {E : ℝ → Space → Space}
    {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE) {B : ℝ} (hB : 0 ≤ B)
    (hDE : ∀ r x, ‖DE r x‖ ≤ B) (hBm : ∀ r, Measurable (Bm r))
    (hBc : ∀ᵐ ω ∂P, Continuous fun r => Bm r ω) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {ξ : ℝ → ℝ} (hξ : IsClipProfile ξ)
    {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    {Z : ℝ → Fin N → Phase} (hZ : Measurable Z) (x : Space) {ρ : ℝ}
    (hres : ∀ ℓ : Fin 3, |((N : ℝ)⁻¹ * ∑ j, kernelComponent φ a x ℓ ((Z t j).pos) -
        ∫ z, f t z * testH φ a x ℓ z) -
        ∫ s in (0 : ℝ)..t, rieszT P Bm ν E φ a s t N (Z s)
          (fun i => clipTerm ψ ξ a (fun _ => b) E N s (fun j => (Z s j).pos) i) x ℓ| ≤ ρ) :
    ‖cubeSignedD φ a N (fun j => (Z t j).pos) (spatialDensity f t) x -
        ∫ s in (0 : ℝ)..t, rieszTVec P Bm ν E φ a s t N (Z s)
          (fun i => clipTerm ψ ξ a (fun _ => b) E N s (fun j => (Z s j).pos) i) x‖ ≤
      √3 * ρ := by
  have hX : Measurable fun s => fun j => (Z s j).pos :=
    measurable_pi_iff.2 fun j => posL.continuous.measurable.comp
      ((measurable_pi_apply j).comp hZ)
  have hc := measurable_clipTerm_path hψ hξ ha (b := fun _ => b) measurable_const
    hE.continuous N hX
  have hI := intervalIntegrable_rieszTVec (P := P) (Bm := Bm) (ν := ν) hE hB hDE hBm hBc hφ ha
    ht N hZ hc (Bc := 2 * b) (fun s _ i => norm_clipTerm_le hξ (b := fun _ => b) hb E a N _ i) x
  exact norm_cubeSignedD_sub_intervalIntegral_le hf hfs hφ ha ht N _ x hI hres

end TerminalFieldCoulomb.Cube
