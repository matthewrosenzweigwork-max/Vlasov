import Mathlib
import TerminalFieldCoulomb.Glassey.Analytic.DensityC1
import TerminalFieldCoulomb.Prescribed.PresTilt
import TerminalFieldCoulomb.Prescribed.PresDuhamel
import TerminalFieldCoulomb.Prescribed.PresBochner
import TerminalFieldCoulomb.Prescribed.FlowMarginal
import TerminalFieldCoulomb.Prescribed.TestHBounded
import TerminalFieldCoulomb.Comparison.FarField
import TerminalFieldCoulomb.Potential.PresKernelIntegrals

/-!
# `pres_normalizer` (supporting estimate, manuscript the corresponding source passage)

For the prescribed process with field `clampField 1 f T` (advisory A4), `h = K_χ,a^ℓ(x - ·)`,
`Z = ∫ f₀ P_{0,t} e^{d h}` and every `d` with `|d| a⁻² ≤ 1`:

`|log Z - d E^ℓ(t,x)| ≤ C_T (|d| (ν log(2/a) + a²) + d²/a)`,   (reference:normalizer)

with `C` chosen before `(Ω, P, B, ν, a, t, x, ℓ, d)` (advisory A5). The proof is the source's:
`pres_duhamel` (the `ν log(2/a)` term), the registered far-field bias `pres_far_field'`
(`|(K_a - K) * ρ_t| ≤ C_T a²`, the corresponding source passage; the `a²` term), the kernel integrals together with the
Bochner form of `pres_flow_volume` for `f₀` (`∫ h² η ≤ C/a`, the corresponding source passage) and the Taylor/Jensen step
(`abs_log_tilt_sub_le`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

/-- `∫ f_t h` is the `ℓ`-th component of the mollified field `K_a * ρ_t` (the corresponding source passage). -/
theorem integral_phase_testH {T : ℝ} {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {χ : Space → ℝ} (hχ : IsRadialMollifier χ) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : Space) (ℓ : Fin 3) :
    ∫ z, f t z * testH χ a x ℓ z =
      (∫ y, spatialDensity f t y • kernelSmooth χ a (x - y)) ℓ := by
  obtain ⟨R, -, hB⟩ := exists_isC1Bounded hf hfs T
  have hA := IsC1Bounded.toAnalytic hB
  have hfc : Continuous (f t) := Analytic.continuous_slice hA ht
  have hfcs : HasCompactSupport (f t) := Analytic.hasCompactSupport_slice hA ht
  have hhc : Continuous (testH χ a x ℓ) :=
    (hχ.contDiff_kernelComponent ha x ℓ).continuous.comp continuous_pos
  obtain ⟨-, -, hfub⟩ := Analytic.integral_phase_eq (H := fun z => f t z * testH χ a x ℓ z)
    (hfc.mul hhc) hfcs.mul_right
  have hρ : Continuous (spatialDensity f t) := (Analytic.contDiff_spatialDensity hA ht).continuous
  have hρs : HasCompactSupport (spatialDensity f t) := Analytic.hasCompactSupport_spatialDensity hA ht
  have hKa : Continuous fun y : Space => kernelSmooth χ a (x - y) :=
    (hχ.contDiff_kernelSmooth ha).continuous.comp (continuous_const.sub continuous_id)
  have hint : Integrable fun y => spatialDensity f t y • kernelSmooth χ a (x - y) :=
    (hρ.smul hKa).integrable_of_hasCompactSupport hρs.smul_right
  have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj ℓ : Space →L[ℝ] ℝ) hint
  rw [hfub]
  have e1 : ∀ y : Space, ∫ v, f t (phase y v) * testH χ a x ℓ (phase y v) =
      spatialDensity f t y * kernelComponent χ a x ℓ y := fun y => by
    have e : ∀ v, testH χ a x ℓ (phase y v) = kernelComponent χ a x ℓ y := fun v => rfl
    simp only [e]
    rw [integral_mul_const]; rfl
  simp_rw [e1]
  simpa [kernelComponent] using hcomm

/-- **`pres_normalizer`** (the corresponding source passage, `reference:normalizer`). -/
theorem pres_normalizer {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → a < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), |d| * (a ^ 2)⁻¹ ≤ 1 →
        |Real.log (testZ P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t) - d * coulombField f t x ℓ| ≤
          C * (|d| * (ν * Real.log (2 / a) + a ^ 2) + d ^ 2 / a) := by
  obtain ⟨Cd, hCd0, hCd⟩ := pres_duhamel.{u} hT hf hfs hf₀ hχ
  obtain ⟨DE, hDE, -, ⟨M, hM0, hM⟩, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨Cη, hCη0, hη⟩ := pres_flow_volume_initial_bochner.{u} hf₀ T M
  obtain ⟨Ck, hCk0, hCk⟩ := hχ.pres_kernel_integrals 1 Cη
  obtain ⟨C₀, hC₀0, hC₀⟩ := hχ.exists_bound_kernelSmooth_zero
  obtain ⟨Cf, hCf0, hCf⟩ := Comparison.pres_far_field' hχ hf hfs T
  set K1 : ℝ := (Real.exp (2 * C₀) + 2 * C₀ + 1) * Ck with hK1
  have hK10 : 0 ≤ K1 := by have := Real.exp_pos (2 * C₀); positivity
  refine ⟨K1 + Cd + Cf, by positivity, ?_⟩
  intro Ω _ P _ Bm hBm ν hν a ha ha1 t ht x ℓ d hd
  have hlog0 : 0 ≤ Real.log (2 / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  set h := kernelComponent χ a x ℓ with hh
  have hhc : Continuous h := (hχ.contDiff_kernelComponent ha x ℓ).continuous
  -- the pointwise bound `|h| ≤ C₀ a⁻²`
  have hbd : ∀ y, |h y| ≤ C₀ * (a ^ 2)⁻¹ := by
    intro y
    have h1 : |h y| ≤ ‖kernelSmooth χ a (x - y)‖ := by
      simpa [hh, kernelComponent, Real.norm_eq_abs] using
        PiLp.norm_apply_le (kernelSmooth χ a (x - y)) ℓ
    refine h1.trans ((hC₀ a ha _).trans (mul_le_mul_of_nonneg_left ?_ hC₀0))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le (le_max_right _ _) 2)
  have hdc : |d| * (C₀ * (a ^ 2)⁻¹) ≤ C₀ := by
    calc |d| * (C₀ * (a ^ 2)⁻¹) = C₀ * (|d| * (a ^ 2)⁻¹) := by ring
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hd hC₀0
      _ = C₀ := mul_one _
  -- the marginal density
  obtain ⟨η, hηm, hη0, hηC, hηi, hη1, -, hηb⟩ :=
    hη P Bm hBm ν hν (clampField 1 f T) DE hDE hM 0 t le_rfl ht.1 ht.2
  have hexp_c : Continuous fun y => Real.exp (d * h y) :=
    Real.continuous_exp.comp (continuous_const.mul hhc)
  have hexp_b : ∀ y, |Real.exp (d * h y)| ≤ Real.exp C₀ := fun y => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc d * h y ≤ |d * h y| := le_abs_self _
      _ = |d| * |h y| := abs_mul _ _
      _ ≤ |d| * (C₀ * (a ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (hbd y) (abs_nonneg d)
      _ ≤ C₀ := hdc
  obtain ⟨-, hm⟩ := hηb h (C₀ * (a ^ 2)⁻¹) hhc.measurable hbd
  obtain ⟨-, hZ⟩ := hηb (fun y => Real.exp (d * h y)) (Real.exp C₀) hexp_c.measurable hexp_b
  have hZeq : testZ P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t = ∫ y, η y * Real.exp (d * h y) := by
    exact hZ
  have hmeq : (∫ z, f₀ z * presTransition P Bm ν (clampField 1 f T) 0 t (testH χ a x ℓ) z) =
      ∫ y, η y * h y := hm
  -- kernel integrals against `η`
  obtain ⟨-, ⟨-, hk2⟩, -⟩ := hCk a ha ha1 x ℓ η hηi hη0 (by rw [hη1]) (Eventually.of_forall hηC)
  have hS : ∫ y, η y * h y ^ 2 ≤ Ck / a := by
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))) hk2
    simp only [hh]
    rw [sq_abs, mul_comm]
  have hcon := abs_log_tilt_sub_le hη0 hηi hη1 hhc hbd hS hdc
  -- the three pieces
  set m := ∫ y, η y * h y with hmdef
  set A := ∫ z, f t z * testH χ a x ℓ z with hA
  have hP1 : |Real.log (∫ y, η y * Real.exp (d * h y)) - d * m| ≤ K1 * (d ^ 2 / a) := by
    refine hcon.trans (le_of_eq ?_)
    rw [hK1]; ring
  have hP2 : |m - A| ≤ Cd * ν * Real.log (2 / a) := by
    rw [← hmeq]
    exact hCd P Bm hBm ν hν a ha ha1 t ht x ℓ
  have hP3 : |A - coulombField f t x ℓ| ≤ Cf * a ^ 2 := by
    rw [hA, integral_phase_testH hf hfs hχ ha ht x ℓ]
    have := hCf a ha t ht x
    refine le_trans ?_ this
    rw [← Real.norm_eq_abs]
    simpa using PiLp.norm_apply_le ((∫ y, spatialDensity f t y • kernelSmooth χ a (x - y)) -
      coulombField f t x) ℓ
  rw [hZeq]
  have e : Real.log (∫ y, η y * Real.exp (d * h y)) - d * coulombField f t x ℓ =
      (Real.log (∫ y, η y * Real.exp (d * h y)) - d * m) + d * (m - A) +
        d * (A - coulombField f t x ℓ) := by ring
  rw [e]
  have h2 : |d * (m - A)| ≤ |d| * (Cd * ν * Real.log (2 / a)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP2 (abs_nonneg d)
  have h3 : |d * (A - coulombField f t x ℓ)| ≤ |d| * (Cf * a ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP3 (abs_nonneg d)
  refine ((abs_add_three _ _ _).trans (add_le_add_three hP1 h2 h3)).trans ?_
  have hd0 := abs_nonneg d
  have hν0 := hν.1
  have q1 : 0 ≤ |d| * (ν * Real.log (2 / a)) := by positivity
  have q2 : 0 ≤ |d| * a ^ 2 := by positivity
  have q3 : 0 ≤ d ^ 2 / a := by positivity
  nlinarith [mul_nonneg hK10 q3, mul_nonneg hCd0 q1, mul_nonneg hCf0 q2, mul_nonneg hK10 q1,
    mul_nonneg hK10 q2, mul_nonneg hCd0 q2, mul_nonneg hCd0 q3, mul_nonneg hCf0 q1,
    mul_nonneg hCf0 q3]

end TerminalFieldCoulomb.Prescribed
