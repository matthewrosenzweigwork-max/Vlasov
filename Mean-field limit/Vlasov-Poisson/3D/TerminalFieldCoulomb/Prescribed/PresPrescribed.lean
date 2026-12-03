import Mathlib
import TerminalFieldCoulomb.Prescribed.PresProp
import TerminalFieldCoulomb.Prescribed.MollifyVP

/-!
# `prop_prescribed` (supporting estimate, manuscript the corresponding source passage; proof the corresponding source passage)

Assembly of `pres_normalizer` (`reference:normalizer`), `pres_w_estimates`
(`reference:uniform`, and the `p = 1` case of `reference:gradient`) and the interpolation
`∫ |F|^p σ ≤ ‖F‖_∞^{p-1} ∫ |F| σ` (the corresponding source passage).

Conventions. The field is `clampField 1 f T` (A4); `C` is chosen before `(Ω, P, B)` and before
`ν, a, t, x, ℓ, d` (A5); `σ = presWeight = (1 + |z|²)⁻⁸` on phase space; `∇_v w` is
`velGrad`; the `L^p(σ)` norm is `(∫⁻ ofReal(|∇_v w|^p σ))^{1/p}` (lintegral form, no
measurability needed); `a^{-3(1-1/p)}` is the real power `a ^ (-3 * (1 - 1/p))`.
The `w`-bounds and gradient bounds are also exported for every spatial mollification
(`prop_prescribed_mollified`, constants independent of the mollifier, source the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Potential

universe u

theorem inv_pow_three_rpow {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ((a ^ 3)⁻¹) ^ r = a ^ (-3 * r) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le]
  congr 1; push_cast; ring

/-- Interpolation (the corresponding source passage): `∫⁻ F^p σ ≤ S^{p-1} ∫⁻ F σ` for `0 ≤ F ≤ S`, then the `1/p`-th power. -/
theorem lp_of_sup_of_l1 {F σ : Phase → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hσ0 : ∀ z, 0 ≤ σ z) {S I : ℝ}
    (hS : ∀ z, F z ≤ S) (hI0 : 0 ≤ I)
    (hI : ∫⁻ z, ENNReal.ofReal (F z * σ z) ≤ ENNReal.ofReal I) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ z, ENNReal.ofReal (F z ^ p * σ z)) ^ (1 / p) ≤
      ENNReal.ofReal ((S ^ (p - 1) * I) ^ (1 / p)) := by
  have hS0 : 0 ≤ S := (hF0 0).trans (hS 0)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have h1 : ∫⁻ z, ENNReal.ofReal (F z ^ p * σ z) ≤
      ENNReal.ofReal (S ^ (p - 1)) * ∫⁻ z, ENNReal.ofReal (F z * σ z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : F z ^ p = F z ^ (p - 1) * F z := by
      rw [← Real.rpow_add_one' (hF0 z) (by linarith)]; ring_nf
    rw [e]
    have : F z ^ (p - 1) ≤ S ^ (p - 1) := Real.rpow_le_rpow (hF0 z) (hS z) hp1
    have := hσ0 z; have := hF0 z
    calc F z ^ (p - 1) * F z * σ z = F z ^ (p - 1) * (F z * σ z) := by ring
      _ ≤ S ^ (p - 1) * (F z * σ z) :=
          mul_le_mul_of_nonneg_right ‹_› (mul_nonneg (hF0 z) (hσ0 z))
  have h2 : ∫⁻ z, ENNReal.ofReal (F z ^ p * σ z) ≤ ENNReal.ofReal (S ^ (p - 1) * I) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS0 _)]
    exact mul_le_mul_right hI _
  calc (∫⁻ z, ENNReal.ofReal (F z ^ p * σ z)) ^ (1 / p)
      ≤ (ENNReal.ofReal (S ^ (p - 1) * I)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h2 (by positivity)
    _ = ENNReal.ofReal ((S ^ (p - 1) * I) ^ (1 / p)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)

/-- The explicit value of the interpolated bound. -/
theorem interp_value {c q u L p : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hp : 1 ≤ p) :
    (((c * q * u) ^ (p - 1)) * (c * q * L)) ^ (1 / p) = c * q * u ^ (1 - 1 / p) * L ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hcq : 0 ≤ c * q := mul_nonneg hc hq
  have e1 : ((c * q * u) ^ (p - 1)) * (c * q * L) =
      ((c * q) ^ p) * (u ^ (p - 1) * L) := by
    rw [Real.mul_rpow hcq hu]
    have : (c * q) ^ p = (c * q) ^ (p - 1) * (c * q) := by
      rw [← Real.rpow_add_one' hcq (by linarith)]; ring_nf
    rw [this]; ring
  rw [e1, Real.mul_rpow (Real.rpow_nonneg hcq _) (mul_nonneg (Real.rpow_nonneg hu _) hL),
    Real.mul_rpow (Real.rpow_nonneg hu _) hL, ← Real.rpow_mul hcq, ← Real.rpow_mul hu,
    mul_one_div_cancel hp0.ne', Real.rpow_one]
  have : (p - 1) * (1 / p) = 1 - 1 / p := by field_simp
  rw [this]; ring

/-- **`prop_prescribed`** (the corresponding source passage, `reference:normalizer`, `reference:uniform`,
`reference:gradient`).  `C` is chosen before `(Ω, P, B)`, and before `ν, a, t, x, ℓ, d, s, p`. -/
theorem prop_prescribed {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → a < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), |d| * (a ^ 2)⁻¹ ≤ 1 →
        |Real.log (testZ P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t) - d * coulombField f t x ℓ| ≤
          C * (|d| * (ν * Real.log (2 / a) + a ^ 2) + d ^ 2 / a) ∧
        ∀ s ∈ Icc 0 t,
          (∀ z, C⁻¹ ≤ testW P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t s z ∧
            testW P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t s z ≤ C) ∧
          (∀ z, velGrad (testW P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t s) z ≤
            C * |d| * (t - s) * (a ^ 3)⁻¹) ∧
          ∀ p : ℝ, 1 ≤ p →
            (∫⁻ z, ENNReal.ofReal (velGrad (testW P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t s) z ^ p *
                presWeight z)) ^ (1 / p) ≤
              ENNReal.ofReal (C * |d| * (t - s) * a ^ (-3 * (1 - 1 / p)) *
                Real.log (2 / a) ^ (1 / p)) := by
  obtain ⟨Cn, hCn0, hCn⟩ := pres_normalizer.{u} hT hf hfs hf₀ hχ
  obtain ⟨DE, hDE, ⟨B, hB0, hBd⟩, ⟨M, hM0, hMb⟩, -⟩ := vpField_isC1SpaceField hT hf hfs
  obtain ⟨C', hC'1, hC'⟩ := pres_w_estimates.{u} hT hf₀ hχ M B hB0
  refine ⟨C' + Cn, by linarith, fun P _ Bm hBm ν hν a ha ha1 t ht x ℓ d hd => ⟨?_, ?_⟩⟩
  · refine (hCn P Bm hBm ν hν a ha ha1 t ht x ℓ d hd).trans ?_
    have hlog0 : 0 ≤ Real.log (2 / a) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    have : 0 ≤ |d| * (ν * Real.log (2 / a) + a ^ 2) + d ^ 2 / a := by
      have := hν.1; positivity
    nlinarith
  · intro s hs
    obtain ⟨hw, hsup, hnn, hL1⟩ :=
      hC' P Bm hBm ν hν (clampField 1 f T) DE hDE hMb hBd a ha ha1 t ht x ℓ d hd s hs
    have hC'0 : 0 < C' := by linarith
    have hts : 0 ≤ t - s := by linarith [hs.2, hs.1]
    have hd0 := abs_nonneg d
    have hlog0 : 0 ≤ Real.log (2 / a) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    have hCle : C' ≤ C' + Cn := by linarith
    refine ⟨fun z => ⟨?_, ?_⟩, fun z => ?_, fun p hp => ?_⟩
    · exact (inv_anti₀ hC'0 hCle).trans (hw z).1
    · exact (hw z).2.trans hCle
    · refine (hsup z).trans ?_
      have : 0 ≤ |d| * (t - s) * (a ^ 3)⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hCle this]
    · have hq : 0 ≤ |d| * (t - s) := mul_nonneg hd0 hts
      have hu : 0 ≤ (a ^ 3)⁻¹ := by positivity
      have h1 := lp_of_sup_of_l1 (F := velGrad (testW P Bm ν (clampField 1 f T) f₀ χ a x ℓ d t s))
        (σ := presWeight) hnn (fun z => presWeight_nonneg z)
        (S := C' * |d| * (t - s) * (a ^ 3)⁻¹) (I := C' * |d| * (t - s) * Real.log (2 / a))
        hsup (by positivity) hL1 hp
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have e := interp_value (c := C') (q := |d| * (t - s)) (u := (a ^ 3)⁻¹)
        (L := Real.log (2 / a)) hC'0.le hq hu hlog0 hp
      rw [show C' * |d| * (t - s) * (a ^ 3)⁻¹ = C' * (|d| * (t - s)) * (a ^ 3)⁻¹ by ring,
        show C' * |d| * (t - s) * Real.log (2 / a) = C' * (|d| * (t - s)) * Real.log (2 / a) by ring,
        e, inv_pow_three_rpow ha]
      have hr1 : 0 ≤ a ^ (-3 * (1 - 1 / p)) := Real.rpow_nonneg ha.le _
      have hr2 : 0 ≤ Real.log (2 / a) ^ (1 / p) := Real.rpow_nonneg hlog0 _
      have hr := mul_nonneg hr1 hr2
      calc C' * (|d| * (t - s)) * a ^ (-3 * (1 - 1 / p)) * Real.log (2 / a) ^ (1 / p)
          = (C' * (|d| * (t - s))) * (a ^ (-3 * (1 - 1 / p)) * Real.log (2 / a) ^ (1 / p)) := by ring
        _ ≤ ((C' + Cn) * (|d| * (t - s))) * (a ^ (-3 * (1 - 1 / p)) * Real.log (2 / a) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hq) hr
        _ = _ := by ring

/-- **`prop_prescribed` for every spatial mollification of the field** (source the corresponding source passage): the bounds
`reference:uniform` and the `p = 1` case of `reference:gradient` hold for the prescribed process
driven by `spaceMollify ρ (clampField 1 f T)`, with `C` independent of the mollifier `ρ`. (The
normalizer estimate is not claimed for `E_j`: it involves `E` itself.) -/
theorem prop_prescribed_mollified {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    (hf₀ : IsAdmissibleDatum f₀) {χ : Space → ℝ} (hχ : IsRadialMollifier χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ : Space → ℝ, ContDiff ℝ 1 ρ → HasCompactSupport ρ → (∀ y, 0 ≤ ρ y) →
      ∫ y, ρ y = 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → a < 1 →
      ∀ t ∈ Icc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ), |d| * (a ^ 2)⁻¹ ≤ 1 →
        ∀ s ∈ Icc 0 t,
          (∀ z, C⁻¹ ≤ testW P Bm ν (spaceMollify ρ (clampField 1 f T)) f₀ χ a x ℓ d t s z ∧
            testW P Bm ν (spaceMollify ρ (clampField 1 f T)) f₀ χ a x ℓ d t s z ≤ C) ∧
          (∀ z, velGrad (testW P Bm ν (spaceMollify ρ (clampField 1 f T)) f₀ χ a x ℓ d t s) z ≤
            C * |d| * (t - s) * (a ^ 3)⁻¹) ∧
          ∫⁻ z, ENNReal.ofReal (velGrad (testW P Bm ν (spaceMollify ρ (clampField 1 f T)) f₀ χ a x ℓ
              d t s) z * presWeight z) ≤
            ENNReal.ofReal (C * |d| * (t - s) * Real.log (2 / a)) := by
  obtain ⟨DE, M, B, hM0, hB0, -, -, -, -, hmol⟩ := vpField_mollify_C2 hT hf hfs
  obtain ⟨C, hC1, hC⟩ := pres_w_estimates.{u} hT hf₀ hχ M B hB0
  refine ⟨C, hC1, fun ρ hρ hρc hρ0 hρ1 Ω _ P _ Bm hBm ν hν a ha ha1 t ht x ℓ d hd s hs => ?_⟩
  obtain ⟨hρE, hρM, hρB, -⟩ := hmol ρ hρ hρc hρ0 hρ1
  obtain ⟨h1, h2, -, h4⟩ := hC P Bm hBm ν hν _ _ hρE hρM hρB a ha ha1 t ht x ℓ d hd s hs
  exact ⟨h1, h2, h4⟩

end TerminalFieldCoulomb.Prescribed
