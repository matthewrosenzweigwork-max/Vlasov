import Mathlib
import TerminalFieldCoulomb.Hierarchy.BarrierLevelData
import TerminalFieldCoulomb.Hierarchy.PresMarkTest

/-!
# The prescribed test as a mark: one `A₁` bound and the initial normalization
(nodes `cmp_barrier`, `cmp_norm_ineq`; the corresponding source passage, the corresponding source passage, the corresponding source passage; A45)

* `testW_velSupA1_le`: with `C ≥ 1` chosen before `(Ω, P, B, ν, E, a, t, x, ℓ, d)`
  (`pres_w_estimates`), for every `s ∈ [0, t]` the transported mark `w(s) = testW(·, s) ∘ toPhaseL`
  is differentiable everywhere (`testW_mark_backward`), `|∇_u w(s)| ≤ C|d|t/a³` and
  `A₁(s) = velSupA1 (w s) ≤ C|d|t/a³`.
* `testW_init_normalized`: `w(0)` is continuous, `C⁻¹ ≤ w(0) ≤ C`, `f₀ w(0)` is integrable on
  `Phase1` and `∫ f₀ w(0) = 1` (the normalization `testZ`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal
open TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Potential

universe u

theorem testW_velSupA1_le {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
        (D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)) (B₂ : ℝ), IsC1SpaceField E DE →
      (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Ioc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
      |d| * (a ^ 2)⁻¹ ≤ 1 → ∀ s ∈ Icc 0 t,
        (∀ z, DifferentiableAt ℝ (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z) ∧
        (∀ z, velDerivNorm (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z ≤
          C * |d| * t * (a ^ 3)⁻¹) ∧
        velSupA1 (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) ≤
          C * |d| * t * (a ^ 3)⁻¹ := by
  obtain ⟨C, hC1, hC⟩ := pres_w_estimates.{u} hT hf₀ hψ M B hB
  refine ⟨C, hC1, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE D2E B₂ hE hD2 hD2c hM hDE hD2E a ha ha1 t ht x ℓ d hd
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have h12 := (testW_mark_backward hψ hB ha x ℓ d ht.1 P Bm hBm hν.1 hE hD2 hD2c hM hDE hD2E
    f₀).1
  have hdiff : ∀ s ∈ Icc 0 t, ∀ z,
      DifferentiableAt ℝ (fun z' => testW P Bm ν E f₀ ψ a x ℓ d t s (toPhaseL z')) z :=
    fun s hs z => (h12.hasFDerivAt s hs z (mem_univ _)).differentiableAt
  have hmain := velSupA1_comp_toPhaseL_le (W := fun s => testW P Bm ν E f₀ ψ a x ℓ d t s)
    (by linarith) ha hdiff
    (fun s hs z => (hC P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht' x ℓ d hd s hs).2.1 z)
  intro s hs
  exact ⟨hdiff s hs, hmain s hs⟩

/-- **The initial mark is a normalized probability weight against `f₀`** (the corresponding source passage, `∫ w(0) f₀ = 1`):
on `Phase1`, `w(0) = testW(·, 0) ∘ toPhaseL` is continuous, `C⁻¹ ≤ w(0) ≤ C`, `f₀ w(0)` is
integrable and `∫ f₀ w(0) = 1`. -/
theorem testW_init_normalized {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) (M B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν ∈ Icc (0 : ℝ) 1,
      ∀ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
        (D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)) (B₂ : ℝ), IsC1SpaceField E DE →
      (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
      (∀ r x, ‖E r x‖ ≤ M) → (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ t ∈ Ioc 0 T, ∀ (x : Space) (ℓ : Fin 3) (d : ℝ),
      |d| * (a ^ 2)⁻¹ ≤ 1 →
        Continuous (fun z : Phase1 => testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z)) ∧
        (∀ z : Phase1, C⁻¹ ≤ testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z) ∧
          testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z) ≤ C) ∧
        Integrable (fun z : Phase1 => f₀ (toPhaseL z) * testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z)) ∧
        ∫ z : Phase1, f₀ (toPhaseL z) * testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z) = 1 := by
  obtain ⟨C, hC1, hC⟩ := pres_w_estimates.{u} hT hf₀ hψ M B hB
  refine ⟨C, hC1, ?_⟩
  intro Ω _ P _ Bm hBm ν hν E DE D2E B₂ hE hD2 hD2c hM hDE hD2E a ha ha1 t ht x ℓ d hd
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1.le⟩
  have h12 := (testW_mark_backward hψ hB ha x ℓ d ht.1 P Bm hBm hν.1 hE hD2 hD2c hM hDE hD2E
    f₀).1
  have hb := (hC P Bm hBm ν hν E DE hE hM hDE a ha ha1 t ht' x ℓ d hd 0 h0t).1
  set w : Phase1 → ℝ := fun z => testW P Bm ν E f₀ ψ a x ℓ d t 0 (toPhaseL z) with hw
  have hwc : Continuous w := by
    have := h12.cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨h0t, mem_univ z⟩)
    exact this
  have hf₁ : Integrable fun z : Phase1 => f₀ (toPhaseL z) := by
    set e : Phase1 ≃L[ℝ] Phase := (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm
    exact (hf₀.2.1.continuous.comp toPhaseL.continuous).integrable_of_hasCompactSupport
      (hf₀.2.2.1.comp_homeomorph e.toHomeomorph)
  have hint : Integrable fun z : Phase1 => f₀ (toPhaseL z) * w z :=
    hf₁.mul_bdd hwc.aestronglyMeasurable (c := C) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((inv_nonneg.2 (by linarith)).trans (hb _).1)]
      exact (hb _).2)
  refine ⟨hwc, fun z => hb _, hint, ?_⟩
  -- normalization: transport to `Phase` and use the definition of `testZ`
  have hZ : testZ P Bm ν E f₀ ψ a x ℓ d t ≠ 0 := by
    intro h0
    have := (hb 0).1
    simp only [testW, h0, div_zero] at this
    have : (0 : ℝ) < C⁻¹ := inv_pos.2 (by linarith)
    linarith
  have hmp := WithLp.volume_preserving_toLp Space Space
  have e1 : ∫ z : Phase1, f₀ (toPhaseL z) * w z =
      ∫ z : Phase, f₀ z * testW P Bm ν E f₀ ψ a x ℓ d t 0 z :=
    hmp.integral_comp (MeasurableEquiv.toLp 2 (Space × Space)).measurableEmbedding
      (fun z : Phase => f₀ z * testW P Bm ν E f₀ ψ a x ℓ d t 0 z)
  rw [e1]
  simp only [testW, mul_div_assoc']
  rw [integral_div]
  exact div_self hZ

end TerminalFieldCoulomb.Hierarchy
