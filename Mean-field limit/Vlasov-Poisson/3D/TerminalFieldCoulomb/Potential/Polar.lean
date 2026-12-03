import Mathlib
import TerminalFieldCoulomb.Frozen.Space

/-! Polar coordinates for lower integrals (potential-theory lane, P3). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal

/-- Polar coordinates for the lower integral of a radial function. -/
theorem lintegral_fun_norm_addHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = μ.toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  have h1 : ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
      restrict_compl_singleton]
  have h2 := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f p.2.1)
  simp only [homeomorphUnitSphereProd_apply_snd_coe] at h2
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  rw [mul_comm]
  congr 1
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r)]
  rfl

/-- Polar coordinates in `ℝ³` for a lower integral. -/
theorem lintegral_fun_norm_space {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Space, f ‖x‖ =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f r := by
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  have := lintegral_fun_norm_addHaar (volume : Measure Space) hf
  rw [h3] at this
  have e : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, h3, EuclideanSpace.volume_ball_fin_three]
    have : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    simp only [ENNReal.ofReal_one, one_pow, one_mul, this]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [this, e]

/-- Polar coordinates in `ℝ²` for a lower integral. -/
theorem lintegral_fun_norm_fin_two {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), f ‖x‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have := lintegral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) hf
  rw [h3] at this
  have e : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, h3, EuclideanSpace.volume_ball_fin_two]
    have : ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    simp only [ENNReal.ofReal_one, one_pow, one_mul, this]
    rw [← ENNReal.ofReal_mul (by norm_num)]
  rw [this, e]
  norm_num

/-- The cylindrical splitting `ℝ³ ≃ ℝ × ℝ²` (last coordinate, first two coordinates). -/
noncomputable def cylEquiv : Space ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem cylEquiv_measurePreserving :
    MeasurePreserving cylEquiv (volume : Measure Space)
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) := 
    (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact (h1.trans h2).trans h3

theorem cylEquiv_apply (y : Space) : cylEquiv y = (y 2, WithLp.toLp 2 ![y 0, y 1]) := by
  simp [cylEquiv]
  refine Prod.ext rfl ?_
  show WithLp.toLp 2 (Fin.removeNth 2 y.ofLp) = _
  ext j
  fin_cases j <;> simp [Fin.removeNth, Fin.succAbove]

/-- Cylindrical coordinates for a lower integral over `ℝ³`. -/
theorem lintegral_space_cyl {G : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y : Space, G (y 2, WithLp.toLp 2 ![y 0, y 1]) =
      ∫⁻ z : ℝ, ∫⁻ w : EuclideanSpace ℝ (Fin 2), G (z, w) := by
  have := cylEquiv_measurePreserving.lintegral_comp hG
  simp only [cylEquiv_apply] at this
  rw [this, Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]

end TerminalFieldCoulomb.Potential
