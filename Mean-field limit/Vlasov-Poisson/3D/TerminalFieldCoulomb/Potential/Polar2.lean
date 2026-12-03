import Mathlib
import TerminalFieldCoulomb.Frozen.Space

/-! Polar coordinates for integrable functions on `ℝ³` (non-radial version). -/

namespace TerminalFieldCoulomb.Potential

open MeasureTheory Set Metric
open scoped ENNReal

/-- The total surface measure of the unit sphere of `ℝ³` is `4π`. -/
theorem toSphere_univ_space : (volume : Measure Space).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [Measure.toSphere_apply_univ, h3, EuclideanSpace.volume_ball_fin_three]
  have : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  simp only [ENNReal.ofReal_one, one_pow, one_mul, this]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem toSphere_real_univ_space : (volume : Measure Space).toSphere.real univ = 4 * Real.pi := by
  rw [measureReal_def, toSphere_univ_space, ENNReal.toReal_ofReal (by positivity)]

theorem integral_volumeIoiPow (n : ℕ) (f : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), f r.1 ∂(Measure.volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n * f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (f := fun r : Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ n))
    (by fun_prop)]
  rw [integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ n) • f a)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]

theorem integral_polar_space {F : Space → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ ω : sphere (0 : Space) 1,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (ω : Space))) ∂(volume.toSphere) := by
  have h3 : Module.finrank ℝ Space = 3 := by simp [Space]
  have hmp := (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  rw [h3] at hmp
  have hemb := (homeomorphUnitSphereProd Space).measurableEmbedding
  set g : sphere (0 : Space) 1 × Ioi (0 : ℝ) → ℝ := fun p => F (p.2.1 • p.1.1) with hg
  have hgx : ∀ x : ({0}ᶜ : Set Space), g (homeomorphUnitSphereProd Space x) = F x.1 := by
    intro x
    have : 0 < ‖(x : Space)‖ := by simpa [-Subtype.coe_prop] using x.2
    simp only [hg, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_smul]
    rw [mul_inv_cancel₀ this.ne', one_smul]
  have h1 : ∫ x, F x = ∫ x : ({0}ᶜ : Set Space), F x.1 ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have h2 := hmp.integral_comp hemb g
  simp only [hgx] at h2
  have hint : Integrable g ((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h4 : Integrable (fun x : ({0}ᶜ : Set Space) => F x.1) (volume.comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hF.integrableOn
    have h5 : Integrable (g ∘ (homeomorphUnitSphereProd Space)) (volume.comap Subtype.val) := by
      refine h4.congr (Filter.Eventually.of_forall (fun x => ?_))
      exact (hgx x).symm
    exact (hmp.integrable_comp_emb hemb).mp h5
  rw [h1, h2, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
  simp only [hg]
  exact integral_volumeIoiPow 2 (fun r => F (r • (ω : Space)))

end TerminalFieldCoulomb.Potential
