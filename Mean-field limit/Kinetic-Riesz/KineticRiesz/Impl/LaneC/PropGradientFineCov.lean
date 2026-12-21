module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# prop:gradient G7-L (generic, author E, reviewer C): a Lipschitz-small perturbation of the identity is a measure-comparable bijection with an a.e. Jacobian change of variables

No differentiability is assumed (the shifts `Eshift` are only Lipschitz in the target state; route of G7_IFACE §1, R3).
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem approx_id_add {e : E → E} {ε : ℝ≥0} (he : LipschitzWith ε e) (s : Set E) :
    ApproximatesLinearOn (fun x => x + e x) (ContinuousLinearMap.id ℝ E) s ε := by
  intro x _ y _
  have h : x + e x - (y + e y) - (ContinuousLinearMap.id ℝ E) (x - y) = e x - e y := by
    simp only [ContinuousLinearMap.id_apply]; abel
  rw [h, ← dist_eq_norm, ← dist_eq_norm]
  exact he.dist_le_mul x y

/-- Volume comparison constants for `id + e` with `e` Lipschitz-small. -/
theorem exists_eps_volume :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ (s : Set E) (f : E → E) (ε : ℝ≥0), ε ≤ ε₀ →
      ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) s ε →
        μ (f '' s) ≤ 2 * μ s ∧ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * μ s ≤ μ (f '' s) := by
  have hdet : (ContinuousLinearMap.id ℝ E).det = 1 := by
    simp [ContinuousLinearMap.det]
  have h1 := addHaar_image_le_mul_of_det_lt μ (ContinuousLinearMap.id ℝ E) (m := 2)
    (by rw [hdet]; simp)
  have h2 := mul_le_addHaar_image_of_lt_det μ (ContinuousLinearMap.id ℝ E) (m := 1 / 2)
    (by rw [hdet]; simp)
  obtain ⟨ε₀, ⟨hA, hB⟩, hpos⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨ε₀, hpos, fun s f ε hε hf => ?_⟩
  have hf' := hf.mono_num hε
  exact ⟨by simpa using hA s f hf', hB s f hf'⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- `id + e` is a bijection when `e` is `ε`-Lipschitz with `ε < 1`. -/
theorem bijective_id_add {e : E → E} {ε : ℝ≥0} (he : LipschitzWith ε e) (hε : ε < 1) :
    Function.Bijective (fun x => x + e x) := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have h : x - y = -(e x - e y) := by
      have : x + e x - (y + e y) = 0 := sub_eq_zero.2 hxy
      rw [← sub_eq_zero]; rw [← this]; abel
    have hle : ‖x - y‖ ≤ ε * ‖x - y‖ := by
      calc ‖x - y‖ = ‖e x - e y‖ := by rw [h, norm_neg]
        _ ≤ ε * ‖x - y‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact he.dist_le_mul x y
    have hε' : (ε : ℝ) < 1 := by exact_mod_cast hε
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · have hA : ApproximatesLinearOn (fun x => x + e x)
        ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)) univ ε := by
      rw [ContinuousLinearEquiv.coe_refl]; exact approx_id_add he univ
    refine hA.surjective ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · right
      simp [ContinuousLinearEquiv.coe_refl]
      exact hε

/-- Preimage and image comparison for `id + e`, `e` Lipschitz-small: `μ (φ⁻¹ A) ≤ 2 μ A`, `μ A ≤ 2 μ (φ⁻¹ A)`. -/
theorem exists_eps_preimage :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ → ∀ A : Set E,
      μ ((fun x => x + e x) ⁻¹' A) ≤ 2 * μ A ∧ μ A ≤ 2 * μ ((fun x => x + e x) ⁻¹' A) := by
  obtain ⟨ε₁, hε₁, h⟩ := exists_eps_volume μ (E := E)
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun e ε he hε A => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hlt : ε < 1 := hε.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hbij := bijective_id_add he hlt
  have hap := approx_id_add he ((fun x => x + e x) ⁻¹' A)
  obtain ⟨hup, hlow⟩ := h _ _ ε hε1 hap
  have himg : (fun x => x + e x) '' ((fun x => x + e x) ⁻¹' A) = A := image_preimage_eq A hbij.2
  rw [himg] at hup hlow
  refine ⟨?_, hup⟩
  have h2 : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]; norm_num
  calc μ ((fun x => x + e x) ⁻¹' A) = 2 * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * μ ((fun x => x + e x) ⁻¹' A)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 * μ A := by gcongr

/-- `∫⁻ g ∘ φ ≤ 2 ∫⁻ g` and `∫⁻ g ≤ 2 ∫⁻ g ∘ φ` for `φ = id + e`, `e` Lipschitz-small (no differentiability). -/
theorem exists_eps_lintegral :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ g : E → ℝ≥0∞, Measurable g →
        ∫⁻ x, g (x + e x) ∂μ ≤ 2 * ∫⁻ x, g x ∂μ ∧ ∫⁻ x, g x ∂μ ≤ 2 * ∫⁻ x, g (x + e x) ∂μ := by
  obtain ⟨ε₀, h0, h1, h⟩ := exists_eps_preimage μ (E := E)
  refine ⟨ε₀, h0, h1, fun e ε he hε g hg => ?_⟩
  have hφ : Measurable (fun x => x + e x) := (continuous_id.add he.continuous).measurable
  have hmap1 : Measure.map (fun x => x + e x) μ ≤ (2 : ℝ≥0∞) • μ := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply hφ hA, Measure.smul_apply, smul_eq_mul]
    exact (h e ε he hε A).1
  have hmap2 : μ ≤ (2 : ℝ≥0∞) • Measure.map (fun x => x + e x) μ := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hφ hA]
    exact (h e ε he hε A).2
  have hl : ∫⁻ x, g (x + e x) ∂μ = ∫⁻ x, g x ∂(Measure.map (fun x => x + e x) μ) :=
    (lintegral_map hg hφ).symm
  refine ⟨?_, ?_⟩
  · rw [hl]
    exact (lintegral_mono' hmap1 le_rfl).trans_eq (lintegral_smul_measure _ _)
  · rw [hl]
    exact (lintegral_mono' hmap2 le_rfl).trans_eq (lintegral_smul_measure _ _)

/-- Change of variables for `φ = id + e`, `e` Lipschitz-small, with the a.e. Jacobian (Rademacher; no differentiability
assumed): `∫ g = ∫ |det Dφ(y)| g(φ y) dy` for every `g`. -/
theorem exists_eps_cov :
    ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ (e : E → E) (ε : ℝ≥0), LipschitzWith ε e → ε ≤ ε₀ →
      ∀ g : E → ℝ, ∫ x, g x ∂μ =
        ∫ y, |(fderiv ℝ (fun x => x + e x) y).det| * g (y + e y) ∂μ := by
  obtain ⟨ε₁, hε₁, h⟩ := exists_eps_volume μ (E := E)
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun e ε he hε g => ?_⟩
  have hε1 : ε ≤ ε₁ := hε.trans (min_le_left _ _)
  have hlt : ε < 1 := hε.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  set φ : E → E := fun x => x + e x with hφ
  have hbij : Function.Bijective φ := bijective_id_add he hlt
  set S : Set E := {x | DifferentiableAt ℝ φ x} with hSdef
  have hS : MeasurableSet S := measurableSet_of_differentiableAt ℝ φ
  have hSae : S ∈ ae μ :=
    (he.ae_differentiableAt (μ := μ)).mono fun x hx => differentiableAt_id.add hx
  have hSc : μ Sᶜ = 0 := mem_ae_iff.1 hSae
  have himg0 : μ (φ '' Sᶜ) = 0 := by
    have := (h Sᶜ φ ε hε1 (approx_id_add he Sᶜ)).1
    rw [hSc, mul_zero] at this
    exact le_antisymm this bot_le
  have himg : φ '' S ∈ ae μ := by
    rw [mem_ae_iff, ← Set.image_compl_eq hbij]; exact himg0
  calc ∫ x, g x ∂μ = ∫ x in φ '' S, g x ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem (s := φ '' S) himg]
    _ = ∫ x in S, |(fderiv ℝ φ x).det| • g (φ x) ∂μ :=
        integral_image_eq_integral_abs_det_fderiv_smul μ hS
          (fun x hx => hx.hasFDerivAt.hasFDerivWithinAt) hbij.1.injOn g
    _ = ∫ y, |(fderiv ℝ φ y).det| * g (y + e y) ∂μ := by
        rw [Measure.restrict_eq_self_of_ae_mem (s := S) hSae]; rfl

end KineticRiesz.Impl.LaneC.PropGradientAux
