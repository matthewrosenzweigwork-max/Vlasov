import Mathlib
import TerminalFieldCoulomb.Prescribed.PresC2
import TerminalFieldCoulomb.Prescribed.PresFlowVolume

/-!
# `pres_backward_equation`, regularity half: bounded phase derivatives up to order two (the corresponding source passage)

For a field `E` that is `C²` in space with `‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂` (the mollified field `E_j` at
fixed `j`), and a test `φ ∈ C²` with `|φ| ≤ A₀`, `‖Dφ‖ ≤ A₁`, `‖D²φ‖ ≤ A₂` (at fixed `a`,
`φ = e^{dh}` or `φ = h`), the transition function `z ↦ P_{s,t} φ(z)` is twice differentiable in
the phase variable, with first and second derivatives bounded by constants depending only on
`B, B₂, T, A₁, A₂` (`pres_backward_C2`): uniformly in the Brownian motion, `ν`, `s ≤ t ≤ s + T`.

Route: pathwise second-order differentiability of the flow (`presFlow_C2`, uniform in the noise
path), then differentiation under the expectation twice (dominated by constants on the
probability space). Measurability of the derivative integrands in `ω`: through the measurable
continuous version of the noise path, difference quotients and a basis expansion
(`measurable_fderiv_of_param`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-! ### Measurability of derivatives in a parameter -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- A family of linear maps on a finite-dimensional space is measurable as soon as every
evaluation is. -/
theorem measurable_clm_of_apply {f : Ω → V →L[ℝ] W} (h : ∀ v, Measurable fun ω => f ω v) :
    Measurable f := by
  set b := Module.finBasis ℝ V
  set c : Fin (Module.finrank ℝ V) → (V →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have e : f = fun ω => ∑ i, ContinuousLinearMap.smulRightL ℝ V W (c i) (f ω (b i)) := by
    funext ω
    ext1 v
    rw [ContinuousLinearMap.sum_apply]
    have hi : ∀ i, ContinuousLinearMap.smulRightL ℝ V W (c i) (f ω (b i)) v =
        b.repr v i • f ω (b i) := fun i => rfl
    simp only [hi, ← map_smul, ← map_sum, b.sum_repr]
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (c i)).continuous.measurable.comp (h (b i))

/-- The derivative of a parametrized family of differentiable maps is measurable in the
parameter, if the maps are. -/
theorem measurable_fderiv_of_param {H : Ω → V → W} (hm : ∀ z, Measurable fun ω => H ω z)
    (hd : ∀ ω, Differentiable ℝ (H ω)) (z : V) :
    Measurable fun ω => fderiv ℝ (H ω) z := by
  refine measurable_clm_of_apply fun v => ?_
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun ω => ((n : ℝ) + 1) • (H ω (z + ((n : ℝ) + 1)⁻¹ • v) - H ω z))
    (fun n => ((hm _).sub (hm _)).const_smul _) ?_
  refine tendsto_pi_nhds.2 fun ω => ?_
  refine ((hd ω) z).hasFDerivAt.lim v ?_
  have : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end Measurability

/-! ### Differentiation under the expectation -/

/-- Norm of the second derivative `D(Dφ(Ψ) ∘ J) = Dφ(Ψ) ∘ K + D²φ(Ψ)(J ·) ∘ J`. -/
theorem norm_secondDeriv_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X →L[ℝ] ℝ} {A : X →L[ℝ] (X →L[ℝ] ℝ)} {J : X →L[ℝ] X} {K : X →L[ℝ] (X →L[ℝ] X)}
    {α β k₁ k₂ : ℝ} (ha : ‖a‖ ≤ α) (hA : ‖A‖ ≤ β) (hJ : ‖J‖ ≤ k₁) (hK : ‖K‖ ≤ k₂) :
    ‖(ContinuousLinearMap.compL ℝ X X ℝ a).comp K +
        ((ContinuousLinearMap.compL ℝ X X ℝ).flip J).comp (A.comp J)‖ ≤ β * k₁ * k₁ + α * k₂ := by
  have hα : 0 ≤ α := (norm_nonneg a).trans ha
  have hβ : 0 ≤ β := (norm_nonneg A).trans hA
  have hk₁ : 0 ≤ k₁ := (norm_nonneg J).trans hJ
  have hk₂ : 0 ≤ k₂ := (norm_nonneg K).trans hK
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  have h1 : ‖a (K δ η)‖ ≤ α * k₂ * ‖δ‖ * ‖η‖ := by
    calc ‖a (K δ η)‖ ≤ ‖a‖ * (‖K‖ * ‖δ‖ * ‖η‖) :=
          (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm₂ δ η) (norm_nonneg _))
      _ ≤ α * (k₂ * ‖δ‖ * ‖η‖) := by gcongr
      _ = α * k₂ * ‖δ‖ * ‖η‖ := by ring
  have h2 : ‖A (J δ) (J η)‖ ≤ β * k₁ * k₁ * ‖δ‖ * ‖η‖ := by
    calc ‖A (J δ) (J η)‖ ≤ ‖A‖ * ‖J δ‖ * ‖J η‖ := A.le_opNorm₂ _ _
      _ ≤ β * (k₁ * ‖δ‖) * (k₁ * ‖η‖) := by
          gcongr
          · exact (J.le_opNorm δ).trans (by gcongr)
          · exact (J.le_opNorm η).trans (by gcongr)
      _ = β * k₁ * k₁ * ‖δ‖ * ‖η‖ := by ring
  calc ‖a (K δ η) + A (J δ) (J η)‖ ≤ ‖a (K δ η)‖ + ‖A (J δ) (J η)‖ := norm_add_le _ _
    _ ≤ (β * k₁ * k₁ + α * k₂) * ‖δ‖ * ‖η‖ := by nlinarith

universe u

/-- **`pres_backward_equation`, regularity half** (the corresponding source passage): at fixed `a, j`, the transition
function `P_{s,t} φ` has phase derivatives of order one and two, bounded uniformly. -/
theorem pres_backward_C2 {B B₂ T A₀ A₁ A₂ : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) →
      ∀ s t : ℝ, s ≤ t → t - s ≤ T →
      ∃ (Du : Phase → Phase →L[ℝ] ℝ) (D2u : Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)),
        (∀ z, HasFDerivAt (presTransition P Bm ν E s t φ) (Du z) z) ∧
        (∀ z, HasFDerivAt Du (D2u z) z) ∧
        (∀ z, |presTransition P Bm ν E s t φ z| ≤ A₀) ∧ (∀ z, ‖Du z‖ ≤ C₁) ∧
        ∀ z, ‖D2u z‖ ≤ C₂ := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hflow⟩ := presFlow_C2 (B := B) (B₂ := B₂) (T := T) hB
  refine ⟨max A₁ 0 * K₁, max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂, ?_⟩
  intro Ω _ P _ Bm hBm ν E DE D2E hE hD2 hD2c hDE hD2E φ hφ hφ0 hφ1 hφ2 s t hst htT
  have hA₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ max A₁ 0 := fun z => (hφ1 z).trans (le_max_left _ _)
  have hA₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ max A₂ 0 := fun z => (hφ2 z).trans (le_max_left _ _)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1c : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ1d : Differentiable ℝ (fderiv ℝ φ) := hφ1c.differentiable (by norm_num)
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  -- pathwise objects
  set H : Ω → Phase → ℝ := fun ω z => φ (presFlow E (gp ω) s z t) with hH
  have hpath := fun ω => hflow hE hD2 hD2c hDE hD2E (gp ω).continuous s t hst htT
  choose J hJd hJb hJK using hpath
  set G : Ω → Phase → Phase →L[ℝ] ℝ := fun ω z => (fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
    (J ω z) with hG
  have hHd : ∀ ω z, HasFDerivAt (H ω) (G ω z) z := fun ω z =>
    (hφd _).hasFDerivAt.comp z (hJd ω z)
  have hGd : ∀ ω z, ∃ K : Phase →L[ℝ] (Phase →L[ℝ] ℝ), HasFDerivAt (G ω) K z ∧ ‖K‖ ≤ max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂ := by
    intro ω z
    obtain ⟨K, hK, hKb⟩ := hJK ω z
    have h1 : HasFDerivAt (fun z => fderiv ℝ φ (presFlow E (gp ω) s z t))
        ((fderiv ℝ (fderiv ℝ φ) (presFlow E (gp ω) s z t)).comp (J ω z)) z :=
      (hφ1d _).hasFDerivAt.comp z (hJd ω z)
    refine ⟨_, h1.clm_comp hK, ?_⟩
    exact norm_secondDeriv_le (hA₁ _) (hA₂ _) (hJb ω z) hKb
  have hGb : ∀ ω z, ‖G ω z‖ ≤ max A₁ 0 * K₁ := fun ω z =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hA₁ _) (hJb ω z) (norm_nonneg (J ω z)) (le_max_right _ _))
  -- measurability in `ω`
  have hHm : ∀ z, Measurable fun ω => H ω z := fun z =>
    (hφ.continuous.comp (continuous_presFlow_path hE.toIsLipSpaceField s t z)).measurable.comp hgp
  have hGeq : ∀ ω, G ω = fun z => fderiv ℝ (H ω) z := fun ω => funext fun z => (hHd ω z).fderiv.symm
  have hGm : ∀ z, Measurable fun ω => G ω z := fun z => by
    have := measurable_fderiv_of_param hHm (fun ω z => (hHd ω z).differentiableAt) z
    have e : (fun ω => G ω z) = fun ω => fderiv ℝ (H ω) z :=
      funext fun ω => (hHd ω z).fderiv.symm
    rw [e]; exact this
  set G2 : Ω → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ) := fun ω z => fderiv ℝ (G ω) z
  have hG2d : ∀ ω z, HasFDerivAt (G ω) (G2 ω z) z := fun ω z => by
    obtain ⟨K, hK, -⟩ := hGd ω z
    exact hK.differentiableAt.hasFDerivAt
  have hG2b : ∀ ω z, ‖G2 ω z‖ ≤ max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂ := fun ω z => by
    obtain ⟨K, hK, hKb⟩ := hGd ω z
    rw [show G2 ω z = K from hK.fderiv]; exact hKb
  have hG2m : ∀ z, Measurable fun ω => G2 ω z :=
    measurable_fderiv_of_param hGm (fun ω z => (hG2d ω z).differentiableAt)
  -- the transition function as an integral of `H`
  have hu : presTransition P Bm ν E s t φ = fun z => ∫ ω, H ω z ∂P := by
    funext z
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hH, hω]
  refine ⟨fun z => ∫ ω, G ω z ∂P, fun z => ∫ ω, G2 ω z ∂P, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_⟩
  · rw [hu]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => max A₁ 0 * K₁) univ_mem
      (Eventually.of_forall fun z => (hHm z).aestronglyMeasurable)
      (Integrable.of_bound (hHm z).aestronglyMeasurable A₀ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hφ0 _))
      (hGm z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hGb ω z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hHd ω z)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂) univ_mem
      (Eventually.of_forall fun z => (hGm z).aestronglyMeasurable)
      (Integrable.of_bound (hGm z).aestronglyMeasurable _ (Eventually.of_forall fun ω => hGb ω z))
      (hG2m z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hG2b ω z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hG2d ω z)
  · rw [hu]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |H ω z| ∂P ≤ ∫ _ω, A₀ ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω => hφ0 _)
      _ = A₀ := by simp
  · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => hGb ω z)).trans ?_
    simp
  · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => hG2b ω z)).trans ?_
    simp

end TerminalFieldCoulomb.Prescribed
