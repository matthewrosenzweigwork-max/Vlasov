module

public import KineticRiesz.Pro.GradMeanUniform

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Pro.GradMean

open MeasureTheory Set Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemFieldderAux
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {K : Pos d → Pos d} {s CK : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneAG


/-- Deterministic test vector for the centered average. The weight is the Riesz representative
of the linear form obtained by integrating the second, unshifted endpoint. -/
theorem coefficient {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Phase d → Pos d} (hX : Continuous X) {k : Pos d → F} (hk : Continuous k)
    {M : ℝ} (hM : ∀ y, ‖k y‖ ≤ M)
    {β : Phase d → E₂} (hβ : Continuous β) (hi : Integrable β)
    (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    (D : Phase d → Pos d →L[ℝ] E₁) (hD : StronglyMeasurable D)
    {B : Phase d → ℝ} (hB : ∀ a, ‖D a‖ ≤ B a)
    {C r ρ : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : Bounds C r ρ (fun y => ∫ z, Θ (k (y - X z)) (β z))) :
    ∃ a : Phase d → Pos d, Measurable a ∧ (∀ z, ‖a z‖ ≤ C * r ^ ρ * B z) ∧
      ∀ z v, (∫ c, Θ (k (X z - X c)) (β c) (D z v)) = inner ℝ (a z) v := by
  let U : Pos d → E₁ →L[ℝ] ℝ := fun y => ∫ z, Θ (k (y - X z)) (β z)
  have hU : Continuous U := by
    have hL : LipschitzWith (Real.toNNReal (C * r ^ (ρ - 1))) U :=
      LipschitzWith.of_dist_le' (fun x x' => by simpa [U, dist_eq_norm] using h.2 x x')
    exact hL.continuous
  have hj : ∀ y, Integrable (fun z => Θ (k (y - X z)) (β z)) := fun y => by
    refine (hi.norm.const_mul (bilinNorm Θ * M)).mono' ?_ ?_
    · exact ((Θ.continuous.comp (hk.comp (continuous_const.sub hX))).clm_apply
        hβ).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ((Θ _).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right ((bilinNorm_apply Θ _).trans
        (mul_le_mul_of_nonneg_left (hM _) (bilinNorm_nonneg Θ))) (norm_nonneg _)
  let a : Phase d → Pos d := fun z =>
    (InnerProductSpace.toDual ℝ (Pos d)).symm ((U (X z)).comp (D z))
  refine ⟨a, ?_, ?_, ?_⟩
  · have hc : Continuous fun p : (E₁ →L[ℝ] ℝ) × (Pos d →L[ℝ] E₁) =>
        (InnerProductSpace.toDual ℝ (Pos d)).symm (p.1.comp p.2) :=
      (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.comp
        (continuous_fst.clm_comp continuous_snd)
    exact (hc.comp_stronglyMeasurable ((hU.comp hX).stronglyMeasurable.prodMk hD)).measurable
  · intro z
    unfold a
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h.1 (X z))
      (hB z) (norm_nonneg _) (by positivity))
  · intro z v
    unfold a
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
    exact (ContinuousLinearMap.integral_apply (hj (X z)) (D z v)).symm

#print axioms coefficient

end KineticRiesz.Pro.GradMean
