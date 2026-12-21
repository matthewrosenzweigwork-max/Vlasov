module
public import KineticRiesz.Impl.LaneM.Grad.QAsmDefect
public import KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff
public import KineticRiesz.Pro.GradMeanUniform

/-! # Weighted bounds for the two velocity errors in a pair term (lines 2637–2736)
We use the exact defect after changing variables in the velocity slice at
the second endpoint. The argument applies directly to the scalar pairing. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.GradPair

open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneM.Grad.QAsmSliceCov KineticRiesz.Impl.LaneM.Grad.QAsmDefect
open KineticRiesz.Impl.LaneM.Grad.QAsmCS KineticRiesz.Impl.LaneM.Grad.QAsmShiftSq
open KineticRiesz.Impl.LaneM.Grad.QAsmPairDiff KineticRiesz.Impl.LaneM.Grad.QAsmPairId
open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Pro.GradMean
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ} {E₁ E₂ F : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem split_cs {ω f g j : Phase d → ℝ≥0∞}
    (hw : Measurable ω) (hw0 : ∀ z, ω z ≠ 0) (hwt : ∀ z, ω z ≠ ⊤)
    (hf : Measurable f) (hg : Measurable g) (hj : Measurable j) (L : ℝ≥0∞) (hl : L ≠ ⊤)
    {Y Y₀ : Phase d → ℝ} (hi : Integrable Y) (hi₀ : Integrable Y₀)
    (h : ∀ z, ‖Y z - Y₀ z‖ₑ ≤ f z * (g z + L * j z)) :
    ‖∫ z, Y z‖ₑ ^ 2 ≤
      4 * (∫⁻ z, f z ^ 2 / ω z) * ((∫⁻ z, ω z * g z ^ 2) + L^2 * (∫⁻ z, j z ^ 2 * ω z))
      + 2 * ‖∫ z, Y₀ z‖ₑ ^ 2 := by
  have hc : (∫⁻ z, ω z * (g z + L * j z) ^ 2) ≤
      2 * ((∫⁻ z, ω z * g z ^ 2) + L^2 * (∫⁻ z, j z ^ 2 * ω z)) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hl),
      ← lintegral_add_left (show Measurable (fun z => ω z * g z ^ 2) from hw.mul (hg.pow_const 2)), ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun z => ?_
    refine (mul_le_mul' le_rfl (add_sq_le (g z) (L * j z))).trans (le_of_eq ?_)
    ring
  have hd : ‖(∫ z, Y z) - ∫ z, Y₀ z‖ₑ ≤ ∫⁻ z, f z * (g z + L * j z) := by
    rw [← integral_sub hi hi₀]
    exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono h)
  have hu := lintegral_mul_sq_le_prod volume (g := fun z => g z + L * j z) hf
    (hg.add (measurable_const.mul hj)) hw hw0 hwt
  have hv := (pow_le_pow_left' hd 2).trans (hu.trans (mul_le_mul' le_rfl hc))
  have ha : ‖∫ z, Y z‖ₑ ≤ ‖(∫ z, Y z) - ∫ z, Y₀ z‖ₑ + ‖∫ z, Y₀ z‖ₑ := by
    simpa only [sub_add_cancel] using enorm_add_le ((∫ z, Y z) - ∫ z, Y₀ z) (∫ z, Y₀ z)
  exact (pow_le_pow_left' ha 2).trans ((add_sq_le _ _).trans
    ((mul_le_mul' le_rfl (add_le_add hv le_rfl)).trans (le_of_eq (by ring))))

theorem pair_integrable (Θ : F →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    {k : Pos d → F} (hk : Continuous k) {M : ℝ} (hM : ∀ y, ‖k y‖ ≤ M)
    {Y W : Phase d → Pos d} (hy : Continuous Y) (hw : Continuous W)
    {a : Phase d → E₁} {b : Phase d → E₂} (hma : StronglyMeasurable a) (ha : Integrable a) (hb : Continuous b) (hi : Integrable b) :
    Integrable (fun z => ∫ c, Θ (k (Y z - W c)) (b c) (a z)) := by
  have hj : Integrable (Function.uncurry fun z c => Θ (k (Y z - W c)) (b c) (a z))
      (volume.prod volume) := by
    have h₁ := (ha.norm.mul_prod hi.norm).const_mul (bilinNorm Θ * M)
    refine h₁.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hF : Continuous (fun p : Phase d × Phase d => Θ (k (Y p.1 - W p.2)) (b p.2)) :=
        (Θ.continuous.comp (hk.comp ((hy.comp continuous_fst).sub
          (hw.comp continuous_snd)))).clm_apply (hb.comp continuous_snd)
      exact (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hF.stronglyMeasurable.prodMk (hma.comp_measurable measurable_fst))).aestronglyMeasurable
    · let v := k (Y p.1 - W p.2)
      change ‖Θ v (b p.2) (a p.1)‖ ≤ bilinNorm Θ * M * (‖a p.1‖ * ‖b p.2‖)
      have hv := (bilinNorm_apply Θ v).trans (mul_le_mul_of_nonneg_left (hM _) (bilinNorm_nonneg Θ))
      refine ((Θ v (b p.2)).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_right (((Θ v).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (norm_nonneg _)).trans ?_
      exact le_of_eq (by ring)
  exact hj.integral_prod_left

#print axioms split_cs
#print axioms pair_integrable
end KineticRiesz.Pro.GradPair
end
