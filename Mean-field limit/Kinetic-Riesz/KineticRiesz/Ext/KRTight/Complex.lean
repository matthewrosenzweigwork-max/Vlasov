module
public import KineticRiesz.Ext.KRTight.Velocity
public import KineticRiesz.Ext.KRTight.PlaneMoment



set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}


private theorem coord_second {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    {g : Phase d → ℂ} (hm : Measurable g) (hg : MemLp g 2 (densMeas ρ))
    (N : ℕ) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    eLpNorm (fun Z : Config d N => ‖L (((Real.sqrt N)⁻¹ : ℂ) *
      ∑ i, (g (Z i) - ∫ y, g y ∂densMeas ρ))‖) 2 (prodLaw ρ N) ≤ eLpNorm g 2 (densMeas ρ) := by
  have := densMeas_isProbabilityMeasure' hρ
  let a := fun z => L (g z)
  have ha : Measurable a := L.continuous.measurable.comp hm
  have hab (z : Phase d) : ‖a z‖ ≤ ‖g z‖ := by rw [Real.norm_eq_abs]; exact hL _
  have hLa : MemLp a 2 (densMeas ρ) :=
    hg.mono ha.aestronglyMeasurable (Eventually.of_forall hab)
  have h1 := initFluct_second_le hρ ha hLa N
  have hi : Measurable (initFluct ρ N a) := by unfold initFluct; fun_prop
  rw [Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hi.aestronglyMeasurable] at h1
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ (↑(2:ℕ) : ℝ)⁻¹)
  rw [ENNReal.pow_rpow_inv_natCast (by norm_num), ENNReal.pow_rpow_inv_natCast (by norm_num)] at h2
  have eq (Z : Config d N) :
      L (((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (g (Z i) - ∫ y, g y ∂densMeas ρ)) = initFluct ρ N a Z := by
    rw [← Complex.ofReal_inv,← Complex.real_smul,map_smul,map_sum,smul_eq_mul]
    simp only [a,map_sub,← L.integral_comp_comm (hg.integrable (by norm_num)),
      integral_densMeas hρ,initFluct]
  simp_rw [eq]
  rw [eLpNorm_norm _ hi.aestronglyMeasurable]
  exact h2.trans (eLpNorm_mono ha.aestronglyMeasurable hab)

theorem complex_empirical_second {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ)
    {g : Phase d → ℂ} (hm : Measurable g) (hg : MemLp g 2 (densMeas ρ))
    (N : ℕ) :
    eLpNorm (fun Z : Config d N => ((Real.sqrt N)⁻¹ : ℂ) *
      ∑ i, (g (Z i) - ∫ y, g y ∂densMeas ρ)) 2 (prodLaw ρ N) ≤ 2 * eLpNorm g 2 (densMeas ρ) := by
  let u := fun Z : Config d N => ((Real.sqrt N)⁻¹ : ℂ) * ∑ i, (g (Z i) - ∫ y, g y ∂densMeas ρ)
  have hu : Measurable u := by unfold u; fun_prop
  let r := fun Z => ‖(u Z).re‖
  let i := fun Z => ‖(u Z).im‖
  have h (Z : Config d N) : ‖u Z‖ ≤ (r + i) Z := by
    simpa only [Pi.add_apply,r,i,Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (u Z)
  rw [two_mul]
  refine (eLpNorm_mono_real hu.aestronglyMeasurable h).trans
    ((eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ ?_))
  · exact coord_second hρ hm hg N Complex.reCLM Complex.abs_re_le_norm
  · exact coord_second hρ hm hg N Complex.imCLM Complex.abs_im_le_norm

#print axioms complex_empirical_second
end KineticRiesz.Pro.Fluct
