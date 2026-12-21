module
public import KineticRiesz.Ext.KRIBP.Velocity
public import KineticRiesz.Ext.KRIBP.Bounds

/-! F5, manuscript lines 3278–3307. The frozen backward source coincides with
the integrated velocity derivative in the second Hoeffding projection. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem linSource_integrable {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (a : Icc (0:ℝ) T)
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hb : ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) (z : Phase d) :
    Integrable (fun y => fderiv ℝ g y (0, K (y.1-z.1))) (densMeas (f a)) := by
  have hm := (hsol.regular a a.2).1.continuous.measurable.ennreal_ofReal
  refine (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr ?_
  simp_rw [ENNReal.toReal_ofReal (hsol.nonneg a a.2 _),smul_eq_mul]
  exact (linSource_bounds hd hK2 hs hKb hr hw hsol a g hg hb z).2

theorem linSource_eq {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (a : Icc (0:ℝ) T)
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hb : ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) (z : Phase d) :
    linSource K (f a) g z = ∫ y, fderiv ℝ g y (0, K (y.1-z.1)) ∂densMeas (f a) := by
  obtain ⟨h₁,h₂⟩ := linSource_bounds hd hK2 hs hKb hr hw hsol a g hg hb z
  have h₃ := (solution_integrable hf hsol a).mul_bdd hg.continuous.aestronglyMeasurable
    (c := C) (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using (hb y).1)
  have hf' := (hsol.regular a a.2).1
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul
    hf'.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hsol.nonneg a a.2 _),smul_eq_mul]
  exact (velocity_ibp (hf'.differentiable one_ne_zero) (hg.differentiable one_ne_zero)
    (fun x => K (x-z.1)) h₁ h₂ h₃).symm

#check linSource_integrable
#print axioms linSource_integrable
#check linSource_eq
#print axioms linSource_eq
end KineticRiesz.Pro.Fluct
