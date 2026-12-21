module
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Frozen.Shared.IsLengthAdmissible
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! F5. Both orientations of the weak pairing have absolutely integrable
integrands. The singular kernel here is evaluated at the integration variable
minus the target, as in the frozen source term. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
variable {d : ℕ}

lemma solution_integrable {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    (hf : IsLengthAdmissible w f₀) {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (a : Icc (0:ℝ) T) : Integrable (f a) := by
  refine ⟨(hsol.regular a a.2).1.continuous.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hsol.nonneg a a.2))]
  have he := congrArg (fun μ : Measure (Phase d) => μ univ) (hsol.pushforward a a.2)
  simp only [Measure.map_apply (hsol.flow_continuous a a.2).measurable MeasurableSet.univ,
    Set.preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at he
  rw [← he]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf.1.1)).mp hf.1.2.1.2

lemma kernel_integrable {E : Type} [NormedAddCommGroup E] {G : Phase d → E}
    {F : Phase d → ℝ} {K : Pos d → Pos d} {x : Pos d}
    (hm : AEStronglyMeasurable F)
    (hk : (∫⁻ y : Phase d, ‖K (y.1-x)‖ₑ * ‖G y‖ₑ) < ⊤)
    {C : ℝ} (hb : ∀ y, ‖F y‖ ≤ (‖K (y.1-x)‖ * ‖G y‖) * C) : Integrable F := by
  refine ⟨hm, ?_⟩
  have hp (y : Phase d) : ‖F y‖ₑ ≤ (‖K (y.1-x)‖ₑ * ‖G y‖ₑ) * ENNReal.ofReal C := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hb y)
  refine (lintegral_mono hp).trans_lt ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top hk ENNReal.ofReal_lt_top

lemma velocity_measurable {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {f : Phase d → ℝ} (hf : ContDiff ℝ 1 f) (x : Pos d) :
    AEStronglyMeasurable (fun y : Phase d => fderiv ℝ f y (0, K (y.1-x))) := by
  have hKm : Measurable K := measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn
  have h₁ := (hf.continuous_fderiv one_ne_zero).stronglyMeasurable
  have h₂ : StronglyMeasurable fun y : Phase d => ((0 : Pos d), K (y.1-x)) :=
    (measurable_const.prodMk (hKm.comp (measurable_fst.sub_const _))).stronglyMeasurable
  exact ((continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
    (h₁.prodMk h₂)).aestronglyMeasurable

lemma velocity_bound (g : Phase d → ℝ) (y : Phase d) (c : Pos d) :
    ‖fderiv ℝ g y (0,c)‖ ≤ ‖fderiv ℝ g y‖ * ‖c‖ := by
  refine ((fderiv ℝ g y).le_opNorm _).trans (le_of_eq ?_)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

theorem linSource_bounds {d : ℕ} (hd : 2 ≤ d) {K : Pos d → Pos d}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (a : Icc (0:ℝ) T)
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (hb : ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) (z : Phase d) :
    Integrable (fun y => fderiv ℝ (f a) y (0, K (y.1-z.1)) * g y) ∧
    Integrable (fun y => f a y * fderiv ℝ g y (0, K (y.1-z.1))) := by
  have hf := (hsol.regular a a.2).1
  constructor
  · obtain ⟨B,hB⟩ := LaneA.kernelGradBound hd hK2 hs hKb hr hw hsol
    refine kernel_integrable (G := fderiv ℝ (f a)) (K := K) (x := z.1) (C := C)
      ((velocity_measurable hK2 hf z.1).mul hg.continuous.aestronglyMeasurable)
      ((hB a a.2 z.1).trans_lt ENNReal.coe_lt_top) ?_
    intro y
    rw [norm_mul,mul_comm ‖K _‖]
    exact mul_le_mul (velocity_bound (f a) y _) (by simpa [Real.norm_eq_abs] using (hb y).1)
      (norm_nonneg _) (by positivity)
  · obtain ⟨B,hB⟩ := hsol.weighted
    obtain ⟨D,hD⟩ := LaneA.kernel_bound_of_ae_le hd hK2 hKb hr hw
      (T := T) (fun t y => ‖f t y‖ₑ) B (fun t ht => Eventually.of_forall fun y => by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hsol.nonneg t ht y)]
        exact ENNReal.ofReal_le_ofReal ((hB t ht).1 y))
    refine kernel_integrable (G := f a) (K := K) (x := z.1) (C := C)
      (hf.continuous.aestronglyMeasurable.mul (velocity_measurable hK2 hg z.1))
      ((hD a a.2 z.1).trans_lt ENNReal.coe_lt_top) ?_
    intro y
    rw [norm_mul,mul_comm ‖K _‖,mul_assoc, mul_comm ‖K _‖]
    exact mul_le_mul_of_nonneg_left ((velocity_bound g y _).trans
      (mul_le_mul_of_nonneg_right (hb y).2 (norm_nonneg _))) (norm_nonneg _)

#print axioms solution_integrable
#print axioms linSource_bounds
end KineticRiesz.Pro.Fluct
