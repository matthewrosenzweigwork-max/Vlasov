module
public import KineticRiesz.Ext.KRTight.Wave
public import KineticRiesz.Ext.KRField.Moments
public import KineticRiesz.Impl.LaneE.CriterionNormalizationTV

/-! The real and imaginary scalar moment estimates applied to the two coordinates
of the empirical Fourier coefficient. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open FourierTransform BesselPotentialSpace
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d N : ℕ} {q : ℝ} {T : ℝ≥0}
open KineticRiesz.Impl.LaneE.Criterion

theorem coef_proj {ρ : Phase d → ℝ} (hρ : IsProbDensity ρ) (ξ : PhaseE d) (Z : Config d N)
    (L : ℂ →L[ℝ] ℝ) :
    L (coef ρ ξ Z) = initFluct ρ N (fun y => L (plane ξ y)) Z := by
  have := densMeas_isProbabilityMeasure' hρ
  have hp : Continuous (plane ξ) := by unfold plane; fun_prop
  have hi : Integrable (plane ξ) (densMeas ρ) :=
    Integrable.of_bound hp.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
      rw [plane,Complex.norm_exp_ofReal_mul_I])
  rw [coef,← Complex.ofReal_inv,← Complex.real_smul,map_smul,map_sum,smul_eq_mul]
  simp only [map_sub,← L.integral_comp_comm hi,integral_densMeas hρ,initFluct]

theorem coef_norm_pow (z : ℂ) (j : ℕ) :
    ENNReal.ofReal (‖z‖^j) ≤ (2:ℝ≥0∞)^j * (‖z.re‖ₑ^j + ‖z.im‖ₑ^j) := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.re| |z.im| with hc|hc
  · refine le_trans ?_ (mul_le_mul_right (le_add_of_nonneg_left zero_le) _)
    have hv := pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 2 * |z.im|) j
    refine (ENNReal.ofReal_le_ofReal hv).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (abs_nonneg _),Real.enorm_eq_ofReal_abs]
    norm_num
  · refine le_trans ?_ (mul_le_mul_right (le_add_of_nonneg_right zero_le) _)
    have hv := pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 2 * |z.re|) j
    refine (ENNReal.ofReal_le_ofReal hv).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (abs_nonneg _),Real.enorm_eq_ofReal_abs]
    norm_num

variable {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

theorem coef_moment (hf : IsLengthAdmissible w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ ξ : PhaseE d,
      ∫⁻ Z : Config d N, ENNReal.ofReal (‖coef (f t) ξ Z‖^(4*k)) ∂prodLaw (f t) N ≤ M := by
  obtain ⟨C,hC,hb⟩ := initFluct_moment d (4*k) (by exact ⟨2*k,by omega⟩) (by omega)
  refine ⟨(2:ℝ≥0∞)^(4*k) * (C + C), by finiteness,?_⟩
  intro N hN t ht ξ
  have hp := isProbDensity_of_continuous (hsol.regular t ht).1.continuous (hsol.nonneg t ht)
    (KineticRiesz.Impl.LaneC.ShiftsAux.isProbabilityMeasure_densAt hf hsol ht)
  have hc : Continuous (plane ξ) := by unfold plane; fun_prop
  have hm : Measurable (plane ξ) := hc.measurable
  let r := fun z => (plane ξ z).re
  let i := fun z => (plane ξ z).im
  have hr : Measurable r := Complex.continuous_re.measurable.comp hm
  have hi : Measurable i := Complex.continuous_im.measurable.comp hm
  have h1 := hb (f t) hp r hr (fun z => (Complex.abs_re_le_norm _).trans (by
    rw [plane, Complex.norm_exp_ofReal_mul_I])) N hN
  have h2 := hb (f t) hp i hi (fun z => (Complex.abs_im_le_norm _).trans (by
    rw [plane, Complex.norm_exp_ofReal_mul_I])) N hN
  have hm' : Measurable (fun Z : Config d N => ‖initFluct (f t) N r Z‖ₑ^(4*k)) := by
    unfold initFluct; fun_prop
  have hh (Z : Config d N) : ENNReal.ofReal (‖coef (f t) ξ Z‖^(4*k)) ≤
      (2:ℝ≥0∞)^(4*k) * (‖initFluct (f t) N r Z‖ₑ^(4*k) + ‖initFluct (f t) N i Z‖ₑ^(4*k)) := by
    have hR : (coef (f t) ξ Z).re = initFluct (f t) N r Z := coef_proj hp ξ Z Complex.reCLM
    have hI : (coef (f t) ξ Z).im = initFluct (f t) N i Z := coef_proj hp ξ Z Complex.imCLM
    rw [← hR,← hI]
    exact coef_norm_pow _ _
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hm']
  exact mul_le_mul_right (add_le_add h1 h2) _

#print axioms coef_moment
end KineticRiesz.Pro.Fluct
