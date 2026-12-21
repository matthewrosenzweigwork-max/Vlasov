module
public import KineticRiesz.Pro.MainCDeleteCenter
public import KineticRiesz.Pro.MainCDeleteField

/-! Centered one-body term in (C), manuscript lines 2894–2902. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


def scoreRow (g : Phase d → ℝ) (J : Pos d → Pos d) (z : Phase d) :=
  inner ℝ (velScore g z) (J z.1)

lemma row_sq_bound {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (h0 : ∀ z, 0 ≤ g z) {D B : ℝ} 
    (hM : ∫⁻ z, (1 + ENNReal.ofReal ((‖fderiv ℝ g z‖ / g z)^2)) ∂densMeas g ≤ ENNReal.ofReal (D^2))
    {J : Pos d → Pos d} (hJ : ∀ x, ‖J x‖ ≤ B) :
    ∫⁻ z, ‖scoreRow g J z‖ₑ^2 ∂densMeas g ≤ ENNReal.ofReal ((D*B)^2) := by
  have hB := (norm_nonneg _).trans (hJ 0)
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul_left hM _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have h : |scoreRow g J z| ≤ ‖fderiv ℝ g z‖ / g z * B := by
    rw [scoreRow,velocity_inner hg h0,abs_div,abs_of_nonneg (h0 z),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (h0 z)
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ g z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact max_le ((norm_zero (E := Pos d)).le.trans hB) (hJ _)
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _)]
  refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h 2)) ?_
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (le_add_left le_rfl) _

lemma row_error (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (ht : t ∈ Icc (0:ℝ) T)
    {D B : ℝ} (hD : 0 ≤ D)
    (hM : ∫⁻ z, (1 + ENNReal.ofReal ((‖fderiv ℝ (f t) z‖ / f t z)^2))
      ∂densMeas (f t) ≤ ENNReal.ofReal (D^2))
    {J : Pos d → Pos d} (hm : Measurable J) (hJ : ∀ x, ‖J x‖ ≤ B) (N : ℕ) :
    ∫⁻ Z, ‖∑ i, scoreRow (f t) J (Z i)‖ₑ ∂prodLaw (f t) N ≤
      ENNReal.ofReal (Real.sqrt N * (D*B)) := by
  have := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have h0 := hsol.nonneg t ht
  have hB := (norm_nonneg _).trans (hJ 0)
  have hm' : Measurable (scoreRow (f t) J) :=
    (deletedVelocity_meas hg).inner (hm.comp measurable_fst)
  refine sum_centered_L1 (densMeas (f t)) hm' ?_ (by positivity) (row_sq_bound hg h0 hM hJ) N
  rw [densMeas, integral_withDensity_eq_integral_toReal_smul
    hg.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    (fine_grad_mean_zero hw hsol ht J B hm.stronglyMeasurable hJ).2
  simp only [scoreRow,ENNReal.toReal_ofReal (h0 _),smul_eq_mul,real_inner_smul_left]

end KineticRiesz.Pro.MainC
