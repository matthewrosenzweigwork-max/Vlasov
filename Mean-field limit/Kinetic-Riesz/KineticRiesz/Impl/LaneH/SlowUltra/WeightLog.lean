module
public import KineticRiesz.Impl.LaneH.SlowUltra.ScalarProfileCalc
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def weightRadius (x : E) : ℝ := Real.sqrt (1+‖x‖^2)

theorem weightRadius_smooth : ContDiff ℝ ∞ (weightRadius (E := E)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ => by positivity)

omit [InnerProductSpace ℝ E] in
theorem weightRadius_ge_one (x : E) : 1 ≤ weightRadius x := by
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg ‖x‖])

omit [InnerProductSpace ℝ E] in
theorem norm_le_weightRadius (x : E) : ‖x‖ ≤ weightRadius x := by
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)

omit [InnerProductSpace ℝ E] in
theorem weightRadius_pos (x : E) : 0 < weightRadius x := zero_lt_one.trans_le (weightRadius_ge_one x)

theorem fderiv_weightRadius (x : E) : fderiv ℝ weightRadius x = (weightRadius x)⁻¹ • innerSL ℝ x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1).sqrt (by positivity)
  unfold weightRadius
  rw [h.fderiv]
  rw [two_nsmul, ← two_smul ℝ, smul_smul]
  congr 1
  field_simp [show Real.sqrt (1+‖x‖^2) ≠ 0 from (weightRadius_pos x).ne']

theorem fderiv_weightRadius_le (x : E) : ‖fderiv ℝ weightRadius x‖ ≤ 1 := by
  have hpos := weightRadius_pos x
  rw [fderiv_weightRadius,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),innerSL_apply_norm,
    inv_mul_eq_div,div_le_one hpos]
  exact norm_le_weightRadius x

theorem fderiv_fderiv_weightRadius_le (x : E) :
    ‖fderiv ℝ (fderiv ℝ weightRadius) x‖ ≤ 2 := by
  let r := weightRadius (E := E)
  have hr := weightRadius_pos x
  have hr1 := weightRadius_ge_one x
  have hr2 := norm_le_weightRadius x
  have hi : DifferentiableAt ℝ (fun y : E => (r y)⁻¹) x :=
    (differentiableAt_inv hr.ne').comp x (weightRadius_smooth.differentiable (by simp) x)
  have hD : fderiv ℝ weightRadius = fun z : E => (r z)⁻¹ • innerSL ℝ z :=
    funext fderiv_weightRadius
  rw [hD,fderiv_fun_smul hi (innerSL ℝ (E := E)).differentiableAt]
  rw [(innerSL ℝ (E := E)).fderiv]
  have hIn : fderiv ℝ (fun y : E => (r y)⁻¹) x = (-(r x^2)⁻¹) • fderiv ℝ r x :=
    (((hasDerivAt_inv hr.ne').comp_hasFDerivAt x
      ((weightRadius_smooth.differentiable (by simp) x).hasFDerivAt))).fderiv
  have hInv : 0 ≤ (r x)⁻¹ := inv_nonneg.mpr hr.le
  have hInv2 : 0 ≤ (r x^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hstep : (r x^2)⁻¹ * ‖x‖ ≤ 1 := by
    rw [inv_mul_eq_div,div_le_one (sq_pos_of_pos hr)]
    nlinarith
  have hTerm1 : ‖(r x)⁻¹ • innerSL ℝ (E := E)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg hInv]
    exact (mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ (E := E)) hInv).trans (by simpa using inv_le_one_of_one_le₀ hr1)
  have hTerm2 : ‖(fderiv ℝ (fun y : E => (r y)⁻¹) x).smulRight (innerSL ℝ x)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply,hIn,innerSL_apply_norm]
    calc
      _ ≤ (‖-(r x^2)⁻¹‖ * ‖fderiv ℝ r x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg _)
      _ = ((r x^2)⁻¹ * ‖x‖) * ‖fderiv ℝ r x‖ := by
        rw [norm_neg,Real.norm_of_nonneg hInv2]; ring
      _ ≤ 1 * 1 := mul_le_mul hstep (fderiv_weightRadius_le x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  calc
    _ ≤ ‖(r x)⁻¹ • innerSL ℝ (E := E)‖ +
        ‖(fderiv ℝ (fun y : E => (r y)⁻¹) x).smulRight (innerSL ℝ x)‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ 1+1 := add_le_add hTerm1 hTerm2
    _ = 2 := by norm_num

def radialWeight (x : E) : ℝ := Real.exp (-weightRadius x)

theorem radialWeight_smooth : ContDiff ℝ ∞ (radialWeight (E := E)) :=
  Real.contDiff_exp.comp weightRadius_smooth.neg

theorem radialWeight_differential (x : E) :
    ‖fderiv ℝ radialWeight x‖ ≤ radialWeight x ∧
      ‖fderiv ℝ (fderiv ℝ radialWeight) x‖ ≤ 3 * radialWeight x := by
  have h1 := fderiv_real_profile Real.differentiable_exp
    (weightRadius_smooth.neg.differentiable (by simp)) x
  have h2 := profile_second_norm_le Real.contDiff_exp weightRadius_smooth.neg x
  have hr : radialWeight (E := E) = Real.exp ∘ fun z => -weightRadius z := rfl
  have hneg : fderiv ℝ (fun z : E => -weightRadius z) = fun z => -fderiv ℝ weightRadius z :=
    funext fun z => fderiv_neg
  rw [hneg,Real.deriv_exp] at h1
  simp only [hneg,Real.deriv_exp,norm_neg,abs_of_pos (Real.exp_pos _)] at h2
  rw [fderiv_fun_neg,ContinuousLinearMap.opNorm_neg] at h2
  have hPos : 0 ≤ radialWeight x := (Real.exp_pos _).le
  have hF := fderiv_weightRadius_le x
  have hFF := fderiv_fderiv_weightRadius_le x
  rw [hr]
  refine ⟨?_,h2.trans ?_⟩
  · rw [h1]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_neg]
    change ‖radialWeight x‖ * ‖fderiv ℝ weightRadius x‖ ≤ radialWeight x
    rw [Real.norm_of_nonneg hPos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hF hPos
  · change radialWeight x * ‖fderiv ℝ (fderiv ℝ weightRadius) x‖ +
      radialWeight x * ‖fderiv ℝ weightRadius x‖^2 ≤ 3 * radialWeight x
    have hB : ‖fderiv ℝ weightRadius x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hF
    nlinarith [mul_le_mul_of_nonneg_left hFF hPos,mul_le_mul_of_nonneg_left hB hPos]

end KineticRiesz.Impl.LaneH.SlowUltra
