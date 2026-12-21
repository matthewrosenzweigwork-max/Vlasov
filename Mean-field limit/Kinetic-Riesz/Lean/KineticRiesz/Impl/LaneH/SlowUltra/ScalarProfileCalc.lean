module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open Set
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_real_profile {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {p : E → ℝ} (hp : Differentiable ℝ p) (z : E) :
    fderiv ℝ (f ∘ p) z = deriv f (p z) • fderiv ℝ p z :=
  (((hf (p z)).hasDerivAt).comp_hasFDerivAt z (hp z).hasFDerivAt).fderiv

theorem profile_second_norm_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : E → ℝ} (hp : ContDiff ℝ ∞ p) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ p)) z‖ ≤
      |deriv f (p z)| * ‖fderiv ℝ (fderiv ℝ p) z‖ +
      |deriv (deriv f) (p z)| * ‖fderiv ℝ p z‖ ^ 2 := by
  have hF := hf.differentiable (by simp)
  have hP := hp.differentiable (by simp)
  have hF' := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp)
  have hP' := (hp.fderiv_right (m := (1 : WithTop ℕ∞)) (by simp)).differentiable_one
  have hD : fderiv ℝ (f ∘ p) = fun y => (deriv f ∘ p) y • fderiv ℝ p y :=
    funext (fderiv_real_profile hF hP)
  rw [hD,fderiv_fun_smul ((hF' (p z)).comp z (hP z)) (hP' z)]
  let u := (deriv f ∘ p) z • fderiv ℝ (fderiv ℝ p) z
  let v := (fderiv ℝ (deriv f ∘ p) z).smulRight (fderiv ℝ p z)
  change ‖u+v‖ ≤ _
  refine (norm_add_le u v).trans (add_le_add ?_ ?_)
  · change ‖deriv f (p z) • fderiv ℝ (fderiv ℝ p) z‖ ≤ _
    exact (ContinuousLinearMap.opNorm_smul_le (deriv f (p z)) (fderiv ℝ (fderiv ℝ p) z)).trans_eq
      (by rw [Real.norm_eq_abs])
  · change ‖(fderiv ℝ (deriv f ∘ p) z).smulRight (fderiv ℝ p z)‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply,fderiv_real_profile hF' hP]
    calc
      _ ≤ (‖deriv (deriv f) (p z)‖ * ‖fderiv ℝ p z‖) * ‖fderiv ℝ p z‖ :=
        mul_le_mul_of_nonneg_right (norm_smul_le _ _) (norm_nonneg _)
      _ = _ := by rw [Real.norm_eq_abs]; ring

end KineticRiesz.Impl.LaneH.SlowUltra
