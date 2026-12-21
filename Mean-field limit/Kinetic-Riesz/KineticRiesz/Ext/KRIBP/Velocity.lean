module
public import KineticRiesz.Frozen.LaneE.LinSource
public import KineticRiesz.Frozen.Shared.densMeas
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! F5, manuscript lines 3278–3307. Integrate in velocity first, with no derivative
of the position-dependent direction. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
variable {d : ℕ}

lemma velocity_fderiv {f : Phase d → ℝ} (hf : Differentiable ℝ f) (x v c : Pos d) :
    fderiv ℝ (fun w => f (x,w)) v c = fderiv ℝ f (x,v) (0,c) := by
  have hd : HasFDerivAt (fun w => f (x,w))
      ((fderiv ℝ f (x,v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) v :=
    (hf (x,v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)
  rw [hd.fderiv]
  rfl

/-- Velocity integration by parts for any position-dependent direction, under
the three integrability conditions required by Fubini and integration by parts. -/
theorem velocity_ibp {f g : Phase d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (b : Pos d → Pos d)
    (h₁ : Integrable (fun y : Phase d => fderiv ℝ f y (0, b y.1) * g y))
    (h₂ : Integrable (fun y : Phase d => f y * fderiv ℝ g y (0, b y.1)))
    (h₃ : Integrable (fun y : Phase d => f y * g y)) :
    (∫ y, f y * fderiv ℝ g y (0, b y.1)) =
      -(∫ y, fderiv ℝ f y (0, b y.1) * g y) := by
  refine (integral_prod _ h₂).trans (Eq.trans ?_ (congrArg Neg.neg (integral_prod _ h₁).symm))
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae,h₃.prod_right_ae] with x h₁x h₂x h₃x
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun v => f (x,v)) (g := fun v => g (x,v)) (v := b x)
    (by simpa only [velocity_fderiv hf] using h₁x)
    (by simpa only [velocity_fderiv hg] using h₂x) h₃x
    (fun v _ => (hf.comp ((differentiable_const x).prodMk differentiable_id)) v)
    (fun v _ => (hg.comp ((differentiable_const x).prodMk differentiable_id)) v)
  simpa only [velocity_fderiv hf,velocity_fderiv hg] using h

#print axioms velocity_ibp
end KineticRiesz.Pro.Fluct
