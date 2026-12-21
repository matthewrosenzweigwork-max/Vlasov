module

public import KineticRiesz.Pro.GradMeanCoefficient
public import KineticRiesz.Pro.GradPairSplit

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

open KineticRiesz.Pro.GradPair

local instance : NormedAddCommGroup (Mat d) := inferInstance
local instance : NormedSpace ℝ (Mat d) := inferInstance
local instance : NormedAddCommGroup (MatDual d) := inferInstance
local instance : NormedSpace ℝ (MatDual d) := inferInstance


local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
local instance {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

theorem left_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    bilinNorm (leftMap (F := F)) ≤ 1 := by
  unfold bilinNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖b * v D‖ ≤ _
  rw [norm_mul]
  calc _ ≤ ‖b‖ * (‖v‖ * ‖D‖) := mul_le_mul_of_nonneg_left (v.le_opNorm D) (norm_nonneg _)
    _ = _ := by ring

theorem right_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    bilinNorm (rightMap (E := E)) ≤ 1 := by
  unfold bilinNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  calc ‖inner ℝ b (D v)‖ ≤ ‖b‖ * ‖D v‖ := norm_inner_le_norm _ _
    _ ≤ ‖b‖ * (‖D‖ * ‖v‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- The map sending a vector w to the functional M ↦ ⟪v, M w⟫. -/
def argMap (v : Pos d) : Pos d →L[ℝ] MatDual d :=
  ((ContinuousLinearMap.compL ℝ (Mat d) (Pos d) ℝ) (innerSL ℝ v)).comp
    (ContinuousLinearMap.apply ℝ (Pos d))

theorem argMap_apply (v w : Pos d) : argMap v w = leftArg v w := rfl

theorem argMap_cont : Continuous (argMap (d := d)) := by
  have h : Continuous fun v : Pos d =>
      (ContinuousLinearMap.compL ℝ (Mat d) (Pos d) ℝ) (innerSL ℝ v) :=
    (ContinuousLinearMap.compL ℝ (Mat d) (Pos d) ℝ).continuous.comp (innerSL ℝ).continuous
  exact h.clm_comp continuous_const

theorem argMap_norm (v : Pos d) : ‖argMap v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun D => ?_
  calc ‖inner ℝ v (D w)‖ ≤ ‖v‖ * ‖D w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖D‖ * ‖w‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring
def leftD (v : Pos d) (P : Mat d) : Pos d →L[ℝ] MatDual d := (argMap v).comp P
-- leftD v P w = leftArg v (P w) definitionally.

structure TestData {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (ω : Phase d → ℝ) (X : Phase d → Pos d) (k : Pos d → Mat d)
    (Θ : Mat d →L[ℝ] E₂ →L[ℝ] E₁ →L[ℝ] ℝ)
    (D : Phase d → Pos d →L[ℝ] E₁) (β : Phase d → E₂) (R C r ρ : ℝ) : Prop where
  hΘ : bilinNorm Θ ≤ 1
  hD : StronglyMeasurable D
  hD0 : ∀ z, ‖D z‖ ≤ C * ω z
  hβ : Continuous β
  hi : Integrable β
  hb : ∀ z, ‖β z‖ ≤ C * ω z
  hlip : ∀ z z', ‖z - z'‖ ≤ R → ‖β z - β z'‖ ≤ C * ω z * ‖z - z'‖
  h : Bounds C r ρ (fun y => ∫ z, Θ (k (y - X z)) (β z))


#print axioms left_norm
#print axioms right_norm
#print axioms argMap_norm

end KineticRiesz.Pro.GradMean
