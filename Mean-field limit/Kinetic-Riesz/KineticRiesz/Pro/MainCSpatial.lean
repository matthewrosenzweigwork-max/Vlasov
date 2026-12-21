module
public import KineticRiesz.Pro.MainCUnshifted

/-! Projection of the phase derivatives. Both direction arguments
are arbitrary and can consequently depend on all particle labels. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {T : ℝ≥0}
    {U : ℝ × Phase d × Phase d → ℝ} {C : ℝ}

open KineticRiesz.Impl.LaneB.LemStats

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] {V : ℝ × E × E → ℝ} {t : ℝ}

theorem along_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : F → ℝ} {x : F} (hd : DifferentiableAt ℝ V x) (w : F) :
    HasDerivAt (fun u : ℝ => V (x + (u - 1) • w)) (fderiv ℝ V x w) 1 := by
  have h := (((hasDerivAt_id' (1:ℝ)).sub_const 1).smul_const w).const_add x
  have he : (fun u : ℝ => x + (u - 1) • w) 1 = x := by simp
  have hd' := hd.hasFDerivAt
  rw [← he] at hd'
  simpa only [he, Function.comp_def, one_smul] using hd'.comp_hasDerivAt (1:ℝ) h

noncomputable def spatial (V : ℝ × E × E → ℝ) (t : ℝ) (p w : E × E) : ℝ :=
  fderiv ℝ V (t,p) (0,w)

theorem spatial_line {x y : E} (hd : DifferentiableAt ℝ V (t,x,y)) (v w : E) :
    HasDerivAt (fun u : ℝ => V (t,x + (u-1) • v,y + (u-1) • w)) (spatial V t (x,y) (v,w)) 1 := by
  simpa only [spatial,Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
    along_line hd ((0:ℝ),v,w)

theorem spatial_row {L : ℝ} (hV : ∀ p : E × E, |V (t,p)| ≤ C)
    (hL : ∀ p q, |V (t,p)-V (t,q)| ≤ L * ‖p-q‖) (hC : Continuous fun p => V (t,p))
    (x : E) (v : E) (hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ V (t,x,y)) :
    HasDerivAt (fun u : ℝ => ∫ y, V (t,x + (u-1) • v,y) ∂μ)
      (∫ y, spatial V t (x,y) (v,0) ∂μ) 1 ∧
    Integrable (fun y => spatial V t (x,y) (v,0)) μ := by
  have h := deriv_lip_integral (ν := μ) (τ := 2) (t := 1)
    (F := fun u y => V (t,x + (u-1) • v,y)) (V := fun y => spatial V t (x,y) (v,0))
    (C := L * ‖v‖) (by constructor <;> norm_num)
  have hi (u : ℝ) (_ : u ∈ Icc (0:ℝ) 2) :
      Integrable (fun y => V (t,x + (u-1) • v,y)) μ :=
    Integrable.of_bound (hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hV _))
  refine (h hi ?_ ?_).symm
  · intro u _ r _ y
    refine (hL _ _).trans_eq ?_
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [sub_self, norm_zero, max_eq_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)), add_sub_add_left_eq_sub,
      ← sub_smul, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    ring
  · filter_upwards [hd] with y hy
    simpa only [smul_zero,add_zero] using spatial_line hy v 0

theorem spatial_col {L : ℝ} (hV : ∀ p : E × E, |V (t,p)| ≤ C)
    (hL : ∀ p q, |V (t,p)-V (t,q)| ≤ L * ‖p-q‖) (hC : Continuous fun p => V (t,p))
    (x : E) (v : E) (hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ V (t,y,x)) :
    HasDerivAt (fun u : ℝ => ∫ y, V (t,y,x + (u-1) • v) ∂μ)
      (∫ y, spatial V t (y,x) (0,v) ∂μ) 1 ∧
    Integrable (fun y => spatial V t (y,x) (0,v)) μ := by
  have h := deriv_lip_integral (ν := μ) (τ := 2) (t := 1)
    (F := fun u y => V (t,y,x + (u-1) • v)) (V := fun y => spatial V t (y,x) (0,v))
    (C := L * ‖v‖) (by constructor <;> norm_num)
  have hi (u : ℝ) (_ : u ∈ Icc (0:ℝ) 2) :
      Integrable (fun y => V (t,y,x + (u-1) • v)) μ :=
    Integrable.of_bound (hC.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable C
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hV _))
  refine (h hi ?_ ?_).symm
  · intro u _ r _ y
    refine (hL _ _).trans_eq ?_
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    simp only [sub_self, norm_zero, max_eq_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)), add_sub_add_left_eq_sub,
      ← sub_smul, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    ring
  · filter_upwards [hd] with y hy
    simpa only [smul_zero,add_zero] using spatial_line hy 0 v

#print axioms spatial_row
#print axioms spatial_col
end KineticRiesz.Pro.MainC
