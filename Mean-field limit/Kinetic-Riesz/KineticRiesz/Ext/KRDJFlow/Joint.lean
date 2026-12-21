module
public import KineticRiesz.Ext.KRDJFlow.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Recover joint C¹ regularity from the ODE and the continuous spatial
variation. Compare the complementary time interpolation argument in
`KineticRiesz.Impl.LaneD.LocalLimit.hasFDerivWithinAt_of_Dt`. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint_deriv {X : ℝ → E → E} {V : E → E}
    (ht : ∀ z t, HasDerivAt (fun u => X u z) (V (X t z)) t)
    (hx : ∀ t, Differentiable ℝ (X t))
    (hDx : Continuous fun p : ℝ × E => fderiv ℝ (X p.1) p.2) (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E => X q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (V (X p.1 p.2)) +
        (fderiv ℝ (X p.1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hhalf := half_pos hε
  have hs := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (ht p.2 p.1)) hhalf
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hDx.continuousAt (x := p)) _ hhalf
  filter_upwards [continuous_fst.continuousAt (x := p) |>.tendsto.eventually hs,
    ball_mem_nhds p hδ] with q htime hq
  have hq' : dist q.1 p.1 < δ ∧ dist q.2 p.2 < δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
    exact hq
  let L := fderiv ℝ (X p.1) p.2
  have hsp : ‖(X q.1 q.2 - L q.2) - (X q.1 p.2 - L p.2)‖ ≤ ε / 2 * ‖q.2 - p.2‖ := by
    have hder : ∀ y ∈ ball p.2 δ, HasFDerivWithinAt (fun z => X q.1 z - L z)
        (fderiv ℝ (X q.1) y - L) (ball p.2 δ) y := fun y _ =>
      ((hx q.1 y).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder (fun y hy => ?_)
      (convex_ball _ _) (mem_ball_self hδ) hq'.2
    have h := hc (x := (q.1,y)) (by rw [Prod.dist_eq]; exact max_lt hq'.1 hy)
    rw [dist_eq_norm] at h
    exact h.le
  change ‖X q.1 q.2 - X p.1 p.2 - ((q.1-p.1) • V (X p.1 p.2) + L (q.2-p.2))‖ ≤ _
  rw [map_sub, show X q.1 q.2 - X p.1 p.2 -
      ((q.1-p.1) • V (X p.1 p.2) + (L q.2 - L p.2)) =
      ((X q.1 q.2 - L q.2) - (X q.1 p.2 - L p.2)) +
      (X q.1 p.2 - X p.1 p.2 - (q.1-p.1) • V (X p.1 p.2)) by abel]
  refine (norm_add_le _ _).trans ((add_le_add hsp htime).trans ?_)
  have h₁ : ‖q.1-p.1‖ ≤ ‖q-p‖ := norm_fst_le (q-p)
  have h₂ : ‖q.2-p.2‖ ≤ ‖q-p‖ := norm_snd_le (q-p)
  nlinarith

theorem joint_contDiff {X : ℝ → E → E} {V : E → E}
    (hV : Continuous V)
    (ht : ∀ z t, HasDerivAt (fun u => X u z) (V (X t z)) t)
    (hx : ∀ t, Differentiable ℝ (X t))
    (hDx : Continuous fun p : ℝ × E => fderiv ℝ (X p.1) p.2) :
    ContDiff ℝ 1 (fun p : ℝ × E => X p.1 p.2) := by
  have h := joint_deriv ht hx hDx
  have hd : Differentiable ℝ (fun p : ℝ × E => X p.1 p.2) :=
    fun p => (h p).differentiableAt
  refine contDiff_one_iff_fderiv.mpr ⟨hd, ?_⟩
  rw [show fderiv ℝ (fun p : ℝ × E => X p.1 p.2) = _ from funext fun p => (h p).fderiv]
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp
    (hV.comp hd.continuous)).add (hDx.clm_comp continuous_const)

#print axioms joint_contDiff
end KineticRiesz.Pro.DJ
