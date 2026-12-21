module

public import KineticRiesz.Frozen.Shared.Pos
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# X7g node GP.4b: time spent near the target (source l.8826-8831; reused at l.9126-9131)

"For any one source the component of relative position along `(v'-v)/|v'-v|` has derivative at least `W-2`.
Thus time in a ball of radius `r` about the target costs at most `2r/(W-2)`."

If a component `⟪e, Y⟫` (`‖e‖ ≤ 1`) of a path `Y` on `[a,b]` has derivative at least `c > 0`, the set of times with
`‖Y t‖ < r` has Lebesgue measure at most `2r/c`: on it `|⟪e, Y⟫| < r`, and `⟪e, Y⟫` grows at rate `c`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneD.X7g

open Set MeasureTheory

/-- **GP.4b.** -/
theorem volume_time_in_ball_le {d : ℕ} {a b c r : ℝ} (hc : 0 < c) {Y Y' : ℝ → Pos d} {e : Pos d}
    (he : ‖e‖ ≤ 1) (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (Y' t) (Icc a b) t)
    (hY' : ∀ t ∈ Icc a b, c ≤ inner ℝ e (Y' t)) :
    volume {t ∈ Icc a b | ‖Y t‖ < r} ≤ ENNReal.ofReal (2 * r / c) := by
  set g : ℝ → ℝ := fun t => inner ℝ e (Y t) with hg
  have hgd : ∀ t ∈ Icc a b, HasDerivWithinAt g (inner ℝ e (Y' t)) (Icc a b) t := fun t ht =>
    ((hasDerivWithinAt_const t (Icc a b) e).inner ℝ (hY t ht)).congr_deriv (by simp)
  have hcont : ContinuousOn g (Icc a b) := fun t ht => (hgd t ht).continuousWithinAt
  have hint : ∀ t ∈ interior (Icc a b), HasDerivAt g (inner ℝ e (Y' t)) t := fun t ht => by
    rw [interior_Icc] at ht
    exact (hgd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hmono := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont
    (fun t ht => (hint t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hint t ht).deriv]
      exact hY' t (interior_subset ht))
  have habs : ∀ t, ‖Y t‖ < r → |g t| < r := fun t ht =>
    (abs_real_inner_le_norm e (Y t)).trans_lt
      (by nlinarith [norm_nonneg e, norm_nonneg (Y t)])
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc]
  have hx' := habs x hx.2
  have hy' := habs y hy.2
  rcases le_total x y with hxy | hxy
  · have := hmono x hx.1 y hy.1 hxy
    rw [abs_of_nonpos (by linarith)]
    have h1 := (abs_lt.1 hx').1
    have h2 := (abs_lt.1 hy').2
    nlinarith
  · have := hmono y hy.1 x hx.1 hxy
    rw [abs_of_nonneg (by linarith)]
    have h1 := (abs_lt.1 hy').1
    have h2 := (abs_lt.1 hx').2
    nlinarith

end KineticRiesz.Impl.LaneD.X7g
