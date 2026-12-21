module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# th:main approximation chain, C4.1 node H1.d.1: continuity of the field gap on a ball (source l.5327-5333, eq:unif)

eq:unif is closed by the integral Gronwall bound C4Traj.traj_dist_int, whose forcing `δ` must be continuous. The source
compares the fields on a fixed enlarged ball (l.5316). For jointly continuous fields `G, H` (e.g. D's clamped fields
`extField`, which are `IsJC`), `δ(u) = sup_{‖x‖ ≤ R} ‖G_u x - H_u x‖` is continuous and dominates the gap on the ball.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open Set Metric

variable {X Y : Type*} [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup Y]

/-- Sup of the field gap over the closed ball of radius `R`. -/
noncomputable def ballGap (G H : ℝ → X → Y) (R : ℝ) (u : ℝ) : ℝ :=
  sSup ((fun x => ‖G u x - H u x‖) '' closedBall (0 : X) R)

theorem continuous_ballGap {G H : ℝ → X → Y} (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hH : Continuous (fun p : ℝ × X => H p.1 p.2)) (R : ℝ) : Continuous (ballGap G H R) :=
  (isCompact_closedBall (0 : X) R).continuous_sSup (f := fun u x => ‖G u x - H u x‖)
    (by fun_prop)

theorem le_ballGap {G H : ℝ → X → Y} (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hH : Continuous (fun p : ℝ × X => H p.1 p.2)) {R : ℝ} (u : ℝ) {x : X}
    (hx : x ∈ closedBall (0 : X) R) : ‖G u x - H u x‖ ≤ ballGap G H R u := by
  have hc : Continuous fun x => ‖G u x - H u x‖ := by fun_prop
  exact le_csSup ((isCompact_closedBall (0 : X) R).image hc).bddAbove (mem_image_of_mem _ hx)

theorem ballGap_nonneg {G H : ℝ → X → Y} (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hH : Continuous (fun p : ℝ × X => H p.1 p.2)) {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    0 ≤ ballGap G H R u :=
  (norm_nonneg _).trans (le_ballGap hG hH u (x := 0) (mem_closedBall_self hR))

end KineticRiesz.Impl.LaneE.C4
