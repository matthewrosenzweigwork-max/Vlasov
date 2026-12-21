module

public import KineticRiesz.Impl.LaneE.N6TopField

/-!
# th:main approximation chain, C4.2 node H2.c1field: field derivatives from spatial-density derivatives (source l.5368-5372)

The omitted density `(1 - B_t) U` of the transverse cut has phase gradient `O(1/δ)` but spatial density with `C¹` norm `O(δ)`
(two velocity components cost `δ²` in volume). Its field is then `O(δ)` in `C¹` "by moving the derivative onto the spatial
density": `‖D^j E[f]‖ ≤ ‖lsmul.flip‖ (A · nearConst + |B_R| A)` with `A ≥ sup ‖D^j ρ[f]‖`, `ρ[f]` supported in `B_R`.
-/

set_option autoImplicit false

@[expose] public section

namespace KineticRiesz.Impl.LaneE.C4

open MeasureTheory Set Metric
open scoped NNReal ContDiff

variable {d : ℕ}

/-- H2.c1field (source l.5370-5372, "the corresponding field therefore has `C¹` norm `O_T(δ)` by moving the derivative onto
the spatial density"): the `j`-th derivative of the field is bounded linearly by the sup of the `j`-th derivative of the
SPATIAL density (not of the phase density), for a spatial density supported in the ball of radius `R`. Route = the last
step of N6Top.norm_iteratedFDeriv_rieszFieldSmooth_le (SingIBP.rieszFieldSmooth_eq_conv +
LaneA.norm_iteratedFDeriv_conv_rieszForce_le + N6Top.integral_norm_le_of_support) at the level of `ρ`. -/
theorem norm_iteratedFDeriv_field_le_of_rho {s : ℝ} (hs0 : 0 ≤ s) (hsd : s + 1 < d) (j : ℕ)
    {f : Phase d → ℝ} (hρ1 : ContDiff ℝ 1 (spatialDensity f)) (hρj : ContDiff ℝ j (spatialDensity f))
    {R : ℝ} (hρR : ∀ y : Pos d, R < ‖y‖ → spatialDensity f y = 0) {A : ℝ}
    (hA : ∀ y, ‖iteratedFDeriv ℝ j (spatialDensity f) y‖ ≤ A) (x : Pos d) :
    ‖iteratedFDeriv ℝ j (rieszFieldSmooth s f) x‖ ≤
      ‖((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Pos d →L[ℝ] Pos d).flip)‖ *
        (A * LaneA.nearConst d s + (volume : Measure (Pos d)).real (closedBall 0 R) * A) := by
  have hd : 1 ≤ d := SingIBP.one_le_d_of hs0 hsd
  have hρc : HasCompactSupport (spatialDensity f) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Pos d) R) fun y hy => by
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact hρR y hy
  have hjvan : ∀ y : Pos d, R < ‖y‖ → iteratedFDeriv ℝ j (spatialDensity f) y = 0 := fun y hy => by
    refine Function.notMem_support.1 fun hmem => ?_
    have h1 := (support_iteratedFDeriv_subset (𝕜 := ℝ) j) hmem
    have h2 : tsupport (spatialDensity f) ⊆ closedBall 0 R :=
      closure_minimal (fun y' hy' => by
        rw [mem_closedBall, dist_zero_right]
        by_contra h; exact hy' (hρR y' (not_le.1 h))) isClosed_closedBall
    have h3 := h2 h1
    rw [mem_closedBall, dist_zero_right] at h3
    linarith
  rw [SingIBP.rieszFieldSmooth_eq_conv hs0 hsd hρ1 hρc]
  exact LaneA.norm_iteratedFDeriv_conv_rieszForce_le hd hs0 hsd j
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip) hρj hρc hA
    (N6Top.integral_norm_le_of_support hjvan hA) x

end KineticRiesz.Impl.LaneE.C4
