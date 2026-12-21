module
public import KineticRiesz.Pro.MainCClip
public import KineticRiesz.Frozen.LaneC.Sec2.PairB
public import KineticRiesz.Frozen.LaneC.Sec2.PairA
public import KineticRiesz.Impl.LaneC.LemPairJoint

/-! The weighted primitive on a pair characteristic. The endpoint
term at the moving lower limit vanishes. Only continuity of the
integrand is used, including for the cutoff score. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC

noncomputable def window (g : ℝ → ℝ) (h t : ℝ) : ℝ :=
  ∫ u in max (t - h) 0..t, (1 - (t-u)/h) * g u

theorem integral_moving {g v : ℝ → ℝ} (hg : Continuous g) {v' t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => ∫ u in v r..r, g u) (g t - g (v t) * v') t := by
  have hd (x : ℝ) : HasDerivAt (fun r => ∫ u in (0 : ℝ)..r, g u) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ((hd t).sub ((hd (v t)).comp t hv)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => ?_)
  change (∫ u in v r..r, g u) = (∫ u in (0 : ℝ)..r, g u) - ∫ u in (0 : ℝ)..v r, g u
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans
    (intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)))

theorem weighted_moving {g v : ℝ → ℝ} (hg : Continuous g) {v' t h : ℝ}
    (hv : HasDerivAt v v' t) (hh : 0 < h) (hz : v' = 0 ∨ v t = t - h) :
    HasDerivAt (fun r => ∫ u in v r..r, (1 - (r-u)/h) * g u)
      (g t - h⁻¹ * ∫ u in v t..t, g u) t := by
  have hU : Continuous fun u => u * g u := continuous_id.mul hg
  have he : (fun r => ∫ u in v r..r, (1 - (r-u)/h) * g u) =
      fun r => (1 - r/h) * (∫ u in v r..r, g u) + h⁻¹ * ∫ u in v r..r, u * g u := by
    funext r
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((show Continuous (fun u => (1-r/h) * g u) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun u => h⁻¹ * (u * g u)) by fun_prop).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have hd := ((((hasDerivAt_id' t).div_const h).const_sub 1).mul
    (integral_moving hg hv)).add ((integral_moving hU hv).const_mul h⁻¹)
  rw [he]
  convert hd using 1
  rcases hz with hz|hz
  · rw [hz]; ring
  · rw [hz]
    field_simp
    ring

theorem window_left {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    HasDerivWithinAt (window g h) (g t - h⁻¹ * ∫ u in max (t-h) 0..t, g u) (Iic t) t := by
  rcases le_or_gt t h with ht|ht
  · have hd := weighted_moving hg (hasDerivAt_const t (0 : ℝ)) hh (Or.inl rfl)
    rw [max_eq_right (by linarith : t-h ≤ 0)]
    refine hd.hasDerivWithinAt.congr (fun r hr => ?_) ?_
    · rw [window, max_eq_right (by linarith [mem_Iic.mp hr] : r-h ≤ 0)]
    · rw [window, max_eq_right (by linarith : t-h ≤ 0)]
  · have hd := weighted_moving hg ((hasDerivAt_id' t).sub_const h) hh (Or.inr rfl)
    rw [max_eq_left (by linarith : 0 ≤ t-h)]
    refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [window, max_eq_left (by linarith : 0 ≤ r-h)]

#print axioms window_left
end KineticRiesz.Pro.MainC
