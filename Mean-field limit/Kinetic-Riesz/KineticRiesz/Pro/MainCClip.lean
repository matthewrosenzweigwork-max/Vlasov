module
public import KineticRiesz.Pro.MainCLip
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Explicit smooth truncations of the time primitives, lines 3058–3070. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def clipSlope (l x : ℝ) : ℝ := bump (x / l)

noncomputable def clip (l x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, clipSlope l y

theorem slope_mem (l x : ℝ) : clipSlope l x ∈ Icc (0 : ℝ) 1 :=
  ⟨bump.nonneg, bump.le_one⟩

theorem slope_one {l x : ℝ} (hl : 0 < l) (hx : |x| ≤ l) : clipSlope l x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hl]
  exact (div_le_one hl).mpr hx

theorem slope_zero {l x : ℝ} (hl : 0 < l) (hx : 2 * l ≤ |x|) : clipSlope l x = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hl]
  exact (le_div_iff₀ hl).mpr hx

theorem slope_continuous (l : ℝ) : Continuous (clipSlope l) :=
  bump.continuous.comp (continuous_id.div_const l)

theorem clip_deriv (l x : ℝ) : HasDerivAt (clip l) (clipSlope l x) x :=
  intervalIntegral.integral_hasDerivAt_right ((slope_continuous l).intervalIntegrable 0 x)
    (slope_continuous l).aestronglyMeasurable.stronglyMeasurableAtFilter
    (slope_continuous l).continuousAt

theorem clip_lipschitz (l : ℝ) : LipschitzWith 1 (clip l) := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (clip_deriv l x).differentiableAt) fun x => ?_
  rw [(clip_deriv l x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg (slope_mem l x).1, NNReal.coe_one]
  exact (slope_mem l x).2

theorem clip_le_abs (l x : ℝ) : |clip l x| ≤ |x| := by
  have h0 : clip l 0 = 0 := by simp [clip]
  simpa [Real.dist_eq, h0] using (clip_lipschitz l).dist_le_mul x 0

theorem clip_le {l : ℝ} (hl : 0 < l) (x : ℝ) : |clip l x| ≤ 2 * l := by
  by_cases h : |x| ≤ 2 * l
  · exact (clip_le_abs l x).trans h
  have he (y : ℝ) (hy : |y| = 2 * l) (ha : ∀ z ∈ uIcc y x, 2 * l ≤ |z|) :
      |clip l x| ≤ 2 * l := by
    have hz : ∫ z in y..x, clipSlope l z = 0 := by
      rw [intervalIntegral.integral_congr
        (show EqOn (clipSlope l) (fun _ => 0) (uIcc y x) from fun z hz => slope_zero hl (ha z hz))]
      simp
    have eq := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((slope_continuous l).intervalIntegrable 0 y)
      ((slope_continuous l).intervalIntegrable y x)
    rw [hz, add_zero] at eq
    change clip l y = clip l x at eq
    rw [← eq]
    exact (clip_le_abs l y).trans hy.le
  rcases lt_abs.mp (lt_of_not_ge h) with hi|hi
  · refine he (2 * l) (abs_of_pos (by positivity)) ?_
    rw [uIcc_of_le hi.le]
    exact fun z hz => hz.1.trans (le_abs_self z)
  · have hx : x ≤ -(2 * l) := by linarith
    refine he (-(2 * l)) (by rw [abs_neg, abs_of_pos (by positivity)]) ?_
    rw [uIcc_of_ge hx]
    intro z hz
    exact le_trans (by linarith [hz.2] : 2 * l ≤ -z) (neg_le_abs z)

theorem clip_identity {l x : ℝ} (hl : 0 < l) (hx : |x| ≤ l) : clip l x = x := by
  have h : EqOn (clipSlope l) (fun _ => 1) (uIcc 0 x) := by
    intro z hz
    apply slope_one hl
    exact abs_le.mpr ((uIcc_subset_Icc ⟨neg_nonpos.mpr hl.le, hl.le⟩ (abs_le.mp hx)) hz)
  rw [clip, intervalIntegral.integral_congr h]
  simp

#print axioms clip_deriv
#print axioms clip_le
end KineticRiesz.Pro.MainC
