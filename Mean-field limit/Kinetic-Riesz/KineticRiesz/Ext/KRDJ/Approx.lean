module
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology ContinuousLinearMap
open scoped Convolution ContDiff
namespace KineticRiesz.Pro.DJ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem smooth_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {g : E → Y} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ContDiffBump (0:E)) (x : E),
      ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  refine ⟨3*C, mul_nonneg (by norm_num) ((norm_nonneg _).trans (hC 0)), fun φ x => ?_⟩
  have h := φ.dist_normed_convolution_le (μ := volume) (ε := C+C) (x₀ := x)
    hg.aestronglyMeasurable (fun y _ => (dist_le_norm_add_norm _ _).trans
      (add_le_add (hC _) (hC _)))
  rw [dist_eq_norm] at h
  linarith [norm_sub_norm_le ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x) (g x), hC x]

theorem approximate_test {g : E → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    {U : Set E} (hu : IsOpen U) (hs : tsupport g ⊆ U) :
    ∃ (v : ℕ → E → ℝ) (L : Set E) (C D : ℝ), IsCompact L ∧ L ⊆ U ∧
      0 ≤ C ∧ 0 ≤ D ∧ (∀ k, ContDiff ℝ ∞ (v k)) ∧ (∀ k, tsupport (v k) ⊆ L) ∧
      (∀ k x, ‖v k x‖ ≤ C) ∧ (∀ k x, ‖fderiv ℝ (v k) x‖ ≤ D) ∧
      (∀ x, Tendsto (fun k => v k x) atTop (𝓝 (g x))) ∧
      (∀ x, Tendsto (fun k => fderiv ℝ (v k) x) atTop (𝓝 (fderiv ℝ g x))) := by
  obtain ⟨r,hr,hrU⟩ := hc.isCompact.exists_cthickening_subset_open hu hs
  let φ (k : ℕ) : ContDiffBump (0:E) :=
    ⟨(r * (1/((k:ℝ)+1)))/2,r * (1/((k:ℝ)+1)),by positivity,
      by have h : 0 < r * (1/((k:ℝ)+1)) := by positivity
         linarith⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    simpa [φ] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r)
  let v (k : ℕ) := (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hd (k : ℕ) : fderiv ℝ (v k) =
      (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ g) := by
    ext1 x
    exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      ((φ k).integrable_normed (μ := volume)).locallyIntegrable hg x).fderiv
  have hdg := hg.continuous_fderiv one_ne_zero
  obtain ⟨C,hC,hb⟩ := smooth_bound hg.continuous hc
  obtain ⟨D,hD,he⟩ := smooth_bound hdg (hc.fderiv ℝ)
  refine ⟨v,cthickening r (tsupport g),C,D,hc.isCompact.cthickening,hrU,hC,hD,
    fun k => ?_,fun k => ?_,fun k x => hb (φ k) x,fun k x => ?_,?_,?_⟩
  · exact (φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n:=⊤)) hg.continuous.locallyIntegrable
  · apply closure_minimal _ isClosed_cthickening
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset (lsmul ℝ ℝ)
      (f := (φ k).normed volume) (g := g) (μ := volume) hx
    rw [(φ k).support_normed_eq,mem_ball,dist_zero_right] at hy
    apply mem_cthickening_of_dist_le _ z _ _ (subset_tsupport _ hz)
    rw [dist_eq_norm,add_sub_cancel_right]
    exact hy.le.trans (mul_le_of_le_one_right hr.le (one_div_le_one_div_of_le
      zero_lt_one (by simp) |>.trans (by norm_num)))
  · rw [hd]; exact he _ x
  · exact ContDiffBump.convolution_tendsto_right_of_continuous hφ hg.continuous
  · simp_rw [hd]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hφ hdg
#print axioms approximate_test
end KineticRiesz.Pro.DJ
