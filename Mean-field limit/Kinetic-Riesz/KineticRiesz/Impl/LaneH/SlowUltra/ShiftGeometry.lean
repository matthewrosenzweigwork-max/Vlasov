module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactReference
public import KineticRiesz.Impl.LaneH.SlowUltra.MollifiedMarginal

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneG
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

def shiftEnvelope (K : Set (Phase d)) (r : ℝ) : Set (Phase d) :=
  (fun p : Phase d × Phase d => p.1+p.2) '' (K ×ˢ Metric.closedBall 0 r)

theorem shiftEnvelope_compact {K : Set (Phase d)} (hK : IsCompact K) (r : ℝ) :
    IsCompact (shiftEnvelope K r) :=
  (hK.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)

theorem shiftEnvelope_mem_of_add {K : Set (Phase d)} {r : ℝ} {y u : Phase d}
    (hy : y ∈ K) (hu : ‖u‖ ≤ r) : y+u ∈ shiftEnvelope K r :=
  ⟨(y,u),⟨hy,Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hu)⟩,rfl⟩

theorem shift_geometry {f : Phase d → ℝ} (hfc : Continuous f) (hfK : HasCompactSupport f)
    {K : Set (Phase d)} (hK : IsCompact K) (hfp : ∀ z ∈ K, 0 < f z)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    ∃ r m : ℝ, 0 < r ∧ r ≤ L ∧ 0 < m ∧
      (∀ z ∈ shiftEnvelope K r, m ≤ f z) ∧
      (∀ y ∈ K, ∀ u : Phase d, ‖u‖ ≤ r → f y ≤ (1+η)*f (y+u)) := by
  have hmin : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z ∈ K, m₀ ≤ f z := by
    rcases K.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1,one_pos,by simp [h0]⟩
    · obtain ⟨z,hz,h⟩ := hK.exists_isMinOn h0 hfc.continuousOn
      exact ⟨f z,hfp z hz,fun y hy => h hy⟩
  obtain ⟨m₀,hm₀,hmK⟩ := hmin
  let m := m₀/2
  have hm : 0 < m := by dsimp [m]; positivity
  let δ := min m (η*m)
  have hδ : 0 < δ := lt_min hm (mul_pos hη hm)
  have huC : UniformContinuous f := hfK.uniformContinuous_of_continuous hfc
  obtain ⟨ρ,hρ,hρC⟩ := Metric.uniformContinuous_iff.1 huC δ hδ
  let r := min L (ρ/2)
  have hR : 0 < r := lt_min hL (by positivity)
  have hBounds (y : Phase d) (hy : y ∈ K) (u : Phase d) (hu : ‖u‖ ≤ r) :
      m ≤ f (y+u) ∧ f y ≤ (1+η)*f (y+u) := by
    have hrρ : ‖u‖ < ρ := (hu.trans (min_le_right _ _)).trans_lt (by linarith)
    have hd : dist y (y+u) < ρ := by rw [dist_comm,dist_eq_norm,add_sub_cancel_left]; exact hrρ
    have ht := hρC hd
    rw [Real.dist_eq] at ht
    have h := (abs_lt.mp ht).2
    have h1 : m ≤ f (y+u) := by
      have := hmK y hy
      have hdM : δ ≤ m := min_le_left _ _
      dsimp [m] at *
      linarith
    have h2 : δ ≤ η*f (y+u) := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left h1 hη.le)
    exact ⟨h1,by rw [add_mul,one_mul]; linarith⟩
  refine ⟨r,m,hR,min_le_left _ _,hm,?_,fun y hy u hu => (hBounds y hy u hu).2⟩
  rintro z ⟨⟨y,u⟩,⟨hy,hu⟩,rfl⟩
  exact (hBounds y hy u (by simpa only [Metric.mem_closedBall,dist_zero_right] using hu)).1

theorem shift_density_exists {r : ℝ} (hr : 0 < r) :
    ∃ b : Phase d → ℝ, IsCcProbDensity b ∧
      (∀ u : Phase d, ‖u‖ > r → b u = 0) ∧
      ∃ (M : ℝ) (D : ℝ≥0), (∀ u, ‖b u‖ ≤ M) ∧ LipschitzWith D b := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let β : ContDiffBump (0 : Phase d) := ⟨r/2,r,by positivity,by linarith⟩
  let J := ∫ u, β u
  have hβp : β 0 = 1 := ContDiffBump.one_of_mem_closedBall β (Metric.mem_closedBall.mpr
      (by rw [dist_self]; exact β.rIn_pos.le))
  have hβi : Integrable (β : Phase d → ℝ) := β.continuous.integrable_of_hasCompactSupport β.hasCompactSupport
  have hJ : 0 < J := integral_pos_of_integrable_nonneg_nonzero β.continuous hβi
    (fun z => ContDiffBump.nonneg' _ _) (by rw [hβp]; norm_num)
  let b := fun u => β u/J
  have hbc : ContDiff ℝ ∞ b := β.contDiff.div_const _
  have hbk : HasCompactSupport b := by
    refine β.hasCompactSupport.mono ?_
    intro u hu
    change β u ≠ 0
    intro h
    exact hu (by change β u/J = 0; rw [h,zero_div])
  have hbp : ∀ u, 0 ≤ b u := fun _ => div_nonneg (ContDiffBump.nonneg' _ _) hJ.le
  have hbi : (∫ u,b u) = 1 := by
    rw [show (fun u => b u) = (fun u => β u/J) from rfl,integral_div,div_self hJ.ne']
  have hGone (u : Phase d) (hu : ‖u‖ > r) : b u = 0 := by
    have he : β u = 0 := ContDiffBump.zero_of_le_dist (x := u) β
      ((by simpa only [dist_zero_right] using hu.le) : β.rOut ≤ dist u 0)
    rw [show b u = β u/J from rfl,he,zero_div]
  obtain ⟨M,hM⟩ := hbk.exists_bound_of_continuous hbc.continuous
  obtain ⟨D,hD⟩ := hbc.lipschitzWith_of_hasCompactSupport hbk (by simp)
  exact ⟨b,⟨hbc,hbk,hbp,hbi⟩,hGone,M,D,hM,hD⟩

end KineticRiesz.Impl.LaneH.SlowUltra
