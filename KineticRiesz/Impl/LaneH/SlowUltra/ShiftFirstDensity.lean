module
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftedLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff BoundedContinuousFunction
variable {d : ℕ}

theorem shift_density_ball_ae {b : Phase d → ℝ} (hbm : Measurable b)
    {r : ℝ} (hB : ∀ u : Phase d, ‖u‖ > r → b u = 0) :
    ∀ᵐ u ∂densMeas b, ‖u‖ ≤ r := by
  rw [densMeas,ae_withDensity_iff hbm.ennreal_ofReal]
  exact ae_of_all _ (fun u hu => le_of_not_gt fun hh => hu (by rw [hB u hh,ENNReal.ofReal_zero]))

theorem mollifiedMarginal_zero_outside {Q : Measure (Phase d)} {K : Set (Phase d)}
    (hQ : ∀ᵐ z ∂Q, z ∈ K) {b : Phase d → ℝ} {r : ℝ}
    (hB : ∀ u : Phase d, ‖u‖ > r → b u = 0) {x : Phase d} (hx : x ∉ shiftEnvelope K r) :
    mollifiedMarginal Q b x = 0 := by
  unfold mollifiedMarginal
  rw [integral_congr_ae (f:=fun y => b (x-y)) (g:=fun _ => 0) ?_,integral_zero]
  filter_upwards [hQ] with y hy
  apply hB
  by_contra h
  apply hx
  simpa only [add_sub_cancel] using shiftEnvelope_mem_of_add hy (le_of_not_gt h)

theorem mollifiedMarginal_ref_upper {Q : Measure (Phase d)} [IsProbabilityMeasure Q]
    {K : Set (Phase d)} (hK : MeasurableSet K) (hQ : ∀ᵐ z ∂Q, z ∈ K)
    {f b : Phase d → ℝ} (hfp : ∀ z, 0 ≤ f z) (hfm : Measurable f)
    (hb : IsProbDensity b) (hbc : Continuous b) {M : ℝ} (hM : ∀ u, ‖b u‖ ≤ M)
    {r A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : ∀ u : Phase d, ‖u‖ > r → b u = 0)
    (hdom : Q ≤ ENNReal.ofReal A • densMeas f)
    (hF : ∀ y ∈ K, ∀ u : Phase d, ‖u‖ ≤ r → f y ≤ C*f (y+u)) :
    ∀ x, mollifiedMarginal Q b x ≤ A*C*f x := by
  intro x
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  let w := fun y => ENNReal.ofReal (b (x-y))
  have hwm : Measurable w := (hbc.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hqi : Integrable (fun y => b (x-y)) Q :=
    Integrable.of_bound (hbc.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable M
      (ae_of_all _ fun y => hM (x-y))
  have hμ : Q ≤ ENNReal.ofReal A • (densMeas f).restrict K := by
    have h := Measure.restrict_mono (le_rfl (a := K)) hdom
    rw [Measure.restrict_eq_self_of_ae_mem hQ,Measure.restrict_smul] at h
    exact h
  have hbs : MeasurePreserving (fun y : Phase d => x-y) volume volume := by
    have h := (measurePreserving_add_right volume x).comp (Measure.measurePreserving_neg volume)
    convert h using 1
    funext y
    simp [sub_eq_add_neg,add_comm]
  have hI : (∫⁻ y, w y) = 1 := by
    have hm := lintegral_map (μ := (volume : Measure (Phase d))) hbc.measurable.ennreal_ofReal hbs.measurable
    rw [hbs.map_eq,← ofReal_integral_eq_lintegral_ofReal hb.2.1 (ae_of_all _ hb.1),hb.2.2,ENNReal.ofReal_one] at hm
    exact hm.symm
  have hE : ENNReal.ofReal (mollifiedMarginal Q b x) ≤ ENNReal.ofReal (A*C*f x) := by
    rw [mollifiedMarginal,ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun _ => hb.1 _)]
    refine (lintegral_mono' hμ le_rfl).trans ?_
    rw [lintegral_smul_measure,smul_eq_mul,densMeas,restrict_withDensity hK,
      lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hwm]
    have he : (∫⁻ y in K, ENNReal.ofReal (f y)*w y) ≤ ENNReal.ofReal (C*f x) := by
      calc
        _ ≤ ∫⁻ y in K, ENNReal.ofReal (C*f x)*w y := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hK] with y hy
          by_cases hh : ‖x-y‖ ≤ r
          · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
              simpa only [add_sub_cancel] using hF y hy (x-y) hh)) le_rfl
          · simp only [w,hB (x-y) (lt_of_not_ge hh),ENNReal.ofReal_zero,mul_zero,le_rfl]
        _ ≤ ∫⁻ y, ENNReal.ofReal (C*f x)*w y := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal (C*f x) := by rw [lintegral_const_mul _ hwm,hI,mul_one]
    rw [mul_assoc,ENNReal.ofReal_mul hA]
    exact mul_le_mul_right he _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hC) (hfp _))).1 hE

theorem condensed_first_support {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) :
    ∀ᵐ z ∂A.conditionedFirstLimit, z ∈ A.K := by
  have := A.hπ
  have hB : IsProbabilityMeasure fairBool :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hM := measurable_densMeas_family (g := gBr hd A.sol A.h) (measurable_g_joint hd A.hpos.le A.hsolM)
  unfold CompactStage.conditionedFirstLimit
  apply ae_iff.2
  change ((A.π.prod fairBool).bind (fun w => densMeas (gBr hd A.sol A.h w))) A.Kᶜ = 0
  rw [Measure.bind_apply A.hK.isClosed.measurableSet.compl hM.aemeasurable]
  rw [← lintegral_zero (μ := A.π.prod fairBool)]
  apply lintegral_congr_ae
  apply ae_prodBool
  filter_upwards [A.hKs] with w hw b
  have hsupp : tsupport (gBr hd A.sol A.h (w,b)) ⊆ A.K := by
    cases b
    · exact hw.1
    · exact hw.2
  rw [densMeas,withDensity_apply _ A.hK.isClosed.measurableSet.compl]
  rw [← lintegral_zero (μ := (volume : Measure (Phase d)).restrict A.Kᶜ)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem A.hK.isClosed.measurableSet.compl] with x hx
  have he : gBr hd A.sol A.h (w,b) x = 0 := by
    by_contra h
    exact hx (hsupp (subset_tsupport _ h))
  simp only [he,ENNReal.ofReal_zero]

end KineticRiesz.Impl.LaneH.SlowUltra
