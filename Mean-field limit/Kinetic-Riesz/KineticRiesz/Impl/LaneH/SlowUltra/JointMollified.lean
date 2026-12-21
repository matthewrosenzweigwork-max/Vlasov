module
public import KineticRiesz.Impl.LaneH.SlowUltra.ShiftFirstDensity
public import KineticRiesz.Impl.LaneH.SlowUltra.JointRaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory ProbabilityTheory KineticRiesz
open KineticRiesz.Impl.LaneH KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal NNReal ContDiff
variable {d : ℕ}

theorem CompactStage.shifted_first_dom {hd : 2 ≤ d} {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hε1 : ε ≤ 1)
    (hMain : ThmMainAt d) (hs : 0 < s) (hr : EqRange d s)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀)
    (hf : IsProbDensity f) (hfm : Measurable f)
    {b : Phase d → ℝ} (hb : IsProbDensity b) (hbc : Continuous b) {M : ℝ} (hM : ∀ u, ‖b u‖ ≤ M)
    {D : ℝ≥0} (hD : LipschitzWith D b)
    {r m η : ℝ} (hm : 0 < m) (hη : 0 ≤ η) (hηε : η ≤ ε)
    (hB : ∀ u : Phase d, ‖u‖ > r → b u = 0)
    (hF : ∀ y ∈ A.K, ∀ u : Phase d, ‖u‖ ≤ r → f y ≤ (1+η)*f (y+u))
    (hK : ∀ z ∈ shiftEnvelope A.K r, m ≤ f z) :
    ∀ᶠ N in atTop, ∀ hN : 0 < N,
      (sharedShiftLaw (A.particleJointLaw N) (densMeas b)).map (Function.eval ⟨0,hN⟩) ≤
        ENNReal.ofReal (1+4*ε) • densMeas f := by
  have hsd : s < d := by linarith [eqRange_subcritical hr]
  have hε : 0 < ε := A.hpos.trans A.hsmall
  obtain ⟨hQP,hPP,hWeak⟩ := A.conditionedFirst_tendsto hMain hs hr hG hGK hGP hf
  have hKc := shiftEnvelope_compact A.hK r
  have hQbound : ∀ x, mollifiedMarginal A.conditionedFirstLimit b x ≤ (1+ε)*(1+η)*f x :=
    mollifiedMarginal_ref_upper A.hK.isClosed.measurableSet (condensed_first_support A) hf.1 hfm
      hb hbc hM (by linarith) (by linarith) hB (A.conditionedFirstLimit_le hfm) hF
  have hUniform := mollifiedMarginal_uniform A.conditionedFirstLaw A.conditionedFirstLimit hWeak b hD hM hKc
  have hE := (Metric.tendstoUniformlyOn_iff.1 hUniform) (m*ε) (mul_pos hm hε)
  have hSur := A.jointEvent_probability_tendsto hMain hs hr hG hGK hGP
  have hBprob := LaneE.densMeas_isProbabilityMeasure hb
  filter_upwards [hE,hSur.eventually (eventually_gt_nhds (by norm_num : (0:ℝ≥0∞) < 1))]
    with N hU hP hN
  have hRawP := (A.jointLaw_prob_sym hs hsd hG hGP hf N hP.ne').1
  let e : Config d N → Phase d := Function.eval (⟨0,hN⟩ : Fin N)
  have hem : Measurable e := measurable_pi_apply _
  have he : A.conditionedFirstLaw N = (A.particleJointLaw N).map e := by
    simp only [CompactStage.conditionedFirstLaw,dite_eq_left hN,ite_eq_right hP.ne',e]
  have hSupp : ∀ᵐ z ∂A.conditionedFirstLaw N, z ∈ A.K := by
    rw [he,ae_map_iff hem.aemeasurable]
    · exact (A.jointLaw_endpoint_support hs hsd N).mono (fun _ hz => hz _)
    · exact A.hK.isClosed.measurableSet
  rw [sharedShiftLaw_eval,← he,mollifiedMarginal_eq_withDensity _ b hbc hb.1 hM hb]
  unfold densMeas
  rw [← withDensity_smul _ hfm.ennreal_ofReal]
  apply withDensity_mono (ae_of_all _ fun x => ?_)
  change ENNReal.ofReal (mollifiedMarginal (A.conditionedFirstLaw N) b x) ≤
    ENNReal.ofReal (1+4*ε) * ENNReal.ofReal (f x)
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1+4*ε)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hx : x ∈ shiftEnvelope A.K r
  · have hu := hU x hx
    simp only [Real.dist_eq] at hu
    have hbound := hQbound x
    have hfX := hK x hx
    have hηmul := mul_le_mul_of_nonneg_left hηε hε.le
    have hεmul := mul_le_mul_of_nonneg_right hε1 hε.le
    have hA : (1+ε)*(1+η) ≤ 1+3*ε := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hA (hf.1 x)
    have hEm := mul_le_mul_of_nonneg_left hfX hε.le
    have hadd := abs_lt.mp hu
    nlinarith
  · rw [mollifiedMarginal_zero_outside hSupp hB hx]
    exact mul_nonneg (by linarith) (hf.1 x)

end KineticRiesz.Impl.LaneH.SlowUltra
