module
public import KineticRiesz.Impl.LaneH.SlowUltra.PositiveControlledSetup
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.ScaledRaw
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactBranchTime
public import KineticRiesz.LaneG.FailureAssemblyLaw

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology InformationTheory KineticRiesz KineticRiesz.LaneH
open KineticRiesz.LaneG.Scaling KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal ContDiff
variable {d N : ℕ}

theorem phase_push_prob_positive (D : Phase d ≃L[ℝ] Phase d) {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfm : Measurable f) (hfp : ∀ z, 0 < f z) :
    IsProbDensity (pushDens D f) ∧ ∀ z, 0 < pushDens D f z := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have hp (z : Phase d) : 0 < pushDens D f z := by
    unfold pushDens
    exact mul_pos (abs_pos.mpr (inv_ne_zero (det_ne_zero_of_equiv D))) (hfp _)
  have hQ := LaneE.densMeas_isProbabilityMeasure hf
  have hM : Measurable (pushDens D f) := measurable_const.mul (hfm.comp D.symm.continuous.measurable)
  have hPM : IsProbabilityMeasure (densMeas (pushDens D f)) := by
    change IsProbabilityMeasure (KineticRiesz.LaneG.densLaw (pushDens D f))
    rw [densLaw_pushDens D hfm]
    exact (Measure.isProbabilityMeasure_map_iff D.continuous.aemeasurable).2 hQ
  have hOne : (∫⁻ z, ENNReal.ofReal (pushDens D f z)) = 1 := by
    have h : densMeas (pushDens D f) univ = 1 := measure_univ
    rwa [densMeas,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  refine ⟨⟨fun z => (hp z).le,?_,?_⟩,hp⟩
  · exact (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable
      (ae_of_all _ fun z => (hp z).le)).1 (hOne.trans_ne ENNReal.one_ne_top)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (hp z).le) hM.aestronglyMeasurable,hOne]
    exact ENNReal.toReal_one

theorem phase_push_schwartz (D : Phase d ≃L[ℝ] Phase d) {f : Phase d → ℝ}
    (h : ∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f) :
    ∃ F : SchwartzMap (Phase d) ℝ, ⇑F = pushDens D f := by
  obtain ⟨F,hF⟩ := h
  let c := |(LinearMap.det ((D : Phase d →L[ℝ] Phase d) : Phase d →ₗ[ℝ] Phase d))⁻¹|
  refine ⟨c • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ D.symm F,?_⟩
  funext z
  change c * F (D.symm z) = c * f (D.symm z)
  rw [← hF]

theorem unique_of_schwartz_sol {s b : ℝ} (hs : 0 < s) (hsd : s < d)
    (hb : 0 ≤ b) {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hS : ∃ F : SchwartzMap (Phase d) ℝ, ⇑F = f)
    {F : ℝ → Phase d → ℝ} (hF : IsSmoothRieszSol s 1 f 0 b F) :
    IsUniqueSmoothSol s f 0 b F := by
  refine ⟨hF,fun F' hF' => ?_⟩
  exact ((KineticRiesz.Impl.LaneA.lem_local s (Or.inl ⟨hs,hsd⟩) f hf (Or.inr hS)).1 1).2
    0 b le_rfl hb F' F hF' hF

theorem scale_volume_cap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {P : Measure (Config d N)} {C : ℝ} (hC : 0 < C) (hP : P ≤ ENNReal.ofReal C • volume) :
    ∃ B : ℝ, 0 < B ∧ P.map (scaleMap a b) ≤ ENNReal.ofReal B • volume := by
  have : (volume : Measure (Phase d)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  have : (volume : Measure (Config d N)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin N => (volume : Measure (Phase d)))).IsAddHaarMeasure
    exact Measure.pi.isAddHaarMeasure _
  let L := configScale d N ha hb
  let j := |(LinearMap.det ((L : Config d N →L[ℝ] Config d N) : Config d N →ₗ[ℝ] Config d N))⁻¹|
  have hj : 0 < j := abs_pos.mpr (inv_ne_zero (det_ne_zero_of_equiv L))
  have he : (volume : Measure (Config d N)).map L = ENNReal.ofReal j • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Config d N))) (det_ne_zero_of_equiv L)
  refine ⟨C*j,mul_pos hC hj,?_⟩
  have h := Measure.map_mono hP L.continuous.measurable
  rw [Measure.map_smul _ L.continuous.aemeasurable,he,smul_smul,← ENNReal.ofReal_mul hC.le] at h
  exact h

theorem unit_time_observable_map {s T a : ℝ} (hs : 0 < s) (hT : 0 < T)
    (ha : 0 < a) (hr : T^2*a^(s+2) = 1)
    {φ : Pos d → ℝ} (hφ : Continuous φ) (i : Fin N)
    (P : Measure (Config d N)) (hNC : ∀ᵐ Z ∂P, NoCollision Z) :
    let φ' : Pos d → ℝ := fun x => φ (a⁻¹ • x)
    (∫ Z, c9Test s φ' i Z ∂P.map (scaleMap a (a*T))) =
      ∫ Z, φ ((particlePath (odeField s 1) T Z ⟨T,hT.le,le_rfl⟩) i).1 ∂P := by
  intro φ'
  have hm : Measurable (c9Test s φ' i) :=
    measurable_c9Test hs.le (hφ.comp (continuous_const_smul _)) i
  rw [integral_map (measurable_scaleMap _ _).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hNC] with Z hz
  have hNZ : NoCollision (scaleMap a (a*T) Z) := by
    intro i j hij hEq
    exact hz i j hij (by simpa only [scaleMap,smul_right_inj ha.ne'] using hEq)
  rw [c9Test_eq _ _ hNZ]
  change φ' (phaseAtOne s (scaleMap a (a*T) Z) i).1 = _
  rw [unit_time_particle hs hT ha hr hz]
  change φ (a⁻¹ • (a • _)) = _
  rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

end KineticRiesz.Impl.LaneH.SlowUltra
