module
public import KineticRiesz.Impl.LaneH.SlowUltra.EndpointMap
public import KineticRiesz.Impl.LaneH.SlowUltra.MixProduct
public import KineticRiesz.Impl.LaneA.LocalUniqRev
public import KineticRiesz.LaneG.FailureAssemblyCondB

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter KineticRiesz KineticRiesz.LaneG
open KineticRiesz.LaneA.LocalUniq KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal
variable {d N : ℕ}

/-- Density transported by a measure-preserving measurable equivalence. -/
theorem map_withDensity_equiv {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E : X ≃ᵐ X) (hE : MeasurePreserving E μ μ) {r : X → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity r).map E = μ.withDensity (r ∘ E.symm) := by
  ext1 A hA
  rw [Measure.map_apply E.measurable hA,withDensity_apply _ (E.measurable hA),withDensity_apply _ hA]
  simpa only [Function.comp_apply,E.symm_apply_apply] using
    (hE.setLIntegral_comp_preimage hA (hr.comp E.symm.measurable))

theorem endFlow_eq_exactFlowAt {s : ℝ} (hs : 0 ≤ s) {h t : ℝ} (hh : 0 ≤ h)
    (ht : t ∈ Icc (-h) h) (Z : Config d N) :
    endFlow d N s t Z = exactFlowAt (odeField s 1) (-h) h t Z := by
  by_cases hn : NoCollision Z
  · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hn
    have h := endFlow_of_global hs hw t 0
    rw [h0,add_zero] at h
    exact h.trans (exactFlowAt_eq hs hh h0 hw ht).symm
  · have hx : ¬ ∃ w, IsCFSolutionIcc (odeField s 1) (-h) h Z w := by
      rintro ⟨w,hw⟩
      apply hn
      rw [← hw.1]
      exact hw.2.1 0 ⟨neg_nonpos.mpr hh,hh⟩
    rw [endFlow_eq_self_of_collision hn,exactFlowAt,dite_eq_right hx]

theorem endFlow_eq_particlePath {s T : ℝ} (hs : 0 ≤ s) (t : Icc (0:ℝ) T)
    {Z : Config d N} (hZ : NoCollision Z) :
    endFlow d N s t Z = particlePath (odeField s 1) T Z t := by
  obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
  have h := endFlow_of_global hs hw t 0
  rw [h0,add_zero] at h
  have hW : IsCFSolution (odeField s 1) T Z w :=
    ⟨h0, fun r _ => (hw r).1,fun r _ => (hw r).2.hasDerivWithinAt⟩
  exact h.trans (particlePath_eq_of_survives ⟨_,hW,fun z hz => isCFSolution_eqOn_lam hs hW hz⟩ hW t).symm

theorem endFlow_lawAt {s T : ℝ} (hs : 0 ≤ s) (t : Icc (0:ℝ) T)
    {μ : Measure (Config d N)} (hμ : ∀ᵐ Z ∂μ, NoCollision Z) :
    μ.map (endFlow d N s t) = lawAt (odeField s 1) T μ t :=
  Measure.map_congr (hμ.mono fun _ hZ => endFlow_eq_particlePath hs t hZ)

theorem endFlow_reverse {s : ℝ} (hs : 0 ≤ s) {h : ℝ} (hh : 0 ≤ h)
    (Z : Config d N) : endFlow d N s (-h) Z = velRev (endFlow d N s h (velRev Z)) := by
  by_cases hZ : NoCollision Z
  · obtain ⟨w,h0,hw⟩ := exists_global_flow hs one_pos hZ
    have hW : IsCFSolutionIcc (odeField s 1) (-h) h Z w :=
      ⟨h0,fun r _ => (hw r).1,fun r _ => (hw r).2.hasDerivWithinAt⟩
    obtain ⟨_,hWR⟩ := isCFSolution_of_Icc (1/(N:ℝ)) (rieszForce s) hh hW
    have hNR := noCollision_velRev hZ
    let r : Icc (0:ℝ) h := ⟨h,hh,le_rfl⟩
    have hR := endFlow_eq_particlePath hs r hNR
    have hWR' : IsCFSolution (odeField s 1) h (velRev Z) (fun u => velRev (w (-u))) := hWR
    have he : particlePath (odeField s 1) h (velRev Z) r = velRev (w (-h)) :=
      particlePath_eq_of_survives ⟨_,hWR',fun z hz => isCFSolution_eqOn_lam hs hWR' hz⟩ hWR' r
    change endFlow d N s (-h) Z = velRev (endFlow d N s (r:ℝ) (velRev Z))
    rw [hR,he,velRev_velRev]
    have he := endFlow_of_global hs hw (-h) 0
    rwa [h0,add_zero] at he
  · have hn : ¬ NoCollision (velRev Z) := by
      intro hz
      exact hZ (velRev_velRev Z ▸ noCollision_velRev hz)
    rw [endFlow_eq_self_of_collision hZ,endFlow_eq_self_of_collision hn,velRev_velRev]

theorem densMeas_vflip {g : Phase d → ℝ} (hg : Measurable g) :
    (densMeas g).map vflip = densMeas (fun z => g (vflip z)) := by
  let E : Phase d ≃ᵐ Phase d := vflip.toHomeomorph.toMeasurableEquiv
  have hm : MeasurePreserving E volume volume := by
    change MeasurePreserving (vflip : Phase d → Phase d) volume volume
    exact (MeasurePreserving.id (volume : Measure (Pos d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Pos d)))
  unfold densMeas
  rw [show (vflip : Phase d → Phase d) = E from rfl,
    map_withDensity_equiv E hm hg.ennreal_ofReal]
  congr 1


theorem prodLaw_velRev {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g) :
    (prodLaw g N).map velRev = prodLaw (fun z => g (vflip z)) N := by
  have : IsProbabilityMeasure (densMeas g) := isProbabilityMeasure_densMeas hg
  have he : (velRev : Config d N → Config d N) = fun zs i => vflip (zs i) := rfl
  unfold prodLaw
  rw [he,Measure.pi_map_pi (fun _ => vflip.continuous.aemeasurable),densMeas_vflip hgm]

theorem endpoint_product_signed_law {s h : ℝ} (hs : 0 < s) (hsd : s < d) (hh : 0 ≤ h)
    {g : Phase d → ℝ} (hg : IsProbDensity g) (hgm : Measurable g) (hd : 1 ≤ d) :
    ((prodLaw g N).map (endFlow d N s (-h))) =
      (lawAt (odeField s 1) h (prodLaw (fun z => g (vflip z)) N) ⟨h,hh,le_rfl⟩).map velRev := by
  have hNC : ∀ᵐ Z ∂prodLaw g N, NoCollision Z := by
    rw [← densLaw_prodDens hg.1 hgm]
    exact ae_noCollision_densLaw hd (prodDens g N)
  have hNC' : ∀ᵐ Z ∂prodLaw (fun z => g (vflip z)) N, NoCollision Z := by
    rw [← prodLaw_velRev hg hgm, ae_map_iff continuous_velRev.measurable.aemeasurable]
    · exact hNC.mono fun Z hz => noCollision_velRev hz
    · exact (isOpen_noCollision d N).measurableSet
  rw [← endFlow_lawAt hs.le _ hNC',← prodLaw_velRev hg hgm,
    Measure.map_map (endFlow_measurable (Or.inl ⟨hs,hsd⟩) h) continuous_velRev.measurable,
    Measure.map_map continuous_velRev.measurable
      ((endFlow_measurable (Or.inl ⟨hs,hsd⟩) h).comp continuous_velRev.measurable)]
  exact congrArg (fun F => (prodLaw g N).map F) (funext (endFlow_reverse hs.le hh))

end KineticRiesz.Impl.LaneH.SlowUltra
