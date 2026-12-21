module
public import KineticRiesz.Pro.ClassRound
public import KineticRiesz.Impl.LaneG.FailureParamSmooth

/-! Regularity of the density after convolution with the smooth
compactly supported noise and a linear isometry. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

variable {E Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem smooth_translate {U : Y → E} (hU : Measurable U) {R : ℝ} (hu : ∀ᵐ x ∂μ, ‖U x‖ ≤ R)
    {g : E → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ g x) {Φ Ψ : E → E} (hΦ : MeasurePreserving Φ volume volume)
    (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hleft : Function.LeftInverse Ψ Φ)
    (hiso : ∀ v, ‖Ψ v‖ = ‖v‖) :
    ∃ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ z, 0 ≤ f z) ∧ (μ.prod (volume.withDensity fun z => ENNReal.ofReal (g z))).map
        (fun p => Φ (U p.1 + p.2)) = volume.withDensity (fun z => ENNReal.ofReal (f z)) := by
  have hgm : Measurable g := hg.continuous.measurable
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have : IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (g z)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
    exact ENNReal.ofReal_lt_top
  let f := fun z => ∫ y, g (Ψ z - U y) ∂μ
  have hb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
    intro j
    obtain ⟨C,_,hC⟩ := hgc.exists_bound_iteratedFDeriv hg j
    exact ⟨C,hC j le_rfl⟩
  obtain ⟨M,hM⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hint (z) : Integrable (fun y => g (Ψ z - U y)) μ := by
    refine Integrable.mono' (integrable_const M)
      (hgm.comp (measurable_const.sub hU)).aestronglyMeasurable (ae_of_all _ fun _ => hM _)
  refine ⟨f,?_,?_,fun z => integral_nonneg fun _ => hn _,?_⟩
  · rw [contDiff_infty]
    intro j
    have h := KineticRiesz.Impl.LaneG.ParamSmooth.contDiff_integral_smul_sub
      (integrable_const (μ := μ) (1:ℝ)) hU.aestronglyMeasurable j hg hb
    simpa only [Function.comp_def, one_smul] using h.comp (hΨ.of_le (by simp))
  · obtain ⟨r,hr⟩ := hgc.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (K := closedBall (0:E) (r+R))
      (isCompact_closedBall _ _) fun z hz => ?_
    simp only [mem_closedBall,dist_zero_right,not_le] at hz
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu] with y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hy'
    have h := hr hy'
    rw [mem_closedBall,dist_zero_right] at h
    linarith [norm_sub_norm_le (Ψ z) (U y),hiso z]
  · have hm : Measurable (fun p : Y × E => Φ (U p.1 + p.2)) :=
      hΦ.measurable.comp ((hU.comp measurable_fst).add measurable_snd)
    ext B hB
    rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), withDensity_apply _ hB]
    have he (z) : ENNReal.ofReal (f z) = ∫⁻ y, ENNReal.ofReal (g (Ψ z - U y)) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hint z) (ae_of_all _ fun _ => hn _)
    simp_rw [he]
    rw [lintegral_lintegral_swap (by
      exact (hgm.comp ((hΨ.continuous.measurable.comp measurable_fst).sub (hU.comp measurable_snd))).ennreal_ofReal.aemeasurable)]
    refine lintegral_congr fun y => ?_
    have hmp : MeasurePreserving (fun z => Φ (U y + z)) volume volume :=
      hΦ.comp (measurePreserving_add_left volume (U y))
    let A := (fun z => Φ (U y + z)) ⁻¹' B
    change (volume.withDensity (fun z => ENNReal.ofReal (g z))) A = _
    rw [withDensity_apply _ (show MeasurableSet A from hmp.measurable hB),
      ← (hmp.restrict_preimage hB).lintegral_comp (show Measurable
        (fun z => ENNReal.ofReal (g (Ψ z - U y))) from
          (hgm.comp (hΨ.continuous.measurable.sub measurable_const)).ennreal_ofReal)]
    apply lintegral_congr
    intro z
    simp [hleft _]

end KineticRiesz.Pro.Class
