module
public import KineticRiesz.Pro.ClassSample
public import KineticRiesz.Pro.ClassRegular
public import KineticRiesz.Impl.LaneG.FailureParamSmooth

/-! Parametric smoothing along a finite input law, not necessarily a probability law.
This is the finite-measure generalization of the verified ClassSmooth argument and lets
the center thinning be done before convolution, without assuming a smooth or product input. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open KineticRiesz.Impl.LaneA.LemEst (phRot phRot_apply)
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.PrMany

variable {E Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

theorem smooth_translate_finite {U : Y → E} (hU : Measurable U) {R : ℝ} (hu : ∀ᵐ x ∂μ, ‖U x‖ ≤ R)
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


open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.Failure
attribute [local instance] phaseHaar configHaar

variable {d q n N : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t : ℝ} {side : Fin n → Fin q → ℕ}

def retentionFactor (μ : Phase d → ℝ) (u : ℝ) (z : Phase d) : ℝ :=
  if 0 < μ z then kept μ u z / μ z else 0

theorem measurable_retentionFactor (hb : BumpWith q hq c h μ) :
    Measurable (retentionFactor μ u) := by
  have hm : Measurable μ := (bump_contDiff hb (n := 0)).continuous.measurable
  exact ((kept_smooth hb u).continuous.measurable.div hm).ite (measurableSet_lt measurable_const hm)
    measurable_const

theorem retentionFactor_bounds (hb : BumpWith q hq c h μ) (hu : 0 < u) (z : Phase d) :
    0 ≤ retentionFactor μ u z ∧ retentionFactor μ u z ≤ 1 := by
  have hh := shave_bounds hu (bump_nonneg hb z)
  by_cases hz : 0 < μ z
  · rw [retentionFactor, ite_eq_left hz]
    exact ⟨div_nonneg hh.1 hz.le, (div_le_one hz).2 hh.2.1⟩
  · simp [retentionFactor, hz]

theorem retentionFactor_mul (hb : BumpWith q hq c h μ) (hu : 0 < u) (z : Phase d) :
    μ z * retentionFactor μ u z = kept μ u z := by
  by_cases hz : 0 < μ z
  · rw [retentionFactor, ite_eq_left hz, mul_div_cancel₀ _ hz.ne']
  · have hz' : μ z = 0 := le_antisymm (not_lt.mp hz) (bump_nonneg hb z)
    rw [retentionFactor, ite_eq_right hz, mul_zero, kept, hz', shave_zero hu hu.le]

/-- The many-representative law before the energy filter. Thinning may correlate the
representatives further; neither this definition nor the one-label lemma assumes independence. -/
def thinReps (μ : Phase d → ℝ) (u : ℝ) (R : Measure (Config d n)) : Measure (Config d n) :=
  R.withDensity fun Z => ENNReal.ofReal (∏ i, retentionFactor μ u (Z i))

theorem thinReps_le (hb : BumpWith q hq c h μ) (hu : 0 < u) (R : Measure (Config d n)) :
    thinReps μ u R ≤ R := by
  unfold thinReps
  calc
    _ ≤ R.withDensity (fun _ => 1) :=
      withDensity_mono (ae_of_all _ fun Z =>
        (ENNReal.ofReal_le_ofReal (Finset.prod_le_one₀ (fun i _ => (retentionFactor_bounds hb hu (Z i)).1)
          (fun i _ => (retentionFactor_bounds hb hu (Z i)).2))).trans_eq ENNReal.ofReal_one)
    _ = _ := withDensity_one

theorem map_density_pullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (R : Measure α) {F : α → β} (hm : Measurable F) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (R.withDensity (w ∘ F)).map F = (R.map F).withDensity w := by
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    Measure.restrict_map hm hA, lintegral_map hw hm]
  rfl

theorem withDensity_le_measure {α : Type*} [MeasurableSpace α] {R S : Measure α}
    (hR : R ≤ S) (w : α → ℝ≥0∞) :
    R.withDensity w ≤ S.withDensity w := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl hR) le_rfl

/-- Marginal domination is preserved under discarding every retention factor except the
chosen label. It yields the exact one-sided bound even with arbitrary input dependence. -/
theorem thinReps_map_le (hb : BumpWith q hq c h μ) (hu : 0 < u) {R : Measure (Config d n)}
    (i : Fin n) {C : ℝ≥0∞}
    (hR : R.map (fun Z => Z i) ≤ C • densMeas μ) :
    (thinReps μ u R).map (fun Z => Z i) ≤ C • densMeas (kept μ u) := by
  have hw := (measurable_retentionFactor (u := u) hb).ennreal_ofReal
  have hμ : Measurable μ := (bump_contDiff hb (n := 0)).continuous.measurable
  have hm : Measurable (fun Z : Config d n => Z i) := measurable_pi_apply i
  have hthin : thinReps μ u R ≤ R.withDensity
      (fun Z => ENNReal.ofReal (retentionFactor μ u (Z i))) := by
    unfold thinReps
    apply withDensity_mono
    refine ae_of_all _ fun Z => ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (retentionFactor_bounds hb hu _).1
      (Finset.prod_le_one₀ (fun j _ => (retentionFactor_bounds hb hu (Z j)).1)
        (fun j _ => (retentionFactor_bounds hb hu (Z j)).2))
  refine (Measure.map_mono hthin hm).trans ?_
  change (R.withDensity ((fun x => ENNReal.ofReal (retentionFactor μ u x)) ∘
    (fun Z : Config d n => Z i))).map (fun Z => Z i) ≤ _
  rw [map_density_pullback R hm hw]
  refine (withDensity_le_measure hR (fun z => ENNReal.ofReal (retentionFactor μ u z))).trans_eq ?_
  rw [withDensity_smul_measure, densMeas, ← withDensity_mul _ hμ.ennreal_ofReal hw]
  congr 2
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (bump_nonneg hb z), retentionFactor_mul hb hu]

theorem kept_shift_le (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (α : Fin q → ℝ) (z U : Phase d) (hU : |μ z - μ (z+U)| ≤ u/2) :
    kept μ u z ≤ μ (phaseRotation q hq α (z+U)) := by
  rw [bump_invariant hb]
  by_cases hz : μ z ≤ u
  · rw [kept, shave_zero hu hz]
    exact bump_nonneg hb _
  · exact (shave_on hu (lt_of_not_ge hz)).2.trans (by linarith [(abs_le.mp hU).2])

theorem one_sub_prod_le_sum {ι : Type*} (A : Finset ι) (w : ι → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) :
    1 - (∏ i ∈ A, w i) ≤ ∑ i ∈ A, (1 - w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i S hi IH =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hS : (∏ j ∈ S, w j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => h0 j) (fun j _ => h1 j)
    calc
      1 - w i * (∏ j ∈ S, w j) = (1 - w i) + w i * (1 - ∏ j ∈ S, w j) := by ring
      _ ≤ (1 - w i) + (1 - ∏ j ∈ S, w j) := by
        exact add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hS) (h1 i)) _
      _ ≤ _ := add_le_add_right IH _

def rawExperiment (e : Fin N ≃ Vertex side) (R : Measure (Config d n)) (f : Config d N → ℝ) :
    Measure (DataSp d q n side) :=
  (R.prod (configMeas f)).map (latent e)

theorem rawExperiment_reps (e : Fin N ≃ Vertex side) (R : Measure (Config d n))
    {f : Config d N → ℝ} (hf : GoodNoise e t f) :
    (rawExperiment e R f).map Prod.fst = R := by
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [rawExperiment, Measure.map_map measurable_fst (latent_meas e)]
  change (R.prod (configMeas f)).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem rawExperiment_display (e : Fin N ≃ Vertex side) (R : Measure (Config d n))
    {f : Config d N → ℝ} {k : ℕ} (b : Fin k ↪ Fin N) :
    (rawExperiment e R f).map (fun ξ i => arrayMap hq ξ (e (b i))) =
      (R.prod (configMeas f)).map (display hq e b) := by
  have hm : Measurable (fun ξ : DataSp d q n side => fun i => arrayMap hq ξ (e (b i))) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (labelled_measurable hq e)
  rw [rawExperiment, Measure.map_map hm (latent_meas e)]
  congr 1
  funext w i
  simp only [Function.comp_apply, arrayMap, latent, display]
  rw [show e.symm ⟨(e (b i)).1, (e (b i)).2⟩ = b i from e.symm_apply_apply _]
  rfl

theorem rawExperiment_smooth (e : Fin N ≃ Vertex side) {R : Measure (Config d n)} [IsFiniteMeasure R]
    {f : Config d N → ℝ} (hf : GoodNoise e t f) {B : ℝ}
    (hB : ∀ᵐ z ∂R, ∀ i, ‖z i‖ ≤ B) :
    ∃ A : Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ HasCompactSupport A ∧
      (∀ Z, 0 ≤ A Z) ∧ (rawExperiment e R f).map (labelled hq e) = configMeas A := by
  let U : Config d n → Config d N := fun z i => z (e i).1
  have hU : Measurable U := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hu' : ∀ᵐ z ∂R, ‖U z‖ ≤ |B| := by
    filter_upwards [hB] with z hz
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => (hz _).trans (le_abs_self B)
  let α := fun i => gridAngle (e i).2
  let Φ := fun Z : Config d N => fun i => phRot q hq (α i) (Z i)
  have hΦ : MeasurePreserving Φ volume volume := by
    have h := twist_preserving hq α (0 : Config d N)
    rw [show Φ = twist hq α 0 from by funext Z i; simp [Φ, phRot_apply, twist]]
    exact h
  have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (contract hq α) :=
    contDiff_pi.mpr fun i => (phRot q hq (α i)).symm.contDiff.comp (contDiff_apply ℝ (fun _ : Fin N => Phase d) i)
  have hleft : Function.LeftInverse (contract hq α) Φ := fun x => funext fun i =>
    (phRot q hq (α i)).symm_apply_apply _
  have hs := smooth_translate_finite hU hu' hf.1 hf.2.1 hf.2.2.1 hΦ hΨ hleft (contract_norm _ _)
  rw [show (rawExperiment e R f).map (labelled hq e) =
      (R.prod (configMeas f)).map (display hq e (Function.Embedding.refl _))
      from rawExperiment_display e (hq := hq) R (Function.Embedding.refl _)]
  exact hs

end KineticRiesz.Pro.PrMany
