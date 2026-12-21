module
public import KineticRiesz.Pro.PrManyRetain
public import KineticRiesz.Pro.ClassLabels
public import KineticRiesz.Pro.ClassFixed
public import KineticRiesz.Pro.ThMainRestore
public import KineticRiesz.Impl.LaneE.X5aMoll

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric ProbabilityTheory InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.Failure
open KineticRiesz.Impl.LaneE.X5a (rotME rotME_apply measurePreserving_rotME)
open scoped ENNReal NNReal
attribute [local instance] phaseHaar configHaar

variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t : ℝ} {side : Fin n → Fin q → ℕ}

theorem thinReps_ae_lower (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (R : Measure (Config d n)) :
    ∀ᵐ z ∂thinReps μ u R, ∀ i, u < μ (z i) := by
  unfold thinReps
  have hm : Measurable (fun z : Config d n => ENNReal.ofReal (∏ i, retentionFactor μ u (z i))) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_prod _ fun i _ => (measurable_retentionFactor hb).comp (measurable_pi_apply i))
  rw [ae_withDensity_iff hm]
  refine ae_of_all _ fun z hz i => lt_of_not_ge fun hi => hz ?_
  have e : retentionFactor μ u (z i) = 0 := by
    unfold retentionFactor kept
    simp only [shave_zero hu hi, zero_div, ite_self]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), e, zero_mul, ENNReal.ofReal_zero]

theorem arbitrary_product_condition' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {R : Measure α} [IsFiniteMeasure R] {ν : Measure β} [IsProbabilityMeasure ν]
    {S : Measure γ} {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ y ∂ν, R.map (fun x => F (x,y)) ≤ S) : (R.prod ν).map F ≤ S := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hF hB, Measure.prod_apply_symm (hF hB)]
  refine le_trans ?_ (show (∫⁻ _y, S B ∂ν) = S B by simp).le
  apply lintegral_mono_ae
  filter_upwards [h] with y hy
  have hh := hy B
  have hm : Measurable (fun x : α => F (x, y)) := hF.comp measurable_prodMk_right
  have hh' : (R.map (fun x : α => F (x, y))) B ≤ S B := hh
  rw [Measure.map_apply hm hB] at hh'
  exact hh' 

/-- No energy filter is needed for this domination, so the same inequality holds after
the smooth energy cutoff and after any additional acceptance factor bounded by one. -/
theorem thin_vertex_dom (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsFiniteMeasure (thinReps μ u R)] {f : Config d N → ℝ} (hf : GoodNoise e t f)
    (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ) (hu : 0 < u) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (j : Fin N) {C : ℝ≥0∞}
    (hR : R.map (fun Z => Z (e j).1) ≤ C • densMeas μ) :
    (rawExperiment e (thinReps μ u R) f).map (fun ξ => arrayMap hq ξ (e j)) ≤ C • densMeas μ := by
  have hνp : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  let F : Config d n × Config d N → Phase d := fun (z,U) =>
    phaseRotation q hq (gridAngle (e j).2) (z (e j).1 + U j)
  have harg : Measurable (fun Z : Config d n × Config d N => Z.1 (e j).1 + Z.2 j) :=
    ((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd)
  have hF' : Measurable (fun Z : Config d n × Config d N =>
      rotME q hq (gridAngle (e j).2) (Z.1 (e j).1 + Z.2 j)) :=
    (rotME q hq (gridAngle (e j).2)).measurable.comp harg
  have hF : Measurable F := by
    change Measurable (fun Z : Config d n × Config d N =>
      phaseRotation q hq (gridAngle (e j).2) (Z.1 (e j).1 + Z.2 j))
    simpa only [rotME_apply] using hF' 
  have hmap : (rawExperiment e (thinReps μ u R) f).map (fun ξ => arrayMap hq ξ (e j)) =
      ((thinReps μ u R).prod (configMeas f)).map F := by
    have hm : Measurable (fun ξ : DataSp d q n side => arrayMap hq ξ (e j)) :=
      (measurable_pi_apply _).comp (labelled_measurable hq e)
    rw [rawExperiment, Measure.map_map hm (latent_meas e)]
    congr 1
    funext (z,U)
    simp only [Function.comp_apply, arrayMap, latent, F, e.symm_apply_apply]
    rfl
  rw [hmap]
  apply arbitrary_product_condition' hF
  filter_upwards [config_supported hf.1.continuous.measurable] with U hU
  let T := fun z => rotME q hq (gridAngle (e j).2) (z + U j)
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_rotME q hq _).comp (measurePreserving_add_right volume _)
  change (thinReps μ u R).map (T ∘ fun Z => Z (e j).1) ≤ _
  have htm : ((thinReps μ u R).map (fun Z : Config d n => Z (e j).1)).map T =
      (thinReps μ u R).map (T ∘ fun Z : Config d n => Z (e j).1) :=
    Measure.map_map hT.measurable (measurable_pi_apply (e j).1)
  rw [← htm]
  refine (Measure.map_mono (thinReps_map_le hb hu (e j).1 hR) hT.measurable).trans ?_
  rw [Measure.map_smul _ hT.measurable.aemeasurable]
  have hshift : (densMeas (kept μ u)).map T ≤ densMeas μ := by
    unfold densMeas
    have hm : Measurable μ := (bump_contDiff hb (n := 0)).continuous.measurable
    have hle := preserving_bound hT hm (C := 1) zero_le_one
      (f := kept μ u) (fun z => by
        simpa only [one_mul, T, rotME_apply] using kept_shift_le hb hu (gridAngle (e j).2) z (U j)
          (additive_margin e hS hf hmargin ht U hU j z))
    simpa only [ENNReal.ofReal_one, one_smul] using hle
  exact smul_le_smul_left C hshift

theorem arbitrary_display_bad (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] {f : Config d N → ℝ}
    (hR : ∀ᵐ z ∂R, ∀ i, u < μ (z i)) (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u)
    (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m) (b : Fin k ↪ Fin N) :
    (rawExperiment e R f).map (fun ξ i => arrayMap hq ξ (e (b i))) ≤
      (projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹) • prodLaw μ k := by
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [rawExperiment_display]
  apply product_condition (display_meas e hq b)
  filter_upwards [hR] with z hz
  have hp : IsProbDensity μ := ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  refine above_floor (bump_contDiff hb (n := 0)).continuous.measurable hp (half_pos hu) ?_ ?_
  · let α := fun i => gridAngle (e (b i)).2
    let Z := fun i => z (e (b i)).1
    have hmp := twist_preserving hq α Z
    have he : (fun U : Config d N => display hq e b (z,U)) =
        twist hq α Z ∘ (fun U i => U (b i)) := by
      funext U i
      simp only [display,Function.comp_apply,twist,α,Z,add_comm]
    rw [he, ← Measure.map_map hmp.measurable (show Measurable (fun U : Config d N => fun i => U (b i)) from measurable_pi_iff.mpr fun _ => measurable_pi_apply _)]
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.map_apply hmp.measurable hB]
    have h := projection_bound e hf ht hS hm0 hm b (twist hq α Z ⁻¹' B)
    rw [Measure.smul_apply, hmp.measure_preimage hB.nullMeasurableSet] at h
    exact h
  · have hm' : Measurable (fun U : Config d N => display hq e b (z,U)) :=
      (display_meas e hq b).comp measurable_prodMk_left
    refine (ae_map_iff hm'.aemeasurable ?_).mpr ?_
    swap
    · filter_upwards [config_supported hf.1.continuous.measurable] with U hU
      intro j
      rw [show μ (display hq e b (z, U) j) =
          μ (z (e (b j)).1 + U (b j)) from bump_invariant hb _ _]
      have h := additive_margin e hS hf hmargin ht U hU (b j) (z (e (b j)).1)
      linarith [(abs_le.mp h).2, hz (e (b j)).1]
    · exact measurableSet_setOfPred.2 (Measurable.forall fun j => measurableSet_setOfPred.1
        (measurableSet_le measurable_const
          ((bump_contDiff hb (n := 0)).continuous.measurable.comp (measurable_pi_apply j))))


theorem arbitrary_experiment_noise (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] {f : Config d N → ℝ} {θ : ℝ} (hf : GoodNoise e t f) (ht : 0 < t)
    (hsmall : 2*t ≤ Real.exp (-(n:ℝ)^θ)) :
    ∀ᵐ ξ ∂rawExperiment e R f, NoiseOK θ ξ.2.1 ξ.2.2 := by
  let B := {ξ : DataSp d q n side | NoiseOK θ ξ.2.1 ξ.2.2}
  have hm : MeasurableSet B := by
    unfold B NoiseOK
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    intro k _
    have hc := (KineticRiesz.Impl.LaneA.ThClassBetween.dftL (d := d) k).continuous_of_finiteDimensional
    have h1 : Measurable (fun x : DataSp d q n side => ‖gridDFT (x.2.1 i) k‖) :=
      hc.norm.measurable.comp (by fun_prop : Measurable (fun x : DataSp d q n side => x.2.1 i))
    have h2 : Measurable (fun x : DataSp d q n side => ‖gridDFT (x.2.2 i) k‖) :=
      hc.norm.measurable.comp (by fun_prop : Measurable (fun x : DataSp d q n side => x.2.2 i))
    exact measurable_const.mul ((measurable_const.mul h1).add h2)
  refine (ae_map_iff (latent_meas e).aemeasurable hm).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (config_supported hf.1.continuous.measurable)]
    with p hp
  have hpad : pad (Module.finrank ℝ (Config d N)) ≤ 1 := by
    unfold pad
    rw [div_le_iff₀ (by positivity)]
    simp
  exact gauge_noise e p.2 (((hf.2.2.2.2.1 _ hp).le.trans
    (mul_le_mul_of_nonneg_right (by linarith) ht.le)).trans hsmall)


end KineticRiesz.Pro.PrMany
