module
public import KineticRiesz.Pro.PrManyLabelEntropy

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.PrMany
open MeasureTheory Set Filter Topology Metric ProbabilityTheory InformationTheory
open KineticRiesz.LaneF KineticRiesz.Pro.Class KineticRiesz.Impl.LaneF
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.LaneG
open scoped ENNReal NNReal
attribute [local instance] phaseHaar configHaar

theorem product_condition_finite {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {R : Measure α} {ν : Measure β} {ρ : Measure γ}
    [IsFiniteMeasure R] [IsProbabilityMeasure ν] (hR : R univ ≤ 1)
    {F : α × β → γ} (hF : Measurable F)
    (h : ∀ᵐ x ∂R, ν.map (fun y => F (x,y)) ≤ ρ) : (R.prod ν).map F ≤ ρ := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.map_apply hF hB, Measure.prod_apply (hF hB)]
  calc
    _ ≤ ∫⁻ _x, ρ B ∂R := by
      apply lintegral_mono_ae
      filter_upwards [h] with x hx
      have hh := hx B
      change (ν.map (F ∘ Prod.mk x)) B ≤ ρ B at hh
      rwa [Measure.map_apply (hF.comp measurable_prodMk_left) hB] at hh
    _ ≤ _ := by rw [lintegral_const]; exact mul_le_of_le_one_right zero_le hR

variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ}
variable {c u t : ℝ} {side : Fin n → Fin q → ℕ}

theorem arbitrary_display_bad_finite (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsFiniteMeasure R] (hRmass : R univ ≤ 1) {f : Config d N → ℝ}
    (hR : ∀ᵐ z ∂R, ∀ i, u < μ (z i)) (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u)
    (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m) (b : Fin k ↪ Fin N) :
    (rawExperiment e R f).map (fun ξ i => arrayMap hq ξ (e (b i))) ≤
      (projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹) • prodLaw μ k := by
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [rawExperiment_display]
  apply product_condition_finite hRmass (display_meas e hq b)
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


theorem repeated_kl (e : Fin N ≃ Vertex side) {R : Measure (Config d n)}
    [IsProbabilityMeasure R] {f : Config d N → ℝ} {D : Measure (DataSp d q n side)}
    (hD : D ≤ rawExperiment e (thinReps μ u R) f)
    (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ) (hu : 0 < u)
    (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m) (b : Fin k ↪ Fin N)
    (ha : 0 < D univ) (ha1 : D univ ≤ 1) :
    klDiv ((D univ)⁻¹ • D.map (fun ξ i => arrayMap hq ξ (e (b i)))) (prodLaw μ k) ≤
      ENNReal.ofReal (Real.log (((D univ)⁻¹ *
        (projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹)).toReal)) := by
  let S := thinReps μ u R
  have hS1 : S univ ≤ 1 := (thinReps_le hb hu R univ).trans_eq measure_univ
  have hSi : IsFiniteMeasure S := ⟨hS1.trans_lt ENNReal.one_lt_top⟩
  have hμ := restore_densMeas_isProb ⟨bump_nonneg hb,bump_integrable hb,bump_integral hb⟩
  have hπ : IsProbabilityMeasure (prodLaw μ k) := by unfold prodLaw; infer_instance
  have hme : Measurable (fun ξ : DataSp d q n side => fun i => arrayMap hq ξ (e (b i))) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (labelled_measurable hq e)
  have hnorm : IsProbabilityMeasure ((D univ)⁻¹ • D.map (fun ξ i => arrayMap hq ξ (e (b i)))) := by
    have hmass : D.map (fun ξ i => arrayMap hq ξ (e (b i))) univ = D univ := by
      rw [Measure.map_apply hme MeasurableSet.univ,preimage_univ]
    have h := normalize_mass (R := D.map (fun ξ i => arrayMap hq ξ (e (b i))))
       (by rw [hmass]; exact ha) (by rw [hmass]; exact ha1)
    rwa [hmass] at h
  apply entropy_of_le
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha.ne')
      (ENNReal.mul_ne_top (projectCost_ne_top ht) (ENNReal.inv_ne_top.2
        (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos hu)).ne')))
  · rw [← smul_smul]
    exact _root_.smul_le_smul_left (D univ)⁻¹ ((Measure.map_mono hD hme).trans
      (arbitrary_display_bad_finite e hS1 (thinReps_ae_lower hb hu R) hS hb hu hf ht hmargin hm0 hm b))

end KineticRiesz.Pro.PrMany
