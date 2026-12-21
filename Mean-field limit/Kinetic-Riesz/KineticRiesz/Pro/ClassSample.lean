module
public import KineticRiesz.Pro.ClassRotate
public import KineticRiesz.Pro.ClassMarginal
public import KineticRiesz.Pro.ClassProject
public import KineticRiesz.Pro.ClassLaw
public import KineticRiesz.Pro.ClassLabelKL

/-! The joint sampling law of the representatives and the noise,
at an arbitrary system size admitting a grid enumeration. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneE.X5a
open KineticRiesz.Impl.LaneE.Criterion ProbabilityTheory
attribute [local instance] phaseHaar configHaar
variable {d q n N k m : ℕ} {hq : 2*q ≤ d} {μ h : Phase d → ℝ} {u c t : ℝ}
variable {side : Fin n → Fin q → ℕ} (e : Fin N ≃ Vertex side)

def latent (e : Fin N ≃ Vertex side) (w : Config d n × Config d N) : DataSp d q n side :=
  (w.1, (fun i a => (w.2 (e.symm ⟨i,a⟩)).1), fun i a => (w.2 (e.symm ⟨i,a⟩)).2)

def experiment (e : Fin N ≃ Vertex side) (μ : Phase d → ℝ) (u : ℝ) (f : Config d N → ℝ) :=
  ((prodLaw (trimmed μ u) n).prod (configMeas f)).map (latent e)

theorem latent_meas : Measurable (latent (d := d) e) := by unfold latent; fun_prop

def display (hq : 2*q ≤ d) (e : Fin N ≃ Vertex side) (b : Fin k ↪ Fin N)
    (w : Config d n × Config d N) : Config d k :=
  fun i => phaseRotation q hq (gridAngle (e (b i)).2) (w.1 (e (b i)).1 + w.2 (b i))

theorem display_meas (hq : 2*q ≤ d) (b : Fin k ↪ Fin N) : Measurable (display hq e b) :=
  measurable_pi_iff.mpr fun i => (rotME q hq (gridAngle (e (b i)).2)).measurable.comp
    (((measurable_pi_apply _).comp measurable_fst).add ((measurable_pi_apply _).comp measurable_snd))

variable {f : Config d N → ℝ}

theorem display_law (hq : 2*q ≤ d) (b : Fin k ↪ Fin N) :
    (experiment e μ u f).map (fun ξ i => arrayMap hq ξ (e (b i))) =
      ((prodLaw (trimmed μ u) n).prod (configMeas f)).map (display hq e b) := by
  have hm : Measurable (fun ξ : DataSp d q n side => fun i => arrayMap hq ξ (e (b i))) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (labelled_measurable hq e)
  rw [experiment,Measure.map_map hm (latent_meas e)]
  congr 1
  funext w i
  simp only [Function.comp_apply,arrayMap,latent,display]
  rw [show e.symm ⟨(e (b i)).1,(e (b i)).2⟩ = b i from e.symm_apply_apply _]
  rfl

theorem additive_margin (hS : ∀ i l, 0 < side i l) (hf : GoodNoise e t f)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2) (ht : 0 < t)
    (U : Config d N) (hU : f U ≠ 0) (j : Fin N) (z : Phase d) :
    |μ z - μ (z+U j)| ≤ u/2 := by
  apply hmargin
  have hpad : pad (Module.finrank ℝ (Config d N)) ≤ 1 := by
    unfold pad
    rw [div_le_iff₀ (by positivity)]
    simp
  exact ((norm_le_pi_norm U j).trans (norm_le_gauge e hS U)).trans
    ((hf.2.2.2.2.1 U hU).le.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le))

theorem display_good (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u)
    (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (b : Fin k ↪ Fin N) (hg : Function.Injective (fun i => (e (b i)).1)) :
    (experiment e μ u f).map (fun ξ i => arrayMap hq ξ (e (b i))) ≤
      (ENNReal.ofReal (massKept μ u)⁻¹)^k • prodLaw μ k := by
  have hp := (trimmed_spec hb hu hM).1
  have := restore_densMeas_isProb hp
  have : IsProbabilityMeasure (prodLaw (trimmed μ u) n) := by unfold prodLaw; infer_instance
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [display_law]
  apply product_condition' (display_meas e hq b)
  filter_upwards [config_supported hf.1.continuous.measurable] with U hU
  let g := fun i => (e (b i)).1
  let α := fun i => gridAngle (e (b i)).2
  have h := twist_good hb hu hM α (fun i => U (b i))
    (fun i => additive_margin e hS hf hmargin ht U hU (b i))
  have hm : Measurable (fun z : Config d n => fun i => z (g i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [← prod_select _ hp g hg,Measure.map_map (twist_preserving hq _ _).measurable hm] at h
  exact h

theorem display_bad (hS : ∀ i l, 0 < side i l) (hb : BumpWith q hq c h μ)
    (hu : 0 < u) (hM : 0 < massKept μ u)
    (hf : GoodNoise e t f) (ht : 0 < t)
    (hmargin : ∀ z v, ‖v‖ ≤ 2*t → |μ z - μ (z+v)| ≤ u/2)
    (hm0 : 0 < m) (hm : ∀ i l, side i l ≤ m) (b : Fin k ↪ Fin N) :
    (experiment e μ u f).map (fun ξ i => arrayMap hq ξ (e (b i))) ≤
      (projectCost d n N k m t * ((ENNReal.ofReal (u/2))^k)⁻¹) • prodLaw μ k := by
  have htrim := trimmed_spec hb hu hM
  have := restore_densMeas_isProb htrim.1
  have : IsProbabilityMeasure (prodLaw (trimmed μ u) n) := by unfold prodLaw; infer_instance
  have : IsProbabilityMeasure (configMeas f) := hf.2.2.2.1
  rw [display_law]
  apply product_condition (display_meas e hq b)
  filter_upwards [rep_supported htrim.2.1.continuous.measurable htrim.1 n] with z hz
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
      exact (twist_trim hb hu hM _ _ _ (additive_margin e hS hf hmargin ht U hU (b j) _)).2 (hz _)
    · exact measurableSet_setOfPred.2 (Measurable.forall fun j => measurableSet_setOfPred.1
        (measurableSet_le measurable_const
          ((bump_contDiff hb (n := 0)).continuous.measurable.comp (measurable_pi_apply j))))

end KineticRiesz.Pro.Class
