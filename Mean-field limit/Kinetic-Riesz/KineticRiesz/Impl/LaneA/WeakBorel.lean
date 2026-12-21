module

public import KineticRiesz.Impl.LaneA.WeakEquality
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! TestBound controls every signed bounded Borel test, including
the one obtained by interchanging the force and velocity integrals. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ}

omit [BorelSpace X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem TestBound.nonneg (h : TestBound μ ν R) : 0 ≤ R := by
  simpa using h (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one) (LipschitzWith.const 0)

theorem TestBound.event (h : TestBound μ ν R) {s : Set X} (hs : MeasurableSet s) :
    μ.real s ≤ ν.real s + R := by
  have hcl (K : Set X) (hk : IsClosed K) : μ.real K - ν.real K ≤ R := by
    let fs : ℕ → X → ℝ :=
      fun n x => thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) K x
    have h1 (ρ : Measure X) [IsProbabilityMeasure ρ] :
        Tendsto (fun n => ∫ x, fs n x ∂ρ) atTop (𝓝 (ρ.real K)) :=
      tendsto_integral_thickenedIndicator_of_isClosed (⟨ρ,inferInstance⟩ : ProbabilityMeasure X)
        hk (δs := fun n => (1 : ℝ) / (n + 1)) (fun _ => by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    apply le_of_tendsto ((h1 μ).sub (h1 ν))
    exact Eventually.of_forall fun n =>
      h (fs n) (fun x => by simp [fs]) (fun x => thickenedIndicator_le_one _ _ _)
        (lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) K)
  have hp := add_nonneg (measureReal_nonneg (μ := ν) (s := s)) h.nonneg
  apply ENNReal.toReal_le_of_le_ofReal hp
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ K) hp]
  change μ.real K ≤ _
  linarith [hcl K hk,measureReal_mono (μ := ν) hK]

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem realLayer (ρ : Measure X) [IsProbabilityMeasure ρ] {φ : X → ℝ}
    (hm : Measurable φ) (hp : ∀ x, 0 ≤ φ x) {C : ℝ} (hu : ∀ x, φ x ≤ C) :
    (∫ x, φ x ∂ρ) = ∫ t in Ioc 0 C, ρ.real {x | t < φ x} := by
  have hi : Integrable φ ρ := Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hp _)];exact hu _)
  rw [hi.integral_eq_integral_meas_lt (ae_of_all _ hp)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  intro t ht
  have hgt : C < t := lt_of_not_ge fun hle => ht.2 ⟨ht.1,hle⟩
  have h0 : {x | t < φ x} = ∅ := eq_empty_iff_forall_notMem.mpr fun x => not_lt.mpr ((hu x).trans hgt.le)
  rw [h0,measureReal_empty]

omit [PseudoMetricSpace X] [BorelSpace X] in
theorem intLayer (ρ : Measure X) [IsProbabilityMeasure ρ] (φ : X → ℝ) (C : ℝ) :
    IntegrableOn (fun t => ρ.real {x | t < φ x}) (Ioc (0 : ℝ) C) := by
  have hh : Antitone fun t => ρ.real {x | t < φ x} :=
    fun _ _ h => measureReal_mono (fun x hx => h.trans_lt hx)
  apply Integrable.of_bound hh.measurable.aestronglyMeasurable 1
  exact ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (μ := ρ) (subset_univ _)).trans_eq probReal_univ

theorem TestBound.nonnegTest (h : TestBound μ ν R) {φ : X → ℝ} (hm : Measurable φ)
    (hp : ∀ x, 0 ≤ φ x) {C : ℝ} (hc : 0 ≤ C) (hu : ∀ x, φ x ≤ C) :
    (∫ x, φ x ∂μ) ≤ (∫ x, φ x ∂ν) + C * R := by
  rw [realLayer μ hm hp hu,realLayer ν hm hp hu]
  apply le_trans (integral_mono (intLayer μ φ C) ((intLayer ν φ C).add (integrable_const R)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add (intLayer ν φ C) (integrable_const _),setIntegral_const,
      Real.volume_real_Ioc_of_le hc,sub_zero,smul_eq_mul]
  · intro t
    exact h.event (measurableSet_lt measurable_const hm)

theorem TestBound.borel (h : TestBound μ ν R) {φ : X → ℝ} (hm : Measurable φ)
    {C : ℝ} (hc : 0 ≤ C) (hu : ∀ x, |φ x| ≤ C) :
    (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ 2 * C * R := by
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable φ ρ :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => hu x)
  have h1 := h.nonnegTest (hm.add_const C)
    (fun x => by linarith [(abs_le.mp (hu x)).1]) (show 0 ≤ 2*C by positivity)
    (fun x => by linarith [(abs_le.mp (hu x)).2])
  rw [integral_add (hi μ) (integrable_const _),integral_add (hi ν) (integrable_const _)] at h1
  simp only [integral_const,probReal_univ,one_smul] at h1
  linarith

end KineticRiesz.Impl.LaneA.WeakEnvelope
