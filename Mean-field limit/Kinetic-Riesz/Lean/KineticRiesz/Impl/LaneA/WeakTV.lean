module
public import KineticRiesz.Impl.LaneA.WeakDense
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.ProjIcc
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

section
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev BL (X : Type*) [PseudoMetricSpace X] := {φ : X → ℝ //
  (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ ∃ L : ℝ≥0, LipschitzWith L φ}

instance : Nonempty (BL X) := ⟨⟨fun _ => 0,fun _ => le_rfl,fun _ => zero_le_one,
  0,LipschitzWith.const 0⟩⟩

def pairEval (μ ν : ProbabilityMeasure X) (φ : BL X) :=
  (∫ z, φ.val z ∂(μ : Measure X)) - ∫ z, φ.val z ∂(ν : Measure X)

omit [MeasurableSpace X] [BorelSpace X] in
theorem BL.hi (φ : BL X) (z : X) : ‖φ.val z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (φ.property.1 _)]
  exact φ.property.2.1 _

omit [MeasurableSpace X] [BorelSpace X] in
theorem BL.cont (φ : BL X) : Continuous φ.val := φ.property.2.2.choose_spec.continuous

omit [BorelSpace X] in
theorem pairEval_le (μ ν : ProbabilityMeasure X) (φ : BL X) : pairEval μ ν φ ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (f := φ.val) (μ := (μ : Measure X))
    (ae_of_all _ φ.hi)
  simp only [probReal_univ,mul_one,Real.norm_eq_abs] at h1
  exact (sub_le_self _ (integral_nonneg φ.property.1)).trans (le_trans (le_abs_self _) h1)

omit [BorelSpace X] in
theorem pairEval_bdd (μ ν : ProbabilityMeasure X) : BddAbove (range (pairEval μ ν)) :=
  ⟨1,by rintro _ ⟨φ,rfl⟩;exact pairEval_le μ ν φ⟩

def tv (μ ν : ProbabilityMeasure X) := ⨆ φ : BL X, pairEval μ ν φ

omit [BorelSpace X] in
theorem tv_bound (μ ν : ProbabilityMeasure X) :
    TestBound (μ : Measure X) (ν : Measure X) (tv μ ν) := by
  intro φ hp hu L hl
  exact le_ciSup (pairEval_bdd μ ν) (⟨φ,hp,hu,L,hl⟩ : BL X)

omit [BorelSpace X] in
theorem tv_min (μ ν : ProbabilityMeasure X) {R : ℝ}
    (h : TestBound (μ : Measure X) (ν : Measure X) R) : tv μ ν ≤ R :=
  ciSup_le fun φ => h _ φ.property.1 φ.property.2.1 φ.property.2.2.choose_spec

theorem continuous_pair {μ ν : ℝ → ProbabilityMeasure X} (hm : Continuous μ)
    (hn : Continuous ν) (φ : BL X) : Continuous (fun t => pairEval (μ t) (ν t) φ) := by
  have hh := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup _ φ.cont 1 φ.hi)
  exact (hh.comp hm).sub (hh.comp hn)

theorem tv_integrable {μ ν : ℝ → ProbabilityMeasure X} {T : ℝ} (hT : 0 ≤ T)
    (hm : ContinuousOn μ (Icc 0 T)) (hn : ContinuousOn ν (Icc 0 T)) :
    IntegrableOn (fun t => tv (μ t) (ν t)) (Ioo 0 T) := by
  let p (t : ℝ) := max 0 (min T t)
  have hp : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hI : MapsTo p univ (Icc 0 T) :=
    fun t _ => ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have hc : LowerSemicontinuous (fun t => tv (μ (p t)) (ν (p t))) :=
    lowerSemicontinuous_ciSup (f := fun φ t => pairEval (μ (p t)) (ν (p t)) φ)
      (fun t => pairEval_bdd _ _) (fun φ =>
        (continuous_pair (continuousOn_univ.mp (hm.comp hp.continuousOn hI))
          (continuousOn_univ.mp (hn.comp hp.continuousOn hI)) φ).lowerSemicontinuous)
  apply Integrable.of_bound _ 1
  · filter_upwards with t
    rw [Real.norm_of_nonneg (tv_bound _ _).nonneg]
    exact ciSup_le (pairEval_le _ _)
  · apply hc.measurable.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show p t = t by unfold p;rw [min_eq_right ht.2.le,max_eq_right ht.1.le] ]
end

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
variable {μ ν : ℝ → ProbabilityMeasure X} {V W : ℝ → X → X} {T : ℝ}

theorem weak_identification (hT : 0 < T) (h0 : ms μ 0 = ms ν 0)
    (hg : Distrib μ V T) (hf : Distrib ν W T)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (V t) (ms μ t) ∧ Integrable (V t) (ms ν t))
    (hc : IntegrableOn (speed μ ν V) (Ioo 0 T))
    (he : ∀ U : X → X, ContDiff ℝ ∞ U → HasCompactSupport U → IntegrableOn (gap μ ν V U) (Ioo 0 T))
    {Q : ℝ → ℝ} (hq : IntegrableOn Q (Ioo 0 T))
    (hbnd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), PairBound μ ν V t (Q t))
    {C : ℝ} (hC : 0 ≤ C) (hsrc : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ R : ℝ, TestBound (ms μ t) (ms ν t) R → Source ν V W t (C * R)) :
    ∀ t ∈ Icc (0 : ℝ) T, ms μ t = ms ν t := by
  let S := fun t => C * tv (μ t) (ν t)
  have h : Transport μ ν V W S T :=
    ⟨hT,hg,hf,hsrc.mono fun t ht => ht _ (tv_bound (μ t) (ν t)),
      (tv_integrable hT.le hg.1 hf.1).const_mul _,hv,hc,he⟩
  obtain ⟨U,hU⟩ := countable_smooth (X := X)
  exact h.identification h0 hU hq hbnd (C := C)
    (ae_of_all _ fun t _ hR => mul_le_mul_of_nonneg_left (tv_min (μ t) (ν t) hR) hC)

end KineticRiesz.Impl.LaneA.WeakEnvelope
