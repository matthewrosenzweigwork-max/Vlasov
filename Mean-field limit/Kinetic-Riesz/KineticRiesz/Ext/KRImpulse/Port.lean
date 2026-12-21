module
public import KineticRiesz.Ext.KRImpulse.Lusin
public import Mathlib.MeasureTheory.Measure.Portmanteau
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {Q : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (Q n)]

variable {D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {μ : Measure D} [IsProbabilityMeasure μ]
  {X : (n : ℕ) → S n → D}

theorem map_weak_on {Y : Ω → D} (h : TendstoInDistribution X atTop Y Q P)
    {g : D → E} (hg : Measurable g)
    (hu : ∀ ε : ℝ≥0∞, 0 < ε → ∃ L : Set D, IsClosed L ∧ ContinuousOn g L ∧
      ∀ n, Q n ((X n) ⁻¹' Lᶜ) ≤ ε) :
    TendstoInDistribution (fun n => g ∘ X n) atTop (g ∘ Y) Q P := by
  refine ⟨fun n => hg.comp_aemeasurable (h.forall_aemeasurable n),
    hg.comp_aemeasurable h.aemeasurable_limit,?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro W hw
  change limsup (fun n => ((Q n).map (g ∘ X n)) W) atTop ≤ (P.map (g ∘ Y)) W
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he ht
  have hp : 0 < (ε : ℝ≥0∞)/2 := ENNReal.div_pos (by exact_mod_cast he.ne') (by simp)
  obtain ⟨L,hc,hl,hq⟩ := hu _ hp
  have ho := hl.preimage_isClosed_of_isClosed hc hw
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto ho
  change limsup (fun n => (Q n).map (X n) (L ∩ g ⁻¹' W)) atTop ≤ P.map Y (L ∩ g ⁻¹' W) at hb
  have hs : P.map Y (L ∩ g ⁻¹' W) ≤ P.map (g ∘ Y) W := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit ho.measurableSet,
      Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable h.aemeasurable_limit) hw.measurableSet]
    exact measure_mono fun x hx => hx.2
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt ((hb.trans hs).trans_lt
    (ENNReal.lt_add_right ht.ne hp.ne'))] with n hn
  rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable (h.forall_aemeasurable n))
    hw.measurableSet]
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) ho.measurableSet] at hn
  refine (measure_mono (t := X n ⁻¹' (L ∩ g ⁻¹' W) ∪ X n ⁻¹' Lᶜ) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hn.le (hq n)).trans ?_))
  · intro x hx
    by_cases hj : X n x ∈ L
    · exact Or.inl ⟨hj,hx⟩
    exact Or.inr hj
  · rw [add_assoc,ENNReal.add_halves]

#print axioms map_weak_on
end KineticRiesz.Pro.Tagged
