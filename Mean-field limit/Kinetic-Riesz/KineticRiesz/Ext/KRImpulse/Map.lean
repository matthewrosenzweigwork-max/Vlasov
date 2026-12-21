module
public import KineticRiesz.Ext.KRImpulse.Port
public import KineticRiesz.Ext.KRImpulse.Label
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

variable {V W : Type} [MetricSpace V] [SecondCountableTopology V] [Nonempty V]
    [MeasurableSpace V] [BorelSpace V] [MetricSpace W] [SecondCountableTopology W]
    [MeasurableSpace W] [BorelSpace W]

theorem map_response {A : (n : ℕ) → S n → (D × W) × V} {B : Ω → (D × W) × V}
    (h : TendstoInDistribution A atTop B Q P)
    (hz : ∀ n, (Q n).map (fun x => (A n x).1.1) = μ)
    (R : D → V → E) (hm : Measurable (Function.uncurry R))
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ z v w, dist (R z v) (R z w) ≤ C * dist v w) :
    TendstoInDistribution (fun n x => ((A n x).1.1,(A n x).1.2,R (A n x).1.1 (A n x).2))
      atTop (fun x => ((B x).1.1,(B x).1.2,R (B x).1.1 (B x).2)) Q P := by
  let g (p : (D × W) × V) := (p.1.1,p.1.2,R p.1.1 p.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk
      (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  apply map_weak_on h hg
  intro ε he
  obtain ⟨L,hl,hb,hf⟩ := caratheodory_lusin (μ := μ) R
    (fun v => hm.comp (measurable_id.prodMk measurable_const)) hC hu he
  let b : (D × W) × V → D := fun p => p.1.1
  have cb : Continuous b := continuous_fst.comp continuous_fst
  refine ⟨b ⁻¹' L,hl.preimage cb,?_,?_⟩
  · refine cb.continuousOn.prodMk (((continuous_snd.comp continuous_fst).continuousOn).prodMk ?_)
    exact hf.comp (cb.prodMk continuous_snd).continuousOn (fun p hp => hp)
  · intro n
    rw [← hz n] at hb
    change (Q n).map (b ∘ A n) Lᶜ ≤ ε at hb
    rw [Measure.map_apply_of_aemeasurable
      (cb.measurable.comp_aemeasurable (h.forall_aemeasurable n)) hl.isOpen_compl.measurableSet] at hb
    exact hb

#print axioms map_response
end KineticRiesz.Pro.Tagged
