module
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! A closed set for continuity on a fixed marginal, proved using outer regularity. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {Q : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (Q n)]

variable {D : Type} [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [SecondCountableTopology D] {μ : Measure D} [IsProbabilityMeasure μ]
  {X : (n : ℕ) → S n → D}

open TopologicalSpace
theorem label_lusin {F : D → E} (hf : Measurable F)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ L : Set D, IsClosed L ∧ μ Lᶜ ≤ ε ∧ ContinuousOn F L := by
  obtain ⟨B,hb,_,ht⟩ := exists_countable_basis E
  haveI := hb.to_subtype
  obtain ⟨e,hp,hs⟩ := ENNReal.exists_pos_sum_of_countable he.ne' B
  have step (i : B) :
      ∃ U V : Set D, IsOpen U ∧ IsOpen V ∧ F ⁻¹' i.val ⊆ U ∧
        U \ (F ⁻¹' i.val) ⊆ V ∧ μ V ≤ e i := by
    have ha := hf (ht.isOpen i.property).measurableSet
    have hp' : 0 < (e i : ℝ≥0∞) := by exact_mod_cast hp i
    obtain ⟨U,hU,ho,_,hu⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top μ _) hp'.ne'
    obtain ⟨V,hV,hv,hc⟩ := Set.exists_isOpen_lt_of_lt _ _ hu
    exact ⟨U,V,ho,hv,hU,hV,hc.le⟩
  choose U V hu hv sub bad cost using step
  refine ⟨(⋃ i, V i)ᶜ,(isOpen_iUnion hv).isClosed_compl,?_,?_⟩
  · rw [compl_compl]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum cost).trans hs.le)
  intro x hx
  apply tendsto_def.2
  intro W hw
  obtain ⟨A,hA,ha,hW⟩ := ht.mem_nhds_iff.mp hw
  let i : B := ⟨A,hA⟩
  have hx' : x ∈ U i := sub i ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hu i).mem_nhds hx'),self_mem_nhdsWithin] with y hy hy'
  apply hW
  by_contra h
  exact hy' (mem_iUnion_of_mem i (bad i ⟨hy,h⟩))

#print axioms label_lusin
end KineticRiesz.Pro.Tagged
