module

public import KineticRiesz.Impl.LaneH.SlowUltra.EntropyLSC
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneH.SlowUltra

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem klDiv_replace_left_ref [StandardBorelSpace β] [Nonempty β]
    (P : Measure (α × β)) (Q : Measure α) (S : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure S] :
    klDiv P (Q.prod S) = klDiv P.fst Q + klDiv P (P.fst.prod S) := by
  have h := klDiv_compProd_eq_add P.fst Q P.condKernel (Kernel.const α S)
  have he : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  simpa only [he,Measure.compProd_const] using h

/-- Actual marginal entropies add under an independent reference. -/
theorem klDiv_marginals_add_le [StandardBorelSpace β] [Nonempty β]
    (P : Measure (α × β)) (Q : Measure α) (S : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S] :
    klDiv P.fst Q + klDiv P.snd S ≤ klDiv P (Q.prod S) := by
  rw [klDiv_replace_left_ref P Q S]
  apply add_le_add_right
  calc
    klDiv P.snd S = klDiv P.snd (P.fst.prod S).snd := by rw [Measure.snd_prod]
    _ ≤ klDiv P (P.fst.prod S) := klDiv_map_le _ _ measurable_snd

theorem klDiv_map_swap (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map Prod.swap) (Q.map Prod.swap) = klDiv P Q := by
  have h1 := klDiv_map_le P Q measurable_swap
  have h2 := klDiv_map_le (P.map Prod.swap) (Q.map Prod.swap) measurable_swap
  have hs : (Prod.swap : β × α → α × β) ∘ (Prod.swap : α × β → β × α) = id := by
    funext p; rcases p with ⟨x,y⟩; rfl
  rw [Measure.map_map measurable_swap measurable_swap, hs, Measure.map_id,
    Measure.map_map measurable_swap measurable_swap, hs, Measure.map_id] at h2
  exact le_antisymm h1 h2

/-- The exact mutual-information split for a parameter-block law J.
This is the finite-N identity used in the entropy-mixture limit. -/
theorem klDiv_mixture_split [StandardBorelSpace α] [Nonempty α]
    (J : Measure (α × β)) (S : Measure β)
    [IsProbabilityMeasure J] [IsProbabilityMeasure S] :
    klDiv J (J.fst.prod S) = klDiv J.snd S + klDiv J (J.fst.prod J.snd) := by
  have hJ : IsProbabilityMeasure (J.map Prod.swap) := inferInstance
  have h := klDiv_replace_left_ref (J.map Prod.swap) S J.fst
  simpa only [Measure.fst_map_swap,← Measure.prod_swap (μ := J.fst) (ν := S),
    ← Measure.prod_swap (μ := J.fst) (ν := J.snd),klDiv_map_swap] using h

end KineticRiesz.Impl.LaneH.SlowUltra
