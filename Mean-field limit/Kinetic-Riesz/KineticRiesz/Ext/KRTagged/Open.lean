module
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Separation.Regular

/-! A one-sided bound on open rectangles implies exact factorization. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace KineticRiesz.Pro.Tagged

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem le_of_open_closure {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ U, IsOpen U → μ U ≤ ν (closure U)) : μ ≤ ν := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ S), S.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK =>
    le_iInf fun V => le_iInf fun hSV => le_iInf fun hV => ?_
  obtain ⟨U,hU,hKU,hUV⟩ := normal_exists_closure_subset hK hV (hKS.trans hSV)
  exact (measure_mono hKU).trans ((h U hU).trans (measure_mono hUV))

theorem rectangles_of_open {μ : Measure (X × Y)} {ν : Measure X} {ρ : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ S B, IsOpen S → IsOpen B → μ (S ×ˢ B) ≤ ν S * ρ (closure B)) :
    ∀ S B, MeasurableSet S → MeasurableSet B → μ (S ×ˢ B) = ν S * ρ B := by
  have hfst : μ.map Prod.fst = ν := by
    refine Measure.eq_of_le_of_measure_univ_eq (le_of_open_closure ?_) (by simp)
    intro S hS
    rw [Measure.map_apply measurable_fst hS.measurableSet]
    refine le_trans ?_ (measure_mono subset_closure)
    simpa only [closure_univ,measure_univ,mul_one,prod_univ] using h S univ hS isOpen_univ
  have h1 {B : Set Y} (hB : IsOpen B) :
      (μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst ≤ ρ (closure B) • ν := by
    have : IsFiniteMeasure (ρ (closure B) • ν) := by
      constructor
      simp [measure_lt_top]
    apply le_of_open_closure
    intro S hS
    rw [Measure.map_apply measurable_fst hS.measurableSet,
      Measure.restrict_apply (measurable_fst hS.measurableSet), Measure.smul_apply,
      smul_eq_mul, mul_comm]
    exact (h S B hS hB).trans (mul_le_mul_left (measure_mono subset_closure) _)
  intro S B hS hB
  have h2 : (μ.restrict (Prod.fst ⁻¹' S)).map Prod.snd = ν S • ρ := by
    have : IsFiniteMeasure (ν S • ρ) := by
      constructor
      simp [measure_lt_top]
    apply Measure.eq_of_le_of_measure_univ_eq
    · apply le_of_open_closure
      intro V hV
      have hh := h1 hV S
      rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS),
        Measure.smul_apply, smul_eq_mul,mul_comm] at hh
      rw [Measure.map_apply measurable_snd hV.measurableSet,
        Measure.restrict_apply (measurable_snd hV.measurableSet),
        Measure.smul_apply,smul_eq_mul,inter_comm]
      exact hh
    · have hl := congrArg (fun m : Measure X => m S) hfst
      simp only [Measure.map_apply measurable_fst hS] at hl
      rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, hl]
      simp
  have hh := congrArg (fun m : Measure Y => m B) h2
  rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
    Measure.smul_apply,smul_eq_mul,inter_comm] at hh
  exact hh

#print axioms rectangles_of_open
end KineticRiesz.Pro.Tagged
