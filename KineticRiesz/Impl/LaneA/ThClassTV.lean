module

public import KineticRiesz.Impl.LaneH.Pinsker
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# th:class TC-21 core, author A: Pinsker's inequality in total-variation form

`etvDist μ ν ≤ √(2 KL(μ | ν))` for probability measures with finite KL (l.4931-4936 use `‖·‖_TV ≤ (2 KL)^{1/2}`).
Reuse: H's staged `KineticRiesz.Impl.LaneH.sq_measureReal_sub_le_klDiv` (Pinsker for one set), and Mathlib's
Hahn decomposition with `IsHahnDecomposition.etvDist_eq`.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneA.ThClass

open MeasureTheory InformationTheory
open scoped ENNReal

theorem etvDist_toReal_le_sqrt_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hKL : klDiv μ ν ≠ ⊤) :
    (etvDist μ ν).toReal ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h1 : μ s ≤ ν s := by
    have := hs.le_on Set.univ
    simpa [Measure.restrict_apply MeasurableSet.univ] using this
  have h2 : ν sᶜ ≤ μ sᶜ := by
    have := hs.ge_on_compl Set.univ
    simpa [Measure.restrict_apply MeasurableSet.univ] using this
  have he : (etvDist μ ν).toReal = 2 * (ν.real s - μ.real s) := by
    rw [hs.etvDist_eq, ENNReal.toReal_add (ENNReal.sub_ne_top (measure_ne_top _ _))
      (ENNReal.sub_ne_top (measure_ne_top _ _)), ENNReal.toReal_sub_of_le h1 (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le h2 (measure_ne_top _ _)]
    have c1 := probReal_compl_eq_one_sub (μ := μ) hs.measurableSet
    have c2 := probReal_compl_eq_one_sub (μ := ν) hs.measurableSet
    simp only [measureReal_def] at c1 c2 ⊢
    rw [c1, c2]; ring
  have hP := KineticRiesz.Impl.LaneH.sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hs.measurableSet
  have hP' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKL) hP
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)] at hP'
  have hd : 0 ≤ ν.real s - μ.real s := by
    rw [sub_nonneg, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [he, Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [hP']

end KineticRiesz.Impl.LaneA.ThClass
