module

public import KineticRiesz.Impl.LaneM.Grad.ZfixGen
public import KineticRiesz.Impl.LaneC.PropGradientSquare

/-!
# prop:gradient, `retain` clause: resampling commutes with `zdMap`

Author M (Lane M). Interface for G6-T / G7 (lane E, `Workers/E/notes/ZFIX_NEED.txt`).
For `S ∩ del = ∅`: `resample S (zdMap del z Z) Y = zdMap del z (resample S Z Y)` (`resample_zdMap`), hence
`cmean (F ∘ zdMap) S Z = cmean F S (zdMap del z Z)` (`cmean_comp_zdMap`): the conditional mean of the substituted pair term
is the G7 conditional mean at the exterior `zdMap del z Z`. Generic in the index and value types.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneM.Grad

open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.ShiftsAux
open KineticRiesz.Impl.LaneC.PropGradientAux
open scoped ENNReal NNReal

section Generic

variable {ι E : Type*} [DecidableEq ι]

/-- Resampling coordinates outside `del` commutes with the `Zdel` substitution. -/
theorem resample_zdMap {S del : Finset ι} (hS : ∀ k ∈ S, k ∉ del) (z Z Y : ι → E) :
    resample S (zdMap del z Z) Y = zdMap del z (resample S Z Y) := by
  funext l
  by_cases hl : l ∈ S
  · have hld : l ∉ del := hS l hl
    rw [resample_of_mem _ _ hl, zdMap_of_notMem hld, resample_of_mem _ _ hl]
  · rw [resample_of_not_mem _ _ hl]
    by_cases hd : l ∈ del
    · rw [zdMap_of_mem hd, zdMap_of_mem hd]
    · rw [zdMap_of_notMem hd, zdMap_of_notMem hd, resample_of_not_mem _ _ hl]

/-- The conditional mean of a `Zdel`-substituted function is the conditional mean at the substituted exterior. -/
theorem cmean_comp_zdMap [Fintype ι] [MeasurableSpace E] (μ : ι → Measure E) {S del : Finset ι}
    (hS : ∀ k ∈ S, k ∉ del) (z : ι → E) (F : (ι → E) → ℝ) (Z : ι → E) :
    cmean μ S (fun Y => F (zdMap del z Y)) Z = cmean μ S F (zdMap del z Z) := by
  rw [cmean_eq, cmean_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show F (zdMap del z (resample S Z Y)) = F (resample S (zdMap del z Z) Y)
  rw [resample_zdMap hS]

end Generic

end KineticRiesz.Impl.LaneM.Grad
