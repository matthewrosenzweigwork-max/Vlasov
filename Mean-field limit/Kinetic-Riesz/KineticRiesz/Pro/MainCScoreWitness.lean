module
public import KineticRiesz.Pro.MainCCutoff
public import KineticRiesz.Frozen.LaneC.Sec2.IsScoreCutoff
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2
theorem scoreCutoff_exists : ∃ ψ : ℝ → ℝ, IsScoreCutoff ψ := by
  refine ⟨fun x => Real.smoothTransition (x - 1),?_,?_,?_,?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  · intro x _ y _ hxy
    exact Real.smoothTransition.monotone (sub_le_sub hxy le_rfl)
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2)
  · intro x hx
    exact Real.smoothTransition.one_of_one_le (by linarith)

#print axioms scoreCutoff_exists
end KineticRiesz.Pro.MainC
