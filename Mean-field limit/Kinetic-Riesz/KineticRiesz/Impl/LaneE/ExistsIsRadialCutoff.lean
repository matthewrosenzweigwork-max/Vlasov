module

public import KineticRiesz.Frozen.LaneE.IsRadialCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Provider for `KineticRiesz.exists_isRadialCutoff` (Lane E)

Exports `KineticRiesz.Impl.LaneE.exists_isRadialCutoff`. Imported only by the frozen anchor.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KineticRiesz.Impl.LaneE

open KineticRiesz.Fluct

theorem exists_isRadialCutoff (d : ℕ) : ∃ χ : Pos d → ℝ, IsRadialCutoff χ := by
  set B := ContDiffBumpBase.ofInnerProductSpace (Pos d) with hB
  refine ⟨fun y => B.toFun 2 y, ?_, ⟨fun r => Real.smoothTransition ((2 - r) / (2 - 1)), ?_,
    fun y => rfl⟩, fun y hy => B.eq_one 2 one_lt_two y hy, fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry B.toFun) (2, y) :=
      B.smooth.contDiffAt (prod_mem_nhds (Ioi_mem_nhds one_lt_two) univ_mem)
    exact h1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  · intro r _ r' _ hrr'
    apply Real.smoothTransition.monotone
    norm_num
    linarith
  · show Real.smoothTransition ((2 - ‖y‖) / (2 - 1)) = 0
    apply Real.smoothTransition.zero_of_nonpos
    norm_num
    linarith

end KineticRiesz.Impl.LaneE
