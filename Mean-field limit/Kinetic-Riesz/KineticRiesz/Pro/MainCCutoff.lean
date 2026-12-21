module
public import KineticRiesz.Frozen.LaneC.Sec2.IsRadialCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Adapt the witness of Impl.LaneE.exists_isRadialCutoff to the distinct
Lane C definition directly, using the same smooth transition. -/
set_option autoImplicit false
@[expose] public section
open Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2

theorem radial_exists (d : ℕ) : ∃ χ : Pos d → ℝ, IsRadialCutoff χ := by
  set B := ContDiffBumpBase.ofInnerProductSpace (Pos d) with hB
  refine ⟨fun y => B.toFun 2 y, ?_, ?_, ?_, fun y hy => B.eq_one 2 one_lt_two y hy.le,
    fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry B.toFun) (2, y) :=
      B.smooth.contDiffAt (prod_mem_nhds (Ioi_mem_nhds one_lt_two) univ_mem)
    exact h1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  · intro x y hxy
    exact congrArg (fun r => Real.smoothTransition ((2 - r) / (2 - 1))) hxy
  · intro x y hxy
    change Real.smoothTransition ((2 - ‖y‖) / (2 - 1)) ≤ Real.smoothTransition ((2 - ‖x‖) / (2 - 1))
    apply Real.smoothTransition.monotone
    norm_num
    linarith
  · show Real.smoothTransition ((2 - ‖y‖) / (2 - 1)) = 0
    apply Real.smoothTransition.zero_of_nonpos
    norm_num
    linarith

#print axioms radial_exists
end KineticRiesz.Pro.MainC
