module

public import KineticRiesz.Ext.KRDJFlow.Joint
public import KineticRiesz.Ext.KRDJFlow.Window

/-! Compatible open time windows give a jointly C¹ autonomous flow on all real times. -/
set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem complete_flow {V : E → E} (hV : ContDiff ℝ 1 V) {L : ℝ≥0} (hl : LipschitzWith L V) :
    ∃ X : ℝ → E → E, (∀ z, X 0 z = z) ∧
      (∀ s t z, X (s+t) z = X s (X t z)) ∧
      (∀ z t, HasDerivAt (fun u => X u z) (V (X t z)) t) ∧
      ContDiff ℝ 1 (fun p : ℝ × E => X p.1 p.2) := by
  let r := fun t : ℝ => |t| + 1
  have hr : ∀ t, 0 < r t := fun t => by unfold r; positivity
  have hmem : ∀ t, t ∈ Ioo (-r t) (r t) :=
    fun t => ⟨by unfold r; linarith [neg_le_abs t], by unfold r; linarith [le_abs_self t]⟩
  choose Y hY0 hYt hYx hYc using fun t => centered_flow hV hl (r t) (hr t)
  let X := fun t => Y t t
  have hx0 : ∀ z, X 0 z = z := hY0 0
  have hvalid : ∀ t u, u ∈ Ioo (-r t) (r t) → X u = Y t u :=
    fun t u hu => funext fun z => centered_unique hl (hYt u z) (hYt t z)
      ((hY0 u z).trans (hY0 t z).symm) (hmem u) hu
  have ht : ∀ z t, HasDerivAt (fun u => X u z) (V (X t z)) t := by
    intro z t
    refine (hYt t z t (hmem t)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hmem t)] with u hu
    exact congrFun (hvalid t u hu) z
  have hx : ∀ t, Differentiable ℝ (X t) := fun t => hYx t t (hmem t)
  have hc : Continuous fun p : ℝ × E => fderiv ℝ (X p.1) p.2 := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hp := (isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show p ∈ Ioo (-r p.1) (r p.1) ×ˢ univ from ⟨hmem p.1, trivial⟩)
    refine ((hYc p.1).continuousAt hp).congr ?_
    filter_upwards [hp] with q hq
    rw [hvalid p.1 q.1 hq.1]
  refine ⟨X,hx0,?_,ht,joint_contDiff hV.continuous ht hx hc⟩
  intro s t z
  have hsol : (fun u => X (u+t) z) = (fun u => X u (X t z)) :=
    ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hl.lipschitzOnWith)
      (fun u => ⟨(ht z (u+t)).comp_add_const u t, trivial⟩)
      (fun u => ⟨ht _ u,trivial⟩) (by rw [zero_add,hx0])
  exact congrFun hsol s

#print axioms complete_flow
end KineticRiesz.Pro.DJ
