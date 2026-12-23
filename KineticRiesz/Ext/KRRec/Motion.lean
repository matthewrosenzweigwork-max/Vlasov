module
public import KineticRiesz.Ext.KRRec.Result
public import KineticRiesz.Ext.KRTraj.Free
public import KineticRiesz.Ext.KRLaw.Core
set_option autoImplicit false
public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round.Recovery
variable {d N : ℕ}

open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
variable {s h ℓ c S δ lam : ℝ} {n : ℕ}

open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round
open InformationTheory ProbabilityTheory Real

variable {a b η R r : ℝ} {D : FailData d}
variable {B K F L U V : ℝ} {Q : Fin n → Param d} {W : Fin n → ℝ → Config d 2}
    {x : ℝ → Config d (2*n)}
    {X : (Fin n → Param d) → Config d (2*n)}
    {j : ℕ}

lemma motion_feasible (H : Traj.Params d n s lam h B R η r K ℓ F L)
    (hq : Traj.Admissible s lam h B R r ℓ U V Q W)
    (hx : Traj.Motion s lam h B R r K ℓ F (Traj.shift h Q) (Traj.reference h Q W) x)
    (he : X Q = x 0) :
    Feasible s lam h B R r ℓ X Q := by
  refine ⟨Traj.valid_shift H hq, x, he.symm ▸ hx.hsol, hx.htube, ?_⟩
  funext z
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [frozen,show offset h Q = Traj.shift h Q from rfl,hx.hstart,grpOf_apply]
  simp only [prescribed,grpJoin,Equiv.symm_apply_apply,Function.comp_apply,prescribe,basePart]
  apply Prod.ext
  · rw [Traj.ref_fst,sub_self,zero_smul,add_zero,(hq.hw k).h0]; rfl
  · rw [Traj.ref_snd,sub_self,(hq.hw k).h0]; rfl

end KineticRiesz.Pro.Round.Recovery
