module
public import KineticRiesz.Ext.KRRec.Positive
public import KineticRiesz.Ext.KRTraj.Endpoint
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


lemma motion_end (H : Traj.Params d n s lam h B R η r K ℓ F L)
    (hq : Traj.Admissible s lam h B R r ℓ U V Q W)
    (hx : Traj.Motion s lam h B R r K ℓ F (Traj.shift h Q) (Traj.reference h Q W) x)
    {ε β : ℝ} (hcore : ∀ i, Q i ∈ core D j)
    (hloss : Traj.loss s h ℓ ≤ 1/2)
    (hpos : h * Traj.res s lam r U F K h ℓ + 2*h*V ≤ ε)
    (hvel : Traj.res s lam r U F K h ℓ ≤ ε)
    (hlower : ∀ q ∈ core D j, ∀ i o (z : Phase d), ‖z.1 - q.1.1‖ ≤ ε →
      ‖z.2 - velocity q i o‖ ≤ ε →
      β ≤ failF D s (if o then phaseMapS (srcS d) z else z))
    (k : Fin (2*n)) :
    β ≤ failF D s (x (-h) k) ∧ β ≤ failF D s (phaseMapS (srcS d) (x h k)) := by
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective k
  have endpt (t : ℝ) (ht : |t| = h) :
      β ≤ failF D s (if decide (0 ≤ t) then phaseMapS (srcS d) (x t (finProdFinEquiv (a,i)))
        else (x t (finProdFinEquiv (a,i)))) := by
    have ht' := abs_le.mp ht.le
    refine hlower _ (hcore i) a _ _ ?_ ((Traj.abs_vel H hq hx a i ht hloss).trans hvel)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (broken h (Q i) a t) _).trans
      ((add_le_add (Traj.abs_pos H hq hx a i ht') ?_).trans hpos)
    have hu := Traj.shift_le (Traj.valid_shift H hq) ht' (finProdFinEquiv (a,i))
    rw [grpOf_apply,Traj.shift] at hu
    rw [broken,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hu (hq.hv i a _) (norm_nonneg _) (by linarith [H.hh])
  have hh := H.hh
  constructor
  · simpa [not_le.mpr (neg_lt_zero.mpr hh)] using endpt (-h) (by rw [abs_neg,abs_of_pos hh])
  · simpa [hh.le] using endpt h (abs_of_pos hh)

end KineticRiesz.Pro.Round.Recovery
