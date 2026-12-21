module
public import KineticRiesz.Ext.KRObs.Piece
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Round
open KineticRiesz.Impl.LaneG.Perturb KineticRiesz.LaneG
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneG.FailEnt
open KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.Round KRCycles
variable {d n : ℕ} {s lam a b c η R r U V K h : ℝ} {D : FailData d}

theorem error_size (H : Powers d s a b c η) (lam R r U K V : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K (stepH (1/s) (2*n))
        (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n)) →
      ∀ {j : ℕ} {D : FailData d} {X : (Fin n → Param d) → Config d (2*n)} {Q : Fin n → Param d},
        Recovery.Realized D j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
          (acc d s η lam R c (2*n)) U V X Q →
        ∀ o i, ‖KRObs.err (stepH a (2*n)) (coord o (Q i)).1 (output s lam a o X Q i)‖ ≤
          C * err d s η lam R a c (2*n) := by
  let c₁ := Traj.coeff s lam r * U
  let c₂ := 8 * Real.exp (K/2)
  let C := max c₁ c₂
  have hc₂ : 0 < c₂ := by unfold c₂; positivity
  refine ⟨C,hc₂.trans_le (le_max_right ..),?_⟩
  filter_upwards [Recovery.eventual_small H lam R r U K V one_pos] with n hL T j D X Q hQ o i
  obtain ⟨_,W,x,F,I,he⟩ := hQ
  rw [exact_piece H.hs T.hh I.hsol he o i (F.hq i)]
  set h := stepH a (2*n)
  set A := acc d s η lam R c (2*n)
  set ℓ := stepH (1/s) (2*n)
  have h₁ : Traj.res s lam r U A K h ℓ ≤ C * err d s η lam R a c (2*n) := by
    change _ ≤ C * (h*A + Traj.loss s h ℓ)
    rw [mul_add, add_comm (C*(h*A))]
    have hp := (Traj.loss_bounds T.hs T.hl T.hh F.hlh).2.1
    refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) hp.le) ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂)
      (mul_nonneg T.hh.le T.hA))
    unfold c₂ Traj.amp
    ring
  have ht := side_abs T.hh o
  have h₂ (k : Fin 2) :
      ‖piece o h (Q i) k (x (side o*h) (finProdFinEquiv (k,i)))‖ ≤ C * err d s η lam R a c (2*n) := by
    refine le_trans (piece_norm o T.hh (Traj.abs_pos T F I k i (abs_le.mp ht.le)) ?_) h₁
    have hv := Traj.abs_vel T F I k i ht hL.1
    rwa [side_dec T.hh o] at hv
  exact max_le (h₂ 0) (h₂ 1)
end KineticRiesz.Pro.Round
