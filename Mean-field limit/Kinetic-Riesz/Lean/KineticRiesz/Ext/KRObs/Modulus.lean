module
public import KineticRiesz.Ext.KRObs.Absolute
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

theorem variation_small (H : Powers d s a b c η) (lam R M F : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      M * (Traj.loss s (stepH a (2*n)) (stepH (1/s) (2*n)) +
         stepH a (2*n)*acc d s η lam R c (2*n) +
         stepH a (2*n)^2*grad d s η lam R c (2*n)) * F ≤ ε := by
  have ht := (((((Recovery.loss_zero H).add (H.hA lam R)).add (H.hhL lam R)).const_mul M).mul_const F)
  rw [zero_add,zero_add,mul_zero,zero_mul] at ht
  exact (ht.comp double_inf).eventually (ge_mem_nhds hε)

theorem variation_err {Q Q' : Fin n → Param d} {X : (Fin n → Param d) → Config d (2*n)}
    {x x' : ℝ → Config d (2*n)} {T : ℝ} (hs : 0 < s) (hh : 0 < stepH a (2*n))
    (hx : IsCFSolutionIcc (odeField s lam) (-(stepH a (2*n))) (stepH a (2*n)) (x 0) x)
    (hx' : IsCFSolutionIcc (odeField s lam) (-(stepH a (2*n))) (stepH a (2*n)) (x' 0) x')
    (he : X Q = x 0) (he' : X Q' = x' 0) (o : Bool) (i : Fin n)
    (hq : |(Q i).2.2| ≤ 1/4) (hq' : |(Q' i).2.2| ≤ 1/4)
    (hl : ∀ k : Fin 2, ∀ t : ℝ, |t| = stepH a (2*n) →
      ‖((x t (finProdFinEquiv (k,i))).1 - broken (stepH a (2*n)) (Q i) k t) -
       ((x' t (finProdFinEquiv (k,i))).1 - broken (stepH a (2*n)) (Q' i) k t)‖ ≤
       stepH a (2*n) * T ∧
      ‖((x t (finProdFinEquiv (k,i))).2 - velocity (Q i) k (decide (0 ≤ t))) -
       ((x' t (finProdFinEquiv (k,i))).2 - velocity (Q' i) k (decide (0 ≤ t)))‖ ≤ T) :
    dist (KRObs.err (stepH a (2*n)) (coord o (Q i)).1 (output s lam a o X Q i))
      (KRObs.err (stepH a (2*n)) (coord o (Q' i)).1 (output s lam a o X Q' i)) ≤ T := by
  rw [exact_piece hs hh hx he o i hq,exact_piece hs hh hx' he' o i hq',Prod.dist_eq]
  set h := stepH a (2*n)
  have h₁ (k : Fin 2) :
      dist (piece o h (Q i) k (x (side o*h) (finProdFinEquiv (k,i))))
        (piece o h (Q' i) k (x' (side o*h) (finProdFinEquiv (k,i)))) ≤ T := by
    have hl' := hl k _ (side_abs hh o)
    rw [side_dec hh o] at hl'
    exact piece_var o hh hl'.1 hl'.2
  exact max_le (h₁ 0) (h₁ 1)
end KineticRiesz.Pro.Round
