module
public import KineticRiesz.Ext.KRObs.Modulus
public import KineticRiesz.Ext.KRTraj.Final
public import KineticRiesz.Ext.KRReview.Spread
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

theorem error_lip (H : Powers d s a b c η) (hlam : 0 < lam) (hr : 0 < r)
    (hD : IsFailData d s D) (R U K V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K (stepH (1/s) (2*n))
        (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n)) →
      ∀ {j : ℕ} {X : (Fin n → Param d) → Config d (2*n)} {Q Q' : Fin n → Param d},
        Recovery.Realized D j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
          (acc d s η lam R c (2*n)) U V X Q →
        Recovery.Realized D j s lam (stepH a (2*n)) (sepB c (2*n)) R r K (stepH (1/s) (2*n))
          (acc d s η lam R c (2*n)) U V X Q' →
        ∀ o, (coords o Q).2 = (coords o Q').2 → ∀ i,
          dist (KRObs.err (stepH a (2*n)) (coord o (Q i)).1 (output s lam a o X Q i))
            (KRObs.err (stepH a (2*n)) (coord o (Q' i)).1 (output s lam a o X Q' i)) ≤
            ε * dist (KRObs.normalize (stepH a (2*n)) (coords o Q).1)
              (KRObs.normalize (stepH a (2*n)) (coords o Q').1) := by
  obtain ⟨F,_,hδ⟩ := delta_spread H.hd H.hs hlam hD
  obtain ⟨C,hC,hM⟩ := Traj.mixed_exists d s r (2*U) hr
  let M := Traj.modulus s lam r U V C K
  filter_upwards [eventually_gt_atTop 0, variation_small H lam R M F hε,
    Recovery.eventual_small H lam R r U K V one_pos] with n hn hsmall hL T j X Q Q' hQ hQ' o e i
  obtain ⟨hcore,W,x,A,I,he⟩ := hQ
  obtain ⟨hcore',W',x',A',I',he'⟩ := hQ'
  have J := hδ hn hcore hcore' e A A'
  have hst := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ spread a o Q Q' from dist_nonneg)
  rw [mul_assoc _ F] at hst
  refine le_trans (variation_err H.hs T.hh I.hsol I'.hsol he he' o i (A.hq i) (A'.hq i) ?_) hst
  exact fun k _ ht => Traj.endpoint_lip T A A' I I' J hC hM (H.hl _) k i ht hL.1

#print axioms KRObs.obs_product
#print axioms error_size
#print axioms error_lip
end KineticRiesz.Pro.Round
