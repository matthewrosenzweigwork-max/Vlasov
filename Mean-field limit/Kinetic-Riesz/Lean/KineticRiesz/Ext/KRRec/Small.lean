module
public import KineticRiesz.Ext.KRRec.End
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


@[expose] def lossScale (s a : ℝ) (N : ℕ) :=
  Traj.loss s (stepH a N) (stepH (1/s) N)

@[expose] def resScale (d : ℕ) (s lam a c η R r U K : ℝ) (N : ℕ) :=
  Traj.res s lam r U (acc d s η lam R c N) K (stepH a N) (stepH (1/s) N)

theorem loss_zero (H : Powers d s a b c η) :
    Tendsto (lossScale s a) atTop (𝓝 0) := by
  have hp : 0 < min (s/2) (1/2 : ℝ) := lt_min (half_pos H.hs) (by norm_num)
  have ht := H.ratio.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at ht
  exact ht

theorem res_zero (H : Powers d s a b c η) (lam R r U K : ℝ) :
    Tendsto (resScale d s lam a c η R r U K) atTop (𝓝 0) := by
  have ht := ((loss_zero H).const_mul (Traj.coeff s lam r * U)).add
    (((H.hA lam R).const_mul (8 * exp (K/2))))
  rw [mul_zero,mul_zero,zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  unfold resScale lossScale Traj.res Traj.amp
  ring

theorem eventual_small (H : Powers d s a b c η) (lam R r U K V : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lossScale s a (2*n) ≤ 1/2 ∧
      stepH a (2*n) * resScale d s lam a c η R r U K (2*n) + 2*stepH a (2*n)*V ≤ ε ∧
      resScale d s lam a c η R r U K (2*n) ≤ ε := by
  have ht : Tendsto (stepH a) atTop (𝓝 0) := tendsto_nat_rpow_neg (neg_neg_of_pos H.ha)
  have h1 := res_zero H lam R r U K
  have h2 := (ht.mul h1).add ((ht.const_mul 2).mul_const V)
  rw [mul_zero,mul_zero,zero_mul,zero_add] at h2
  filter_upwards [((loss_zero H).comp double_inf).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (h2.comp double_inf).eventually (ge_mem_nhds hε),(h1.comp double_inf).eventually (ge_mem_nhds hε)]
    with n hl hp hv using ⟨hl,hp,hv⟩

end KineticRiesz.Pro.Round.Recovery

