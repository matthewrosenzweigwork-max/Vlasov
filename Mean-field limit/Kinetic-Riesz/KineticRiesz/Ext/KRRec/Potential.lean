module
public import KineticRiesz.Ext.KRRec.Setup
public import KineticRiesz.LaneG.FailureCentralTriple
public import KineticRiesz.LaneG.FailureTimeGen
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


lemma potential_row (hs : 0 < s) (hsd : s < d)
    (hB : 0 < B) (hR : B ≤ R) (hr : 0 < r) (hl : 0 < ℓ)
    {τ : Fin n → ℝ} {Z : Config d (2*n)}
    (ht : Traj.Tube h B R r ℓ τ 0 Z) (j : Fin (2*n)) :
    ∑ k ∈ Finset.univ.filter (· ≠ j),
      rieszPotential s ((Z j).1 - (Z k).1) ≤
        2 * ((r*ℓ)^(-s)/s) + 2 * packK d s R * B^(-(d:ℝ)) / s := by
  let x := fun k => (Z j).1 - (Z k).1
  have hp := pack_row hs hsd hB hR (t:=0) le_rfl Z j ht.hb ht.hext
  rw [add_zero,add_zero] at hp
  have hp' := div_le_div_of_nonneg_right hp hs.le
  let u := (r*ℓ)^(-s)/s
  have hu : 0 ≤ u := by unfold u; positivity
  let a := fun k : Fin (2*n) => if grpOf k = grpOf j then u else 0
  let b := fun k : Fin (2*n) => if grpOf k ≠ grpOf j then ‖x k‖^(-s)/s else 0
  have ha : ∑ k, a k = 2*u := by
    simpa [a,grpOf] using sum_sameGroup (m:=2) (grpOf j) u
  have hb : ∑ k, b k ≤ 2 * packK d s R * B^(-(d:ℝ)) / s := by
    rw [Finset.sum_div,Finset.sum_filter] at hp'
    exact hp'
  rw [Finset.sum_filter]
  refine (le_trans (b:=∑ k, (a k + b k)) ?_ (by rw [Finset.sum_add_distrib,ha]; exact add_le_add_right hb _))
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = j
  · simp [hk,a,b,hu]
  rw [ite_eq_left hk]
  by_cases hg : grpOf k = grpOf j
  · simp only [a,b,hg,ite_true,ne_eq,not_true_eq_false,ite_false,add_zero]
    exact rieszPotential_le_of_le hs (mul_pos hr hl)
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hr.le).trans
        (ht.hsep j k (Ne.symm hk) hg))
  · simp [a,b,hg,x,rieszPotential,hs.ne']

lemma velocity_zero (H : Traj.Params d n s lam h B R η r K ℓ F L)
    (hq : Traj.Admissible s lam h B R r ℓ U V Q W)
    (hx : Traj.Motion s lam h B R r K ℓ F (Traj.shift h Q) (Traj.reference h Q W) x)
    (hcore : ∀ i, Q i ∈ core D j) (hD : IsFailData d s D) (k : Fin (2*n)) :
    ‖(x 0 k).2‖ ≤ r/2 + (D.ρP + U) := by
  have ht : (0:ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr H.hh.le,H.hh.le⟩
  refine (norm_le_norm_sub_add _ (Traj.reference h Q W 0 k).2).trans (add_le_add ?_ ?_)
  · refine (hx.hv _ ht k).trans (le_trans ?_ H.smC)
    rw [mul_right_comm]
    have := H.hA
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Traj.shift_le (Traj.valid_shift H hq) ht k) (by positivity))
        (Real.exp_pos _).le
  · obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [Traj.ref_snd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hcore i).1.2.trans (by
        have hp := hD.2.1
        refine le_trans ?_ (radOut_lt (j:=j-1) hp).le
        rw [radOut_eq]; exact le_add_of_nonneg_right (by positivity))
    · rw [((hq.hw i).hasym _ a).2,norm_smul,Real.norm_eq_abs,Traj.abs_pm,one_mul]
      exact (hq.hw i).hv _

end KineticRiesz.Pro.Round.Recovery

