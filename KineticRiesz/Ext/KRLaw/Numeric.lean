module
public import KineticRiesz.Ext.KRLaw.Rates
public import KineticRiesz.Ext.KRTraj.Radius
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


open KineticRiesz.Impl.LaneG.Perturb
variable {s a b c η lam R r : ℝ} (H : Powers d s a b c η)

theorem acc_eq (d N : ℕ) (hN : 0 < N) (s η lam R c : ℝ) :
    acc d s η lam R c N =
    lam / N * (2 * packK d (s+η) R * sepB c N ^ (-((d:ℝ) + (1-η)))) := by
  have hp : (0:ℝ) < N := by positivity
  rw [acc,sepB, ← Real.rpow_mul hp.le, Real.rpow_sub hp,Real.rpow_one,
    show -c * -(d + (1-η)) = c*(d+1-η) by ring]
  ring

theorem grad_eq (d N : ℕ) (hN : 0 < N) (s η lam R c : ℝ) :
    grad d s η lam R c N =
    lam / N * (s+3) * 4 * (2 * packK d (s+η) R * sepB c N ^ (-((d:ℝ) + (2-η)))) := by
  have hp : (0:ℝ) < N := by positivity
  rw [grad,sepB, ← Real.rpow_mul hp.le, Real.rpow_sub hp,Real.rpow_one,
    show -c * -(d + (2-η)) = c*(d+2-η) by ring]
  ring

include H
theorem Powers.nonneg (hlam : 0 < lam) (hR : 0 < R) (N : ℕ) :
    0 ≤ acc d s η lam R c N ∧ 0 ≤ grad d s η lam R c N ∧ 0 ≤ err d s η lam R a c N := by
  have hs := H.hs
  have hd := sub_pos.mpr H.hdim
  unfold err acc grad packK stepH
  constructor
  · positivity
  constructor <;> positivity

theorem Powers.numeric (hlam : 0 < lam) (hR : 0 < R) (hr : 0 < r) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      Traj.Params d n s lam (stepH a (2*n)) (sepB c (2*n)) R η r K (stepH (1/s) (2*n))
        (acc d s η lam R c (2*n)) (grad d s η lam R c (2*n)) := by
  obtain ⟨K,hK,hbar⟩ := Traj.choose_K H.hs hlam hr
  refine ⟨K,hK,?_⟩
  have ev1 := ((H.hhL lam R).mul_const (4 * Real.exp (K/2))).comp double_inf
  have ev2 := ((H.hhA lam R).mul_const (8 * Real.exp (K/2))).comp double_inf
  have ev3 := ((H.hA lam R).mul_const (4 * Real.exp (K/2))).comp double_inf
  rw [zero_mul] at ev1 ev2 ev3
  filter_upwards [eventually_gt_atTop 0, ((tendsto_nat_rpow_neg (neg_neg_of_pos H.cp)).comp
    double_inf).eventually (ge_mem_nhds hR), ev1.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    ev2.eventually (ge_mem_nhds zero_lt_one), ev3.eventually (ge_mem_nhds (half_pos hr))]
    with n hn hb e1 e2 e3
  simp only [Function.comp_apply,Set.mem_setOf_eq,Set.mem_Iic] at e1 e2 e3
  have hB : 0 < sepB c (2*n) := by unfold sepB; positivity
  have hl : 0 < stepH (1/s) (2*n) := by unfold stepH; positivity
  obtain ⟨hA,hL,-⟩ := H.nonneg hlam hR (2*n)
  refine ⟨H.hs,hlam,by unfold stepH; positivity,hB,hr,hl,H.heta.le,H.heta1.le,H.hdim,hb,hK,hA,hL,
    (acc_eq d _ (by positivity) _ _ _ _ _).symm.le,(grad_eq d _ (by positivity) _ _ _ _ _).symm.le,
    ?_,?_,?_,hbar _ _ hl (H.hl _)⟩
  · linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ hB] at e2
    linarith
  · linarith

end KineticRiesz.Pro.Round
