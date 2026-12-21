module
public import KineticRiesz.Ext.KRLaw.Powers
public import KineticRiesz.LaneG.PerturbAsymp
set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Round

open MeasureTheory ProbabilityTheory Set Filter Topology
open KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
open scoped ENNReal

variable {d n : ℕ}


open KineticRiesz.Impl.LaneG.Perturb

@[expose] def acc (d : ℕ) (s η lam R c : ℝ) (N : ℕ) : ℝ :=
  lam * (2 * packK d (s+η) R) * (N:ℝ)^(c*(d+1-η)-1)

@[expose] def grad (d : ℕ) (s η lam R c : ℝ) (N : ℕ) : ℝ :=
  lam * (s+3) * 4 * (2 * packK d (s+η) R) * (N:ℝ)^(c*(d+2-η)-1)

@[expose] def err (d : ℕ) (s η lam R a c : ℝ) (N : ℕ) : ℝ :=
  stepH a N * acc d s η lam R c N +
    (stepH (1/s) N / stepH a N)^min (s/2) (1/2 : ℝ)

namespace Powers
variable {s a b c η : ℝ} (H : Powers d s a b c η)
include H
theorem hac : a < c := H.had.trans (H.hb.trans H.hbc)
theorem cp : 0 < c := H.ha.trans H.hac

theorem hA (lam R : ℝ) :
    Tendsto (fun N => stepH a N * acc d s η lam R c N) atTop (𝓝 0) := by
  have h : c * (d+1-η)-1 + -a < 0 := by nlinarith [H.hforce,H.hac]
  refine (show Tendsto (fun N : ℕ => lam * (2 * packK d (s+η) R) * (N:ℝ)^(c*(d+1-η)-1 + -a))
    atTop (𝓝 0) by simpa using (tendsto_nat_rpow_neg h).const_mul (lam * (2 * packK d (s+η) R))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.rpow_add (by positivity : (0:ℝ) < N)]
  unfold stepH acc
  ring

theorem hhA (lam R : ℝ) :
    Tendsto (fun N => stepH a N ^ 2 * acc d s η lam R c N / sepB c N) atTop (𝓝 0) := by
  have h : c * (d+1-η)-1 + -a * 2 - -c < 0 := by nlinarith [H.hforce]
  have h' := (tendsto_nat_rpow_neg h).const_mul (lam * (2 * packK d (s+η) R))
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : (0:ℝ) < N := by positivity
  rw [Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_mul hp.le,Real.rpow_two]
  unfold stepH acc sepB
  ring

theorem hhL (lam R : ℝ) :
    Tendsto (fun N => stepH a N ^ 2 * grad d s η lam R c N) atTop (𝓝 0) := by
  have h : c * (d+2-η)-1 + -a * 2 < 0 := by linarith [H.hforce]
  have h' := (tendsto_nat_rpow_neg h).const_mul (lam * (s+3) * 4 * (2 * packK d (s+η) R))
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : (0:ℝ) < N := by positivity
  rw [Real.rpow_add hp, Real.rpow_mul hp.le,Real.rpow_two]
  unfold stepH grad
  ring

theorem ratio :
    Tendsto (fun N => stepH (1/s) N / stepH a N) atTop (𝓝 0) :=
  tendsto_stepH_div_sepB (H.hac.trans H.hc)

theorem hErr (lam R : ℝ) :
    Tendsto (fun N => err d s η lam R a c N) atTop (𝓝 0) := by
  have hp : 0 < min (s/2) (1/2 : ℝ) := lt_min (half_pos H.hs) (by norm_num)
  simpa only [Real.zero_rpow hp.ne',err,add_zero] using (H.hA lam R).add (H.ratio.rpow_const (Or.inr hp.le))

theorem hhErr (lam R : ℝ) :
    Tendsto (fun N => stepH a N * err d s η lam R a c N / sepB c N) atTop (𝓝 0) := by
  have h : -a + (-(1/s) - -a) * min (s/2) (1/2 : ℝ) - -c < 0 := by
    linarith [H.htail,show (-(1/s) - -a) * min (s/2) (1/2 : ℝ) =
      min (s/2) (1/2 : ℝ) * (a - 1/s) by ring]
  have h' := (H.hhA lam R).add (tendsto_nat_rpow_neg h)
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hp : (0:ℝ) < N := by positivity
  rw [Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_mul hp.le,Real.rpow_sub hp]
  unfold err stepH sepB
  ring

theorem hl (N : ℕ) : stepH (1/s) N ^ s = (N:ℝ)⁻¹ := by
  rw [stepH,← Real.rpow_mul (Nat.cast_nonneg _),neg_mul,div_mul_cancel₀ _ H.hs.ne',Real.rpow_neg_one]
end Powers

theorem double_inf : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id

end KineticRiesz.Pro.Round
