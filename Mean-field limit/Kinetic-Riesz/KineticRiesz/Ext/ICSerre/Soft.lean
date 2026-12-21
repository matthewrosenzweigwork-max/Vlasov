module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Smooth monotone vector fields from the normalized exponentials of a finite family
of affine functions. The estimates are global, including at ties. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.ICSerre
variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
local notation "X" => EuclideanSpace ℝ (Fin n)

def gibbs (a : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (a i) / ∑ j, Real.exp (a j)

theorem partition_pos (a : ι → ℝ) : 0 < ∑ j, Real.exp (a j) :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbs_pos (a : ι → ℝ) (i : ι) : 0 < gibbs a i :=
  div_pos (Real.exp_pos _) (partition_pos _)

theorem gibbs_sum (a : ι → ℝ) : ∑ i, gibbs a i = 1 := by
  unfold gibbs
  rw [← Finset.sum_div,div_self (partition_pos _).ne']

theorem gibbs_mono (a b : ι → ℝ) :
    0 ≤ ∑ i, (gibbs a i - gibbs b i) * (a i - b i) := by
  let k := Real.log (∑ j, Real.exp (a j)) - Real.log (∑ j, Real.exp (b j))
  have h (i) : 0 ≤ (gibbs a i - gibbs b i) * ((a i - b i) - k) := by
    have e : (a i - b i) - k = Real.log (gibbs a i) - Real.log (gibbs b i) := by
      unfold gibbs k
      rw [Real.log_div (Real.exp_pos _).ne' (partition_pos _).ne',
        Real.log_div (Real.exp_pos _).ne' (partition_pos _).ne',Real.log_exp,Real.log_exp]
      ring
    rw [e]
    rcases le_total (gibbs a i) (gibbs b i) with hl | hl
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (sub_nonpos.mpr (Real.log_le_log (gibbs_pos _ _) hl))
    exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (Real.log_le_log (gibbs_pos _ _) hl))
  have H := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, gibbs_sum, sub_self,
    zero_mul, sub_zero] at H
  simpa only [mul_sub,Finset.sum_sub_distrib] using H

theorem gibbs_approx (a : ι → ℝ) (j : ι) :
    a j - (Fintype.card ι : ℝ) ≤ ∑ i, gibbs a i * a i := by
  have h (i : ι) : gibbs a i * (a j - a i) ≤ 1 := by
    unfold gibbs
    rw [div_mul_eq_mul_div, div_le_one (partition_pos _)]
    have hh := Real.add_one_le_exp (a j - a i)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hh
    exact (show Real.exp (a i) * (a j - a i) ≤ Real.exp (a j) by nlinarith [Real.exp_pos (a i)]).trans
      (Finset.single_le_sum (f := fun i => Real.exp (a i)) (fun i _ => (Real.exp_pos _).le)
        (Finset.mem_univ j))
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, gibbs_sum, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at H
  linarith

def tilt (p : ι → X) (b : ι → ℝ) (t : ℝ) (y : X) (i : ι) :=
  t * (inner ℝ (p i) y - b i)

def bary (p : ι → X) (b : ι → ℝ) (t : ℝ) (y : X) : X :=
  ∑ i, gibbs (tilt p b t y) i • p i

theorem bary_contDiff (p : ι → X) (b : ι → ℝ) (t : ℝ) :
    ContDiff ℝ ∞ (bary p b t) := by
  have ht (i) : ContDiff ℝ ∞ (fun y => Real.exp (tilt p b t y i)) :=
    (contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).sub contDiff_const)).exp
  refine ContDiff.sum (fun i _ => ContDiff.fun_smul ?_ contDiff_const)
  exact (ht i).div (ContDiff.sum (fun j _ => ht j)) (fun y => (partition_pos _).ne')

theorem bary_norm (p : ι → X) (b : ι → ℝ) (t : ℝ) (hp : ∀ i, ‖p i‖ ≤ 1) (y : X) :
    ‖bary p b t y‖ ≤ 1 := by
  refine (norm_sum_le Finset.univ _).trans (le_trans
    (Finset.sum_le_sum (g := gibbs (tilt p b t y)) ?_) (gibbs_sum _).le)
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (gibbs_pos _ _)]
  exact mul_le_of_le_one_right (gibbs_pos _ _).le (hp i)

theorem bary_inner (p : ι → X) (b : ι → ℝ) (t : ℝ) (y v : X) :
    inner ℝ (bary p b t y) v = ∑ i, gibbs (tilt p b t y) i * inner ℝ (p i) v := by
  simp only [bary,sum_inner,real_inner_smul_left]

theorem bary_mono (p : ι → X) (b : ι → ℝ) {t : ℝ} (ht : 0 < t) (x y : X) :
    0 ≤ inner ℝ (bary p b t x - bary p b t y) (x - y) := by
  apply nonneg_of_mul_nonneg_right _ ht
  refine le_trans (gibbs_mono (tilt p b t x) (tilt p b t y)) (le_of_eq ?_)
  rw [inner_sub_left,bary_inner,bary_inner,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sub_right]
  unfold tilt
  ring

theorem bary_deriv (p : ι → X) (b : ι → ℝ) {t : ℝ} (ht : 0 < t) (x v : X) :
    0 ≤ inner ℝ (fderiv ℝ (bary p b t) x v) v := by
  let g := fun r : ℝ => inner ℝ (bary p b t (x + r • v)) v
  have hmono : Monotone g := by
    intro r s hrs
    rcases hrs.eq_or_lt with h|h
    · exact h ▸ le_rfl
    have hv := bary_mono p b ht (x + s • v) (x + r • v)
    rw [add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right,inner_sub_left] at hv
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hv (sub_pos.mpr h))
  have hv : HasDerivAt (fun r : ℝ => x + r • v) v 0 :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hy := (((bary_contDiff p b t).differentiable (by simp)).differentiableAt
    (x := x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hv
  have hg : HasDerivAt g (inner ℝ (fderiv ℝ (bary p b t) x v) v) 0 := by
    simpa [g,Function.comp_def] using hy.inner ℝ (hasDerivAt_const (0:ℝ) v)
  rw [← hg.deriv]
  exact hmono.deriv_nonneg

#print axioms bary_deriv
#print axioms gibbs_approx
end KineticRiesz.Pro.ICSerre
