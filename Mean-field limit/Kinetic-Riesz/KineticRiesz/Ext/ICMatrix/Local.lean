module
public import KineticRiesz.Ext.ICMatrix.Trace
public import KineticRiesz.Ext.ICMatrix.Pull
public import KineticRiesz.Ext.ICMatrix.Factor
public import KineticRiesz.Ext.ICMatrix.Volume
public import KineticRiesz.Ext.ICLocal.LocalTrace

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

lemma ic_pull_bound {A : X → Mat} {F : X → X}
    (hF : ContDiff ℝ 1 F) (hD : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ F y v) v)
    (x : X) {r : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X) (z : X)
    (hc : (A (x + r • T z) - (1/2:ℝ) • icGram T).PosSemidef) :
    (∑ i, fderiv ℝ (fun y => icPull x r T F y i) z (EuclideanSpace.single i 1)) ≤
      2 * r * icTrace A F (x + r • T z) := by
  let y := x + r • T z
  let B : X → Mat := fun _ => icGram T
  let w (i : Fin n) := T (EuclideanSpace.single i 1)
  have hG : icTrace B F y = ∑ k, inner ℝ (fderiv ℝ F y (w k)) (w k) := by
    simp only [icTrace,icDf_apply F (hF.differentiable one_ne_zero y)]
    exact ic_cols n w _
  have hh := ic_trace_nonneg_at (A := fun t => A t - (1/2:ℝ) • B t) hF hD y hc
  have hdiff : 0 ≤ icTrace A F y - (1/2:ℝ) * icTrace B F y := by
    simpa only [icTrace,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      sub_mul,mul_assoc, Finset.sum_sub_distrib,Finset.mul_sum] using hh
  simp_rw [icPull_diag x r T hF]
  rw [← Finset.mul_sum]
  change r * (∑ k, inner ℝ (fderiv ℝ F y (w k)) (w k)) ≤ 2*r * icTrace A F y
  rw [← hG, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hr.le
theorem ic_local {A : X → Mat} (hA : Continuous A) {F : X → X}
    (hF : ContDiff ℝ 1 F) (hD : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ F y v) v)
    (x : X) {r : ℝ} (hr : 0 < r) (T : X ≃L[ℝ] X)
    (hc : ∀ y ∈ (fun z => x + r • T z) '' ball (0 : X) 1,
      (A y - (1/2:ℝ) • icGram T).PosSemidef)
    (p q : X) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ y, inner ℝ p (y - x) - ε ≤ inner ℝ (F y) (y - x) ∧
               inner ℝ q (y - x) - ε ≤ inner ℝ (F y) (y - x)) :
    |LinearMap.det T.toLinearEquiv.toLinearMap| * r^n / (2*r) *
      ((volume.real (ball (0:X) (1/8)) / 4) * ‖icAdj T (p-q)‖ -
        4 * volume.real (ball (0:X) 1) * (ε / r)) ≤
      ∫ y in (fun z => x + r • T z) '' ball (0 : X) 1, icTrace A F y := by
  let G := icPull x r T F
  have hG := icPull_contDiff x r T hF
  have hG' (z : X) (i : Fin n) :
      0 ≤ fderiv ℝ (fun y => G y i) z (EuclideanSpace.single i 1) := by
    rw [icPull_diag x r T hF]
    exact mul_nonneg hr.le (hD _ _)
  have ht := local_trace G hG hG' (icAdj T p) (icAdj T q)
    (div_nonneg hε hr.le)
    (fun z _ => icPull_contact x hr T p (fun y => (hp y).1) z)
    (fun z _ => icPull_contact x hr T q (fun y => (hp y).2) z)
  have hg : Continuous (fun z => ∑ i, fderiv ℝ (fun y => G y i) z
      (EuclideanSpace.single i 1)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hgc : ContDiff ℝ 1 (fun y => G y i) :=
      (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hG
    exact (hgc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hct : Continuous (fun z => 2*r * icTrace A F (x + r • T z)) :=
    continuous_const.mul ((ic_trace_cont hA hF).comp
      (show Continuous (fun z => x + r • T z) by fun_prop))
  have h := ht.trans (setIntegral_mono_on (integrableOn_unit_ball hg)
    (integrableOn_unit_ball hct) measurableSet_ball fun z hz =>
      ic_pull_bound (A:=A) hF hD x hr T z (hc _ ⟨z,hz,rfl⟩))
  rw [integral_const_mul] at h
  rw [ic_change x hr T,map_sub,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ |LinearMap.det T.toLinearEquiv.toLinearMap| * r^n by positivity)).trans
    (le_of_eq (by ring))

#print axioms ic_local
end KineticRiesz.Pro.IC
