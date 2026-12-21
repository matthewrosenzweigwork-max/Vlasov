module
public import KineticRiesz.Ext.ICMatrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.Positive

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

lemma icDf_apply (F : X → X) {x : X} (h : DifferentiableAt ℝ F x) (i : Fin n) (v : X) :
    fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  have hh := (EuclideanSpace.proj i : X →L[ℝ] ℝ).hasFDerivAt.comp x h.hasFDerivAt
  exact DFunLike.congr_fun hh.fderiv v

lemma icInner_eq (L : X →L[ℝ] X) (v : X) :
    inner ℝ (L v) v = ∑ i, ∑ j, (v i * v j) * L (EuclideanSpace.single j 1) i := by
  have he : ∑ j, v j • (EuclideanSpace.single j 1 : X) = v := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : L v i = ∑ j, v j * L (EuclideanSpace.single j 1) i := by
    have hs := congrArg (fun z => (EuclideanSpace.proj i : X →L[ℝ] ℝ) (L z)) he
    simp only [map_sum,map_smul,smul_eq_mul] at hs
    exact hs.symm
  change v i * star (L v i) = _
  simp only [star_trivial, hv, Finset.mul_sum, mul_assoc]

lemma ic_cols (m : ℕ) (w : Fin m → X) (L : X →L[ℝ] X) :
    (∑ i, ∑ j, (∑ k, w k i * w k j) * L (EuclideanSpace.single j 1) i) =
    ∑ k, inner ℝ (L (w k)) (w k) := by
  simp_rw [Finset.sum_mul, icInner_eq]
  rw [Finset.sum_comm (f := fun k i => ∑ j, (w k i * w k j) * L (EuclideanSpace.single j 1) i)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma ic_trace_nonneg_at {A : X → Mat} {F : X → X}
    (hF : ContDiff ℝ 1 F) (hD : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ F y v) v)
    (z : X) (hA : (A z).PosSemidef) : 0 ≤ icTrace A F z := by
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  let w (k : Fin m) := (WithLp.toLp 2 (v k) : X)
  have hw (i j) : A z i j = ∑ k, w k i * w k j := by
    rw [hv]
    simp [Matrix.sum_apply, Matrix.vecMulVec, w]
  unfold icTrace
  simp_rw [hw,icDf_apply F (hF.differentiable one_ne_zero z)]
  rw [ic_cols]
  exact Finset.sum_nonneg fun _ _ => hD _ _

theorem ic_trace_nonneg {A : X → Mat} (hA : ∀ y, (A y).PosSemidef) {F : X → X}
    (hF : ContDiff ℝ 1 F) (hD : ∀ y v, 0 ≤ inner ℝ (fderiv ℝ F y v) v)
    (z : X) : 0 ≤ icTrace A F z := ic_trace_nonneg_at hF hD z (hA z)

theorem ic_trace_cont {A : X → Mat} (hA : Continuous A) {F : X → X}
    (hF : ContDiff ℝ 1 F) : Continuous (icTrace A F) := by
  unfold icTrace
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hc : ContDiff ℝ 1 fun x => F x i :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hF
  exact (show Continuous (fun y => A y i j) by fun_prop).mul
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem icTrace_integrable {A : X → Mat} (hA : Continuous A) (hs : HasCompactSupport A)
    {F : X → X} (hF : ContDiff ℝ 1 F) : Integrable (icTrace A F) := by
  refine (ic_trace_cont hA hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hs ?_)
  intro x hx
  exact subset_tsupport A (show A x ≠ 0 from fun h => hx (by simp [icTrace,h]))

#print axioms ic_trace_nonneg
#print axioms ic_trace_cont
#print axioms icTrace_integrable
end KineticRiesz.Pro.IC
