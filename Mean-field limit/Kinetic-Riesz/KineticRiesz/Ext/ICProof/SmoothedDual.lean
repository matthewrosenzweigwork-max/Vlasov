module
public import KineticRiesz.Ext.ICProof.Dual
public import KineticRiesz.Ext.ICProof.Mollify

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

variable {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {M : ℝ}

/-- Convolve after taking the dual pairing. The translated test integrals
are bounded by the original M, including for fields with jumps. -/
theorem smoothMat_bound (ha : ∀ i j, Integrable fun y => A y i j) (hc : HasCompactSupport A)
    (ht : testBound A M) (φ : ContDiffBump (0 : X)) : testBound (smoothMat φ A) M := by
  apply testBound_of_compact (smoothMat_compact φ hc)
  intro F hF hfc hf
  let J := fun i j (x : X) => fderiv ℝ (fun z => F z i) x (EuclideanSpace.single j 1)
  let B := fun (x z : X) => φ.normed volume z * icTrace (fun y => A (y-z)) F x
  have hi : Integrable (Function.uncurry B) (volume.prod volume) := by
    simp only [B, icTrace, Finset.mul_sum, ← mul_assoc]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    obtain ⟨C,hC⟩ := partial_bdd hF hfc i j
    have hJ : Continuous (J i j) := by
      have hi : ContDiff ℝ ∞ (fun z => F z i) := (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hF
      exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hp : Integrable (fun p : X × X => φ.normed volume p.2 * A (p.1 - p.2) i j)
        (volume.prod volume) :=
      (φ.integrable_normed (μ:=volume)).convolution_integrand (lsmul ℝ ℝ) (ha i j)
    exact hp.mul_bdd (hJ.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have he (x : X) : icTrace (smoothMat φ A) F x = ∫ z, B x z := by
    have h (i j : Fin n) :
        Integrable fun z => φ.normed volume z * A (x-z) i j * J i j x :=
      (cell_int φ ha x i j).mul_const _
    simp only [icTrace, B, smoothMat_eq, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => h i j)]
    simp only [integral_mul_const, J]
  rw [show icTrace (smoothMat φ A) F = _ from funext he, integral_integral_swap hi]
  have hin : Integrable (fun z => φ.normed volume z * M) := φ.integrable_normed.mul_const M
  have hev : (∫ z, φ.normed volume z * M) = M := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  refine (integral_mono hi.integral_prod_right hin (fun z => ?_)).trans hev.le
  dsimp only [B,Function.uncurry]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (translate_trace ht hF hf z) (φ.nonneg_normed z)

#print axioms smoothMat_bound
end KineticRiesz.Pro.IC
