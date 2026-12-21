module
public import KineticRiesz.Ext.ICProof.TestBound
public import KineticRiesz.Ext.ICProof.Statement
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Integral.Prod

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

theorem testBound_of_compact (hc : HasCompactSupport A)
    (h : ∀ F : X → X, ContDiff ℝ ∞ F → HasCompactSupport F → (∀ y, ‖F y‖ ≤ 1) →
      (∫ x, icTrace A F x) ≤ M) : testBound A M := by
  intro F hF hf
  obtain ⟨R, hr, hs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0:X)
  let φ : ContDiffBump (0:X) := ⟨R,R+1,hr,by linarith⟩
  let G : X → X := fun x => φ x • F x
  have hG : ContDiff ℝ ∞ G := by
    have hh : ContDiff ℝ ∞ (fun x => φ x) := φ.contDiff (n := ⊤)
    exact hh.smul hF
  have hg : HasCompactSupport G := φ.hasCompactSupport.smul_right
  have hn (y : X) : ‖G y‖ ≤ 1 := by
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans (hf y)
  refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))).trans (h G hG hg hn)
  by_cases hx : A x = 0
  · simp [icTrace,hx]
  have hball := hs (subset_tsupport A hx)
  unfold icTrace
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have eq : (fun y => F y i) =ᶠ[𝓝 x] fun y => G y i := by
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    simp only [G,φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
  rw [eq.fderiv_eq]

theorem translate_trace (ht : testBound A M) (hF : ContDiff ℝ ∞ F) (hf : ∀ y, ‖F y‖ ≤ 1)
    (z : X) : (∫ x, icTrace (fun y => A (y-z)) F x) ≤ M := by
  have h := ht (fun x => F (x + z)) (show ContDiff ℝ ∞ (fun x => F (x + z)) from by fun_prop)
    (fun _ => hf _)
  rw [← integral_add_right_eq_self (fun y => icTrace (fun p => A (p-z)) F y) z]
  refine (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))).trans h
  simp only [icTrace, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_comp_add_right (f := fun x => F x i) z]

theorem partial_bdd (hF : ContDiff ℝ ∞ F) (hf : HasCompactSupport F)
    (i j : Fin n) : ∃ C : ℝ, ∀ x, ‖fderiv ℝ (fun z => F z i) x (EuclideanSpace.single j 1)‖ ≤ C := by
  have he : HasCompactSupport (fun z => F z i) :=
    hf.comp_left (g := fun p : EuclideanSpace ℝ (Fin n) => p i) rfl
  have hc : ContDiff ℝ ∞ (fun z => F z i) := (EuclideanSpace.proj i : X →L[ℝ] ℝ).contDiff.comp hF
  obtain ⟨C,hC⟩ := (he.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
  refine ⟨C * ‖EuclideanSpace.single j (1:ℝ)‖, fun x => ?_⟩
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

#print axioms testBound_of_compact
#print axioms translate_trace
end KineticRiesz.Pro.IC
