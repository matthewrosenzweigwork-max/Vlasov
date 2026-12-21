module
public import KineticRiesz.Impl.LaneA.WeakSeed
public import KineticRiesz.Impl.LaneA.LemEstPicFlow
public import KineticRiesz.LaneE.FlowC1
public import KineticRiesz.Impl.LaneA.LemEstPicClass
public import KineticRiesz.Impl.LaneA.LemEstPicFix
public import KineticRiesz.Impl.LaneA.CharFlow
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import KineticRiesz.Impl.LaneA.KernelGradBound
public import KineticRiesz.Impl.LaneA.WeightedConsequencesTypes
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal ContDiff
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
open KineticRiesz.Impl.LaneA.Attractive
variable {d : ℕ} {T : ℝ}

variable {μ ν : ℝ → ProbabilityMeasure (Z d)} {G F : ℝ → E d → E d}
variable {t L : ℝ}

open KineticRiesz.LaneA
open scoped NNReal

variable {s CK : ℝ} {K : E d → E d} {w f₀ : Z d → ℝ}
variable {f : ℝ → Z d → ℝ} {Φ : ℝ → Z d → Z d}

variable {R : ℝ} {e : Z d → Z d}

variable {S : ℝ} {b a₁ : ℝ → ℝ}


open LemEstPicClass
variable {B M : ℝ}


open KineticRiesz.LaneE
variable {Y Y' : ℝ → ℝ → Z d → Z d}

variable {C D J : ℝ} {g : Z d → ℝ}
open KineticRiesz.Impl.LaneA.ForceC1

variable {H : ℝ}

structure Roll (S C D : ℝ) (w g : Z d → ℝ) : Prop where
  reg : ContDiff ℝ 1 g
  nn : ∀ z,0 ≤ g z
  size : ∀ z,g z ≤ C * shearWeight w S z
  grad : ∀ z,‖fderiv ℝ g z‖ ≤ C * shearWeight w S z
  lip : ∀ x y, ‖x-y‖ ≤ 1 → ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ D * shearWeight w S y * ‖x-y‖

theorem Roll.locally (h : Roll S C D w g) (hw : IsAdmissibleWeight w) (hD : 0 ≤ D)
    (hj : ShearWindow w H J) (hJ : 1 ≤ J) (hs : S ∈ Icc 0 H) :
    LocallyLipschitz (fderiv ℝ g) := by
  intro z
  have hw' : 0 < shearWeight w S z := hw.1 _
  have hJ' := zero_lt_one.trans_le hJ
  refine ⟨Real.toNNReal (D * (J * shearWeight w S z)),
    ball z (1/2), ball_mem_nhds _ (by norm_num),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_eq_norm_sub,dist_eq_norm_sub,Real.coe_toNNReal _ (by positivity)]
  have hdist : ‖x-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y z]
  apply (h.lip x y hdist).trans
  have h' : ‖y-z‖ ≤ 3 := by rw [← dist_eq_norm];linarith [mem_ball.mp hy]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj S hs h') hD) (norm_nonneg _)

theorem Roll.hess (h : Roll S C D w g) (hw : IsAdmissibleWeight w) (hD : 0 ≤ D)
    (z : Z d) : ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ D * shearWeight w S z := by
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hD (hw.1 _).le)
  filter_upwards [ball_mem_nhds z zero_lt_one] with y hy
  exact h.lip y z (by rw [← dist_eq_norm];exact (mem_ball.mp hy).le)

def delivered (Y : ℝ → ℝ → Z d → Z d) (g : Z d → ℝ) (t : ℝ) := g ∘ (Y t 0)

theorem TrialFlow.roll (h : TrialFlow T F Y) (hf : Trial T B M F)
    (hB : 1 ≤ B) (hM : 0 ≤ M) (hT : B*T ≤ 1/2)
    (hw : IsAdmissibleWeight w) (hj : ShearWindow w H J) (hJ : 1 ≤ J) (hs : S ∈ Icc 0 H)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hg : Seed S C D w g) (ht : t ∈ Icc 0 T) :
    Roll (S+t) (2*C*J) (J*(4*D+8*C*M*T)) w (delivered Y g t) := by
  obtain ⟨hr,hg1,hg2⟩ := h.bounds hf hB hM hT ht (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hreg := hg.reg.differentiable one_ne_zero
  have hy := hr.differentiable one_ne_zero
  have hl (x y) : ‖Y t 0 x-Y t 0 y‖ ≤ 2 * ‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hy x)
      (fun z _ => hg1 z) (mem_univ y) (mem_univ x)
  have hW (z) : shearWeight w S (Y t 0 z) ≤ J * shearWeight w (S+t) z := by
    rw [← shear_free]
    exact hj S hs ((h.free hB hT hf ht z).trans (by norm_num))
  have h2 (z) : fderiv ℝ (delivered Y g t) z =
      (fderiv ℝ g (Y t 0 z)).comp (fderiv ℝ (Y t 0) z) :=
    fderiv_comp z (hreg _) (hy _)
  have hw' (z) : 0 < shearWeight w (S+t) z := hw.1 _
  have hj' := zero_lt_one.trans_le hJ
  refine ⟨hg.reg.comp hr,fun z => hg.nn _,?_,?_,?_⟩
  · intro z
    apply (hg.size _).trans
    apply (mul_le_mul_of_nonneg_left (hW z) hC).trans
    rw [←mul_assoc]
    nlinarith [mul_nonneg (mul_nonneg hC hj'.le) (hw' z).le]
  · intro z
    rw [h2]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    have h3 := (hg.grad _).trans (mul_le_mul_of_nonneg_left (hW z) hC)
    exact (mul_le_mul h3 (hg1 z) (norm_nonneg _) ((norm_nonneg _).trans h3)).trans (by apply le_of_eq; ring)
  · intro x y hxy
    rw [h2,h2]
    let P := fderiv ℝ g
    let Q := fderiv ℝ (Y t 0)
    let U := Y t 0
    have e : (P (U x)).comp (Q x) - (P (U y)).comp (Q y) =
        (P (U x)-P (U y)).comp (Q x) + (P (U y)).comp (Q x-Q y) := by
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
      abel
    change ‖(P (U x)).comp (Q x) - (P (U y)).comp (Q y)‖ ≤ _
    rw [e]
    apply (norm_add_le _ _).trans
    have h3 := (hg.grad _).trans (mul_le_mul_of_nonneg_left (hW y) hC)
    have h4 := (hg.lip (U x) (U y) ((hl x y).trans (by linarith))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hW y) hD) (hl x y)
        (norm_nonneg _) (mul_nonneg hD (mul_nonneg hj'.le (hw' y).le)))
    apply (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h4 (hg1 x) (norm_nonneg _) ((norm_nonneg _).trans h4)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h3 (hg2 x y) (norm_nonneg _) ((norm_nonneg _).trans h3)))).trans
    apply le_of_eq
    ring

end KineticRiesz.Impl.LaneA.WeakEnvelope
