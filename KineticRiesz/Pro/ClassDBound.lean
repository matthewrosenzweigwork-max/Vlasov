module
public import KineticRiesz.Impl.LaneT.LemEst.PairDer
public import KineticRiesz.Impl.LaneT.LemEst.ScoreDer
public import KineticRiesz.Impl.LaneP.LemEst.LE10Diff
public import KineticRiesz.Pro.ClassChain
/-! Coarse bounds on the joint phase derivative used for differentiation under the average. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst
open KineticRiesz.Impl.LaneA.LemEstPicClass
variable {d n q : ℕ} {hq : 2*q ≤ d} {T Tst s c₀ : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}
  {N : ℕ} {side : Fin n → Fin q → ℕ} {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
  {χ φ : ℝ → ℝ} {H b : ℝ}
open KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Impl.LaneA.LemEst

section
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {c a : ℝ}

def DBound (f : E → F) (x : E) (c : ℝ) :=
  DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ c

theorem DBound.comp {f : E → F} {g : F → G} (hg : DBound g (f x) a) (hf : DBound f x c) :
    DBound (fun y => g (f y)) x (a*c) := by
  have H := hg.1.hasFDerivAt.comp x hf.1.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  simp only [Function.comp_def] at H
  rw [H.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hg.2 hf.2 (norm_nonneg _) ((norm_nonneg _).trans hg.2))

theorem DBound.sub {f g : E → F} (hf : DBound f x c) (hg : DBound g x a) :
    DBound (fun y => f y - g y) x (c+a) := by
  have H := hf.1.hasFDerivAt.sub hg.1.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  change ‖fderiv ℝ (f-g) x‖ ≤ _
  rw [H.fderiv]
  exact (norm_sub_le _ _).trans (add_le_add hf.2 hg.2)

theorem DBound.add {f g : E → F} (hf : DBound f x c) (hg : DBound g x a) :
    DBound (fun y => f y + g y) x (c+a) := by
  have H := hf.1.hasFDerivAt.add hg.1.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  change ‖fderiv ℝ (f+g) x‖ ≤ _
  rw [H.fderiv]
  exact (norm_add_le _ _).trans (add_le_add hf.2 hg.2)

theorem DBound.smul {f : E → F} (hf : DBound f x c) {r W : ℝ} (hr : 0 ≤ r) (hr' : r ≤ W) :
    DBound (fun y => r • f y) x (W*c) := by
  have H := hf.1.hasFDerivAt.const_smul r
  refine ⟨H.differentiableAt, ?_⟩
  change ‖fderiv ℝ (r • f) x‖ ≤ _
  rw [H.fderiv,norm_smul,Real.norm_of_nonneg hr]
  exact mul_le_mul hr' hf.2 (norm_nonneg _) (hr.trans hr')

theorem DBound.eval {f : E → F →L[ℝ] G} {g : E → F}
    (hf : DBound f x c) (hg : DBound g x a) {B C : ℝ}
    (hB : ‖f x‖ ≤ B) (hC : ‖g x‖ ≤ C) :
    DBound (fun y => f y (g y)) x (B*a+c*C) := by
  have H := hf.1.hasFDerivAt.clm_apply hg.1.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv]
  refine (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB hg.2 (norm_nonneg _)
      ((norm_nonneg _).trans hB))) ?_)
  refine ((fderiv ℝ f x).flip.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.opNorm_flip]
  exact mul_le_mul hf.2 hC (norm_nonneg _) ((norm_nonneg _).trans hf.2)

theorem DBound.pair {f : E → F} {g : E → G} (hf : DBound f x c) (hg : DBound g x a) :
    DBound (fun y => (f y, g y)) x (max c a) := by
  have H := hf.1.hasFDerivAt.prodMk hg.1.hasFDerivAt
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hf.2.trans (le_max_left _ _))) ?_
  intro y
  refine norm_prod_le_iff.mpr ⟨?_,?_⟩
  · exact ((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hf.2.trans (le_max_left _ _)) (norm_nonneg _))
  · exact ((fderiv ℝ g x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hg.2.trans (le_max_right _ _)) (norm_nonneg _))

theorem dbfst (p : E × F) : DBound Prod.fst p 1 := by
  have H := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact norm_fst_le y

theorem dbsnd (p : E × F) : DBound Prod.snd p 1 := by
  have H := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  refine ⟨H.differentiableAt, ?_⟩
  rw [H.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by rw [one_mul]; exact norm_snd_le y

end
