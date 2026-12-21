module
public import KineticRiesz.Impl.LaneA.WeakRelative
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

theorem compact_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {ψ : X × Y → ℝ} (h : HasCompactSupport ψ) (x : X) :
    HasCompactSupport (fun y => ψ (x,y)) := by
  have hc : IsCompact (Prod.snd '' tsupport ψ) := h.isCompact.image continuous_snd
  exact hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun y hy => ⟨(x,y),subset_tsupport ψ hy,rfl⟩) hc.isClosed)

theorem slice_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} (hf : ContDiff ℝ 1 f)
    (x : X) (y v : Y) :
    fderiv ℝ (fun u => f (x,u)) y v = fderiv ℝ f (x,y) (0,v) := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have h := (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp y h₁
  exact congrArg (fun L : Y →L[ℝ] ℝ => L v) h.fderiv

theorem ibp {f ψ : E d → ℝ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (w : E d) :
    (∫ v,f v * fderiv ℝ ψ v w) = -∫ v,fderiv ℝ f v w * ψ v := by
  have hcd : HasCompactSupport (fun v => fderiv ℝ ψ v w) :=
    (hc.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => L w) rfl
  have h₁ : Continuous (fun v => fderiv ℝ f v w) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₂ : Continuous (fun v => fderiv ℝ ψ v w) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (h₁.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul h₂).integrable_of_hasCompactSupport hcd.mul_left
  · exact (hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hψ.differentiable (by simp) x

def derivV (f : Z d → ℝ) (z : Z d) (w : E d) := fderiv ℝ f z (0,w)

def applied (K : E d → E d) (f ψ : Z d → ℝ) (y : E d) (z : Z d) :=
  f z * derivV ψ z (K (z.1-y))

def transferred (K : E d → E d) (f ψ : Z d → ℝ) (y : E d) (z : Z d) :=
  derivV f z (K (z.1-y)) * ψ z

theorem velocity_ibp {f ψ : Z d → ℝ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (K : E d → E d) (y : E d)
    (hi : Integrable (applied K f ψ y)) (hj : Integrable (transferred K f ψ y)) :
    (∫ z, applied K f ψ y z) = - ∫ z, transferred K f ψ y z := by
  rw [Measure.volume_eq_prod] at hi hj ⊢
  rw [integral_prod _ hi,integral_prod _ hj,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have h := ibp (f := fun u => f (x,u)) (ψ := fun u => ψ (x,u))
    (hf.comp (contDiff_const.prodMk contDiff_id))
    (hψ.comp (contDiff_const.prodMk contDiff_id)) (compact_slice hc x) (K (x-y))
  simp_rw [slice_deriv hf,slice_deriv hψ] at h
  exact h

structure WeightBudget (K : E d → E d) (f : Z d → ℝ) (C : ℝ) : Prop where
  reg : Measurable K
  data : ContDiff ℝ 1 f
  nn : ∀ z, 0 ≤ f z
  pos : 0 ≤ C
  cost : ∀ y, ∃ A : Z d → ℝ, Integrable A ∧ (∫ z, A z) ≤ C ∧
    (∀ z, f z * ‖K (z.1-y)‖ ≤ A z) ∧
    (∀ z, ‖fderiv ℝ f z‖ * ‖K (z.1-y)‖ ≤ A z)

variable {f ψ : Z d → ℝ} {K : E d → E d} {C : ℝ}

theorem derivV_bound (ψ : Z d → ℝ) (z : Z d) (v : E d) :
    ‖derivV ψ z v‖ ≤ ‖fderiv ℝ ψ z‖ * ‖v‖ := by
  simpa only [derivV,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
    (fderiv ℝ ψ z).le_opNorm (0,v)

theorem eval_meas {X : Type*} [MeasurableSpace X] {L : X → Z d →L[ℝ] ℝ} {v : X → Z d}
    (hL : Measurable L) (hv : Measurable v) : Measurable (fun x => L x (v x)) := by
  have he : Continuous (fun z : (Z d →L[ℝ] ℝ) × Z d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.measurable.comp (hL.prodMk hv)

theorem applied_meas (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ) :
    Measurable (Function.uncurry (applied K f ψ)) := by
  have h₁ : Measurable (fun z : E d × Z d => fderiv ℝ ψ z.2) :=
    (hψ.continuous_fderiv (by simp)).measurable.comp measurable_snd
  have h₂ : Measurable (fun z : E d × Z d => K (z.2.1-z.1)) :=
    h.reg.comp ((measurable_fst.comp measurable_snd).sub measurable_fst)
  exact (h.data.continuous.measurable.comp measurable_snd).mul
    (eval_meas h₁ (measurable_const.prodMk h₂))

theorem applied_control (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ψ z‖ ≤ M) (y : E d) :
    Integrable (applied K f ψ y) ∧ (∫ z,‖applied K f ψ y z‖) ≤ M*C := by
  obtain ⟨A,hi,he,hA,_⟩ := h.cost y
  have hm := (norm_nonneg _).trans (hM 0)
  have hb (z : Z d) : ‖applied K f ψ y z‖ ≤ M * A z := by
    rw [applied,norm_mul,Real.norm_of_nonneg (h.nn z)]
    apply (mul_le_mul_of_nonneg_left ((derivV_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))) (h.nn z)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA z) hm
  have hmeas : Measurable (applied K f ψ y) :=
    (applied_meas h hψ).comp (measurable_const.prodMk measurable_id)
  have hi' := (hi.const_mul M).mono' hmeas.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hi',(integral_mono hi'.norm (hi.const_mul M) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hm

theorem applied_abs (h : WeightBudget K f C) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (hψ' : ∀ z, ‖ψ z‖ ≤ 1) (y : E d) :
    |∫ z,applied K f ψ y z| ≤ C := by
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  obtain ⟨A,hi,he,_,hA⟩ := h.cost y
  have hm : Measurable (transferred K f ψ y) :=
    (eval_meas (h.data.continuous_fderiv (by simp)).measurable
      (measurable_const.prodMk (h.reg.comp (measurable_fst.sub measurable_const)))).mul
        hψ.continuous.measurable
  have hb (z : Z d) : ‖transferred K f ψ y z‖ ≤ A z := by
    rw [transferred,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hψ' z)).trans
      ((derivV_bound _ _ _).trans (hA z))
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  rw [velocity_ibp h.data hψ hc _ _ (applied_control h hψ hM y).1 hj,abs_neg,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (ae_of_all _ hb)).trans he

end KineticRiesz.Impl.LaneA.WeakEnvelope
