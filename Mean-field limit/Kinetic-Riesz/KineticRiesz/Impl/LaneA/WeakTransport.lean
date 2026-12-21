module
public import KineticRiesz.Impl.LaneA.WeakPush
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Add
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : X → X} {φ : X → ℝ} {a b : ℝ}

def sh (U : X → X) (v : ℝ) (p : ℝ × X) := p.2 + (v - p.1) • U p.2

def pull (U : X → X) (v : ℝ) (φ : X → ℝ) (p : ℝ × X) := φ (sh U v p)

theorem pull_smooth (hU : ContDiff ℝ ∞ U) (hφ : ContDiff ℝ ∞ φ) (v : ℝ) :
    ContDiff ℝ ∞ (pull U v φ) :=
  hφ.comp (contDiff_snd.add ((contDiff_const.sub contDiff_fst).smul (hU.comp contDiff_snd)))

theorem adv_pull (hU : ContDiff ℝ ∞ U) (hφ : ContDiff ℝ ∞ φ)
    (v t : ℝ) (z : X) (V : ℝ → X → X) :
    adv V (pull U v φ) t z = fderiv ℝ φ (sh U v (t,z))
      ((V t z - U z) + (v - t) • fderiv ℝ U z (V t z)) := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (t,z))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (t,z))
  have hDU := (hU.differentiable (by simp) z).hasFDerivAt.comp
    (f := Prod.snd) (t,z) hs
  have hsub := (hasFDerivAt_const (𝕜 := ℝ) v (t,z)).sub hf
  have hsh := hs.add (hsub.smul hDU)
  have hd := (hφ.differentiable (by simp) (sh U v (t,z))).hasFDerivAt.comp
    (f := sh U v) (t,z) hsh
  unfold adv
  change fderiv ℝ (φ ∘ sh U v) (t,z) (1,V t z) = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply]
  congr 1
  simp [sub_eq_add_neg,add_comm,add_assoc]

theorem adv_pull_bound (hU : ContDiff ℝ ∞ U) (hφ : ContDiff ℝ ∞ φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ U z‖ ≤ M)
    (v t : ℝ) (z : X) (V : ℝ → X → X) :
    |adv V (pull U v φ) t z| ≤ a*b * (dist (U z) (V t z) + |v-t| * (M * ‖V t z‖)) := by
  rw [adv_pull hU hφ,← Real.norm_eq_abs]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (lc_test_lip ha hb htest)) _ (norm_nonneg _) (mul_nonneg ha hb)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,dist_comm,dist_eq_norm_sub]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((fderiv ℝ U z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))) (abs_nonneg _))

variable [MeasurableSpace X] [BorelSpace X]
variable {μ : ℝ → ProbabilityMeasure X} {V : ℝ → X → X} {T : ℝ}

theorem Distrib.pull_window (h : Distrib μ V T)
    (hU : ContDiff ℝ ∞ U) (hcU : HasCompactSupport U)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    (v : ℝ) :
    Window (avg μ (pull U v φ)) (rate μ V (pull U v φ)) T := by
  obtain ⟨L,hL⟩ := hcU.exists_bound_of_continuous hU.continuous
  apply h.window (C := 1) (M := a*b*L) (pull_smooth hU hφ v) _ _
    (hcU.isCompact.union hcφ.isCompact)
  · intro t z hz
    have h0 : U z = 0 := Classical.byContradiction fun h => hz (Or.inl (subset_tsupport U h))
    have h1 : φ z = 0 := Classical.byContradiction fun h => hz (Or.inr (subset_tsupport φ h))
    simp [pull,sh,h0,h1]
  · intro t z
    unfold pull
    rw [Real.norm_of_nonneg (htest.pos _)]
    exact htest.ub _
  · intro t u z
    unfold pull
    rw [← dist_eq_norm_sub]
    apply ((lc_test_lip ha hb htest).dist_le_mul _ _).trans
    change a * b * dist (sh U v (t,z)) (sh U v (u,z)) ≤ _
    rw [mul_assoc (a*b)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [sh,dist_eq_norm_sub,add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_left,norm_smul]
    rw [norm_sub_rev t u,mul_comm]
    exact mul_le_mul_of_nonneg_right (hL z) (norm_nonneg (u-t))

omit [BorelSpace X] in
theorem adv_rate_bound (hU : ContDiff ℝ ∞ U) (hφ : ContDiff ℝ ∞ φ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htest : Test (lc a b) φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ U z‖ ≤ M)
    (v t : ℝ) (μ : ℝ → ProbabilityMeasure X) (V : ℝ → X → X)
    (hd : Integrable (fun z => dist (U z) (V t z)) (μ t : Measure X))
    (hv : Integrable (fun z => ‖V t z‖) (μ t : Measure X)) :
    |rate μ V (pull U v φ) t| ≤
      a*b * ((∫ z, dist (U z) (V t z) ∂(μ t : Measure X)) +
        |v-t| * (M * ∫ z, ‖V t z‖ ∂(μ t : Measure X))) := by
  unfold rate
  rw [← Real.norm_eq_abs]
  have hV := (hv.const_mul M).const_mul |v-t|
  apply (norm_integral_le_of_norm_le ((hd.add hV).const_mul (a*b))
    (ae_of_all _ fun z => adv_pull_bound hU hφ ha hb htest hM v t z V)).trans
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hd hV,integral_const_mul,integral_const_mul]

end KineticRiesz.Impl.LaneA.WeakEnvelope
