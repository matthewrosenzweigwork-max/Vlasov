module
public import KineticRiesz.Impl.LaneA.WeakWindow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Normed.Group.Bounded
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval ContDiff NNReal
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]

def avg (μ : ℝ → ProbabilityMeasure X) (ψ : ℝ × X → ℝ) (t : ℝ) :=
  ∫ z, ψ (t,z) ∂(μ t : Measure X)

def adv (V : ℝ → X → X) (ψ : ℝ × X → ℝ) (t : ℝ) (z : X) :=
  fderiv ℝ ψ (t,z) (1,V t z)

def rate (μ : ℝ → ProbabilityMeasure X) (V : ℝ → X → X) (ψ : ℝ × X → ℝ) (t : ℝ) :=
  ∫ z, adv V ψ t z ∂(μ t : Measure X)

def Distrib (μ : ℝ → ProbabilityMeasure X) (V : ℝ → X → X) (T : ℝ) : Prop :=
  ContinuousOn μ (Icc 0 T) ∧
  ∀ φ : ℝ × X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T ×ˢ univ →
    IntegrableOn (rate μ V φ) (Ioo 0 T) ∧ (∀ᵐ t ∂volume.restrict (Ioo 0 T), Integrable (adv V φ t) (μ t : Measure X)) ∧ (∫ t in Ioo 0 T, rate μ V φ t) = 0

variable {μ : ℝ → ProbabilityMeasure X} {V : ℝ → X → X} {T : ℝ}
variable {ψ : ℝ × X → ℝ} {C M : ℝ}

omit [NormedSpace ℝ X] in
theorem avg_continuous (hc : ContinuousOn μ (Icc 0 T)) (hp : Continuous ψ)
    (hu : ∀ t z, ‖ψ (t,z)‖ ≤ C)
    (hl : ∀ t u z, ‖ψ (t,z) - ψ (u,z)‖ ≤ M * dist t u) :
    ContinuousOn (avg μ ψ) (Icc 0 T) := by
  intro t ht
  have hcont (u : ℝ) : Continuous (fun z => ψ (u,z)) := hp.comp (continuous_const.prodMk continuous_id)
  have hi (u v : ℝ) : Integrable (fun z => ψ (u,z)) (μ v : Measure X) :=
    Integrable.of_bound (hcont u).aestronglyMeasurable C (ae_of_all _ (hu u))
  have hj : Tendsto (fun u => ∫ z, ψ (t,z) ∂(μ u : Measure X))
      (𝓝[Icc 0 T] t) (𝓝 (avg μ ψ t)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hc t ht)
      (BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont t) C (hu t))
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  have hd : Tendsto (fun u => M * dist u t) (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa using ((show Tendsto (fun u => u) (𝓝[Icc 0 T] t) (𝓝 t) from tendsto_id.mono_left nhdsWithin_le_nhds).dist
      (tendsto_const_nhds (x := t))).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 0) from by simpa using hd.add (tendsto_iff_dist_tendsto_zero.mp hj))
    (fun _ => dist_nonneg) ?_
  intro u
  apply (dist_triangle _ (∫ z, ψ (t,z) ∂(μ u : Measure X)) _).trans
  apply add_le_add_left
  unfold avg
  rw [dist_eq_norm_sub,← integral_sub (hi u u) (hi t u)]
  simpa using norm_integral_le_of_norm_le_const
    (μ := (μ u : Measure X)) (f := fun z => ψ (u,z) - ψ (t,z)) (ae_of_all _ (hl u t))

omit [BorelSpace X] [MeasurableSpace X] in
theorem adv_prod (hψ : ContDiff ℝ ∞ ψ) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (t : ℝ) (z : X) (V : ℝ → X → X) :
    adv V (fun p => ζ p.1 * ψ p) t z =
      deriv ζ t * ψ (t,z) + ζ t * adv V ψ t z := by
  have h1 := ((hζ.differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp (f := Prod.fst) (t,z) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,z))))
  have h2 := hψ.differentiable (by simp) (t,z)
  unfold adv
  rw [show (fun p : ℝ × X => ζ p.1 * ψ p) = (ζ ∘ Prod.fst) * ψ from rfl,
    fderiv_mul h1.differentiableAt h2,h1.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply,mul_comm,add_comm]

theorem Distrib.window (hd : Distrib μ V T) (hp : ContDiff ℝ ∞ ψ)
    (hu : ∀ t z, ‖ψ (t,z)‖ ≤ C)
    (hl : ∀ t u z, ‖ψ (t,z) - ψ (u,z)‖ ≤ M * dist t u)
    {A : Set X} (ha : IsCompact A) (hs : ∀ t z, z ∉ A → ψ (t,z) = 0) :
    Window (avg μ ψ) (rate μ V ψ) T := by
  refine ⟨avg_continuous hd.1 hp.continuous hu hl,?_⟩
  intro ζ hζ hc hz
  let φ := fun p : ℝ × X => ζ p.1 * ψ p
  have hcφ : ContDiff ℝ ∞ φ := (hζ.comp contDiff_fst).mul hp
  have hsφ : tsupport φ ⊆ tsupport ζ ×ˢ A := by
    apply closure_minimal _ ((isClosed_tsupport _).prod ha.isClosed)
    rintro ⟨t,z⟩ ht
    change ζ t * ψ (t,z) ≠ 0 at ht
    exact ⟨subset_tsupport ζ (left_ne_zero_of_mul ht),
      Classical.byContradiction (fun h => (right_ne_zero_of_mul ht) (hs t z h))⟩
  obtain ⟨hi,hzφ,he⟩ := hd.2 φ hcφ ((hc.isCompact.prod ha).of_isClosed_subset
    (isClosed_tsupport _) hsφ) (hsφ.trans (prod_mono hz (subset_univ _)))
  have heq : rate μ V φ =ᵐ[volume.restrict (Ioo 0 T)] (fun t =>
      deriv ζ t * avg μ ψ t + ζ t * rate μ V ψ t) := by
    filter_upwards [hzφ] with t ht
    have h0 : Integrable (fun z => ψ (t,z)) (μ t : Measure X) :=
      Integrable.of_bound (hp.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable C (ae_of_all _ (hu t))
    have h1 : Integrable (fun z => ζ t * adv V ψ t z) (μ t : Measure X) := by
      convert ht.sub (h0.const_mul (deriv ζ t)) using 1
      ext z
      change ζ t * adv V ψ t z = adv V φ t z - deriv ζ t * ψ (t,z)
      rw [show adv V φ t z = _ from adv_prod hp hζ t z V,add_sub_cancel_left]
    have hx : adv V φ t = (fun z => deriv ζ t * ψ (t,z) + ζ t * adv V ψ t z) :=
      funext fun z => adv_prod hp hζ t z V
    unfold rate avg
    rw [hx,integral_add (h0.const_mul _) h1,integral_const_mul,integral_const_mul]
  exact ⟨Integrable.congr hi heq,(integral_congr_ae heq.symm).trans he⟩

end KineticRiesz.Impl.LaneA.WeakEnvelope
