module

public import KineticRiesz.Impl.LaneA.WeakDerivative
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Closing the one-sided weak comparison by testing closed sets and
integrating the scalar source inequality. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped NNReal Interval
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

def TestBound (μ ν : Measure X) (R : ℝ) : Prop :=
  ∀ (φ : X → ℝ), (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) → ∀ {M : ℝ≥0}, LipschitzWith M φ →
    (∫ x, φ x ∂μ) - (∫ x, φ x ∂ν) ≤ R

theorem eq_of_test_bound {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (h : TestBound μ ν R) (hR : R ≤ 0) : μ = ν := by
  have heq (φ : X → ℝ) (hp : ∀ x, 0 ≤ φ x) (hu : ∀ x, φ x ≤ 1)
      {M : ℝ≥0} (hl : LipschitzWith M φ) :
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν := by
    have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable φ ρ :=
      Integrable.of_bound hl.continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hp _)]; exact hu _)
    have hl' : LipschitzWith M (fun x => 1 - φ x) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq,sub_sub_sub_cancel_left]
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hl.dist_le_mul x y
    have hr := h _ (fun x => sub_nonneg.mpr (hu x)) (fun x => sub_le_self 1 (hp x)) hl'
    rw [integral_sub (integrable_const _) (hi μ),integral_sub (integrable_const _) (hi ν)] at hr
    simp only [integral_const,probReal_univ,one_smul] at hr
    linarith [h φ hp hu hl]
  have hs (s : Set X) (hc : IsClosed s) : μ s = ν s := by
    let fs : ℕ → X → ℝ :=
      fun n x => thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) s x
    have h1 (ρ : Measure X) [IsProbabilityMeasure ρ] :
        Tendsto (fun n => ∫ x, fs n x ∂ρ) atTop (𝓝 (ρ.real s)) :=
      tendsto_integral_thickenedIndicator_of_isClosed (⟨ρ,inferInstance⟩ : ProbabilityMeasure X)
        hc (δs := fun n => (1 : ℝ) / (n + 1)) (fun _ => by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hh : (fun n => ∫ x, fs n x ∂μ) = (fun n => ∫ x, fs n x ∂ν) := by
      funext n
      exact heq (fs n) (fun x => by simp [fs]) (fun x => thickenedIndicator_le_one _ _ _)
        (lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) s)
    have ht := h1 μ
    rw [hh] at ht
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp
      (tendsto_nhds_unique ht (h1 ν))
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact hs
  · exact hs univ isClosed_univ
  · rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed]

theorem source_bound {S : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hs : AbsolutelyContinuousOnInterval S 0 T) (h0 : S 0 = 0)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv S t ≤ C * S t) :
    S T ≤ 0 := by
  let w : ℝ → ℝ := fun t => Real.exp (-C * t)
  have hw (t : ℝ) : HasDerivAt w (w t * (-C)) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul (-C)).exp
  have hc : AbsolutelyContinuousOnInterval w 0 T :=
    (show ContDiff ℝ 1 w from by unfold w; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hf := hs.mul hc
  have hm : deriv (S * w) ≤ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
    filter_upwards [h,ae_restrict_of_ae hs.ae_differentiableAt, ae_restrict_mem measurableSet_Icc]
      with t ht he hi
    rw [← uIcc_of_le hT] at hi
    rw [((he hi).hasDerivAt.mul (hw t)).deriv]
    have hp : 0 < w t := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right ht hp.le]
  have hi := intervalIntegral.integral_mono_ae_restrict hT hf.intervalIntegrable_deriv
    (intervalIntegrable_const) hm
  rw [hf.integral_deriv_eq_sub] at hi
  simp only [Pi.mul_apply,h0,zero_mul,sub_zero,intervalIntegral.integral_zero] at hi
  exact nonpos_of_mul_nonpos_left hi (Real.exp_pos _)

theorem close_curve (μ ν : ℝ → Measure X) [∀ t, IsProbabilityMeasure (μ t)]
    [∀ t, IsProbabilityMeasure (ν t)] {T C : ℝ} (hT : 0 ≤ T)
    (heq : μ 0 = ν 0) {S V Q : ℝ → ℝ}
    (hS : AbsolutelyContinuousOnInterval S 0 T) (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hQ : AbsolutelyContinuousOnInterval Q 0 T)
    (h0 : S 0 = 0)
    (hdom : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b → ∃ G : ℝ → ℝ,
      AbsolutelyContinuousOnInterval G 0 T ∧
      ∀ (φ : X → ℝ), Test (lc a b) φ → ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
        |diff μ ν φ x - diff μ ν φ y| ≤ |G x - G y|)
    (h : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b → ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Approx (fun u => D a b (μ u) (ν u)) S V t a (deriv Q t))
    (hsrc : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ R : ℝ,
      TestBound (μ t) (ν t) R → deriv S t ≤ C * R) : ∀ t ∈ Icc 0 T, μ t = ν t := by
  have sub (t : ℝ) (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have sub' (t : ℝ) (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact sub t ht
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : TestBound (μ t) (ν t) (S t) := by
    intro φ hp hu M hl
    have hsub := sub' t ht
    rw [show S t = S t - S 0 by rw [h0,sub_zero] ]
    apply dual_to_test μ ν ht.1 heq (hS.mono hsub) (hV.mono hsub) (hQ.mono hsub) _ _ hp hu hl
    · intro a ha b hb
      obtain ⟨G,hG,hg⟩ := hdom a ha b hb
      exact ⟨G,hG.mono hsub,fun ψ hψ x hx y hy => hg ψ hψ x (sub t ht hx) y (sub t ht hy)⟩
    · exact fun a ha b hb => ae_mono (Measure.restrict_mono (sub t ht) le_rfl) (h _ ha _ hb)
  have hle : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv S t ≤ C * S t := by
    filter_upwards [hsrc,ae_restrict_mem measurableSet_Icc] with t hs ht
    exact hs _ (hi t ht)
  intro t ht
  exact eq_of_test_bound (hi t ht) (source_bound ht.1 (hS.mono (sub' t ht)) h0
    (ae_mono (Measure.restrict_mono (sub t ht) le_rfl) hle))

end KineticRiesz.Impl.LaneA.WeakEnvelope
