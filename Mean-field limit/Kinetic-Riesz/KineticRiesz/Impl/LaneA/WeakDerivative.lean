module

public import KineticRiesz.Impl.LaneA.WeakEuler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Scalar one-sided derivative passage in the weak identification argument.
No vector-valued differentiability theorem for absolutely continuous curves
and no attainment of a supremum over tests are used. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Interval
namespace KineticRiesz.Impl.LaneA.WeakEnvelope

theorem ac_domination {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hg : AbsolutelyContinuousOnInterval g 0 T)
    (h : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |f x - f y| ≤ |g x - g y|) :
    AbsolutelyContinuousOnInterval f 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := hg ε hε
  refine ⟨δ,hδ,fun I hI hl => lt_of_le_of_lt ?_ (H I hI hl)⟩
  apply Finset.sum_le_sum
  intro i hi
  have hp := hI.1 i hi
  rw [uIcc_of_le hT] at hp
  rw [Real.dist_eq,Real.dist_eq]
  exact h _ hp.1 _ hp.2

theorem right_comparison {f g : ℝ → ℝ} {t p q : ℝ}
    (hf : HasDerivAt f p t) (hg : HasDerivAt g q t) (h0 : f t = g t)
    (hle : ∀ᶠ r in 𝓝[>] 0, f (t+r) ≤ g (t+r)) : p ≤ q := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [hle,self_mem_nhdsWithin] with r h1 h2
  have hr : 0 < r := h2
  dsimp
  rw [h0]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) (inv_nonneg.mpr hr.le)

def Approx (f S V : ℝ → ℝ) (t a L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r M : ℝ, ∃ E : ℝ → ℝ, r < ε ∧ HasDerivAt E r t ∧
    ∀ᶠ h in 𝓝[>] 0, f (t+h) ≤ f t + (S (t+h) - S t) +
        h * (a * L + r) + (E (t+h) - E t) + h * M * (V (t+h) - V t)

theorem deriv_bound {f S V : ℝ → ℝ} {t a L : ℝ}
    (hf : DifferentiableAt ℝ f t) (hS : DifferentiableAt ℝ S t)
    (hV : DifferentiableAt ℝ V t) (h : Approx f S V t a L) :
    deriv f t ≤ deriv S t + a * L := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r,M,E,hr,he,hcomp⟩ := h (ε/2) (by positivity)
  have ht := (hasDerivAt_id' t).sub_const t
  have hu := ((((hS.hasDerivAt.sub_const (S t)).const_add (f t)).add
    (ht.mul_const (a * L + r))).add (he.sub_const (E t))).add
    ((ht.mul_const M).mul (hV.hasDerivAt.sub_const (V t)))
  apply le_trans (right_comparison hf.hasDerivAt hu (by simp) ?_)
  · linarith
  · filter_upwards [hcomp] with h hh
    simpa using hh

theorem Dcontrol {T : ℝ} (hT : 0 ≤ T) {f S V Q : ℝ → ℝ} {a : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hS : AbsolutelyContinuousOnInterval S 0 T) (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hQ : AbsolutelyContinuousOnInterval Q 0 T)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), Approx f S V t a (deriv Q t)) :
    f T - f 0 ≤ S T - S 0 + a * (Q T - Q 0) := by
  have hb := hS.add (hQ.const_mul a)
  have hh : deriv f ≤ᵐ[volume.restrict (Icc 0 T)] deriv (S + fun t => a * Q t) := by
    filter_upwards [h,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_of_ae hS.ae_differentiableAt,ae_restrict_of_ae hV.ae_differentiableAt,
      ae_restrict_of_ae hQ.ae_differentiableAt] with t hh ht h1 h2 h3 h4
    rw [← uIcc_of_le hT] at ht
    rw [((h2 ht).hasDerivAt.add ((h4 ht).hasDerivAt.const_mul a)).deriv]
    exact deriv_bound (h1 ht) (h2 ht) (h3 ht) hh
  have hle := intervalIntegral.integral_mono_ae_restrict hT hf.intervalIntegrable_deriv
    hb.intervalIntegrable_deriv hh
  rw [hf.integral_deriv_eq_sub,hb.integral_deriv_eq_sub] at hle
  dsimp at hle
  linarith

section MeasureCurve
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ ν : ℝ → Measure X) [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]

def diff (φ : X → ℝ) (t : ℝ) := (∫ x, φ x ∂μ t) - ∫ x, φ x ∂ν t

omit [∀ t, IsProbabilityMeasure (ν t)] in
theorem dual_ac {T a b : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {G : ℝ → ℝ} (hG : AbsolutelyContinuousOnInterval G 0 T)
    (h : ∀ (φ : X → ℝ), Test (lc a b) φ → ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      |diff μ ν φ x - diff μ ν φ y| ≤ |G x - G y|) :
    AbsolutelyContinuousOnInterval (fun t => D a b (μ t) (ν t)) 0 T := by
  have h1 (x : ℝ) (hx : x ∈ Icc 0 T) (y : ℝ) (hy : y ∈ Icc 0 T) :
      D a b (μ x) (ν x) ≤ D a b (μ y) (ν y) + |G x - G y| := by
    apply D_le ha hb
    intro φ hφ
    have hq : diff μ ν φ y ≤ D a b (μ y) (ν y) := test_le ha hb hφ
    change diff μ ν φ x ≤ _
    linarith [(abs_le.mp (h φ hφ x hx y hy)).2]
  apply ac_domination hT hG
  intro x hx y hy
  have h2 := h1 y hy x hx
  rw [abs_sub_comm (G y) (G x)] at h2
  rw [abs_le]
  constructor <;> linarith [h1 x hx y hy]

theorem dual_to_test {T : ℝ} (hT : 0 ≤ T) (heq : μ 0 = ν 0) {S V Q : ℝ → ℝ}
    (hS : AbsolutelyContinuousOnInterval S 0 T) (hV : AbsolutelyContinuousOnInterval V 0 T)
    (hQ : AbsolutelyContinuousOnInterval Q 0 T)
    (hdom : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b → ∃ G : ℝ → ℝ,
      AbsolutelyContinuousOnInterval G 0 T ∧
      ∀ (φ : X → ℝ), Test (lc a b) φ → ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
        |diff μ ν φ x - diff μ ν φ y| ≤ |G x - G y|)
    (h : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 ≤ b → ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Approx (fun u => D a b (μ u) (ν u)) S V t a (deriv Q t))
    {φ : X → ℝ} (hp : ∀ x, 0 ≤ φ x) (hu : ∀ x, φ x ≤ 1)
    {M : ℝ≥0} (hl : LipschitzWith M φ) :
    diff μ ν φ T ≤ S T - S 0 := by
  apply recover_test (R := Q T - Q 0) _ hp hu hl
  intro a ha b hb
  obtain ⟨G,hG,hδ⟩ := hdom a ha b hb
  have hr := Dcontrol hT (dual_ac μ ν hT ha.le hb hG hδ) hS hV hQ (h a ha b hb)
  rw [heq,D_zero ha.le hb,sub_zero] at hr
  exact hr

end MeasureCurve

end KineticRiesz.Impl.LaneA.WeakEnvelope
