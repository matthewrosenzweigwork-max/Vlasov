module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.T8

theorem char_gaussian (v : ℝ≥0) (a : ℝ) :
    charFun (gaussianReal 0 v) a = (Real.exp (-((v : ℝ) * a ^ 2 / 2)) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  simp

/-- A limit of centered real Gaussian laws is centered Gaussian, including the zero
variance case. Recover variance from the modulus at one nonzero frequency near zero. -/
theorem gaussianReal_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℕ → ℝ≥0}
    (hc : ∀ a : ℝ, Tendsto (fun n => charFun (gaussianReal 0 (v n)) a) atTop
      (𝓝 (charFun μ a))) :
    ∃ w : ℝ≥0, μ = gaussianReal 0 w := by
  have hz : charFun μ 0 ≠ 0 := by simp [charFun_zero]
  have hcont : Continuous (charFun μ) := by fun_prop
  have he : ∀ᶠ a in 𝓝[≠] (0 : ℝ), charFun μ a ≠ 0 :=
    (hcont.continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hne⟩ := (he.and self_mem_nhdsWithin).exists
  have ha0 : a ≠ 0 := hne
  let c := (-2 : ℝ) * Real.log ‖charFun μ a‖ / a^2
  have hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 c) := by
    have ht := (((hc a).norm.log (norm_ne_zero_iff.mpr ha)).const_mul (-2)).div_const (a^2)
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [char_gaussian, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
  let w : ℝ≥0 := ⟨c, ge_of_tendsto' hv fun n => (v n).2⟩
  refine ⟨w, Measure.ext_of_charFun (funext fun t => tendsto_nhds_unique (hc t) ?_)⟩
  simp only [char_gaussian]
  have hφ : Continuous (fun x : ℝ => (Real.exp (-(x * t^2 / 2)) : ℂ)) := by fun_prop
  exact (hφ.tendsto c).comp hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Scalar projections determine centered Gaussianity. -/
theorem gaussian_of_projections {μ : Measure E}
    (h : ∀ L : StrongDual ℝ E, ∃ v : ℝ≥0, μ.map L = gaussianReal 0 v) :
    IsGaussian μ ∧ ∀ L : StrongDual ℝ E, ∫ x, L x ∂μ = 0 := by
  refine ⟨isGaussian_of_map_eq_gaussianReal (fun L => ⟨0, h L⟩), ?_⟩
  intro L
  obtain ⟨v, hv⟩ := h L
  have he : (∫ x, x ∂μ.map L) = ∫ x, L x ∂μ :=
    integral_map L.continuous.aemeasurable continuous_id.aestronglyMeasurable
  rw [← he, hv, integral_id_gaussianReal]

/-- Weak limits on a normed space. The convergence of characteristic functions is used
only for the one-dimensional projections. -/
theorem gaussian_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : Ω → E}
    (ht : TendstoInDistribution X atTop Y (fun _ => P) P)
    (hg : ∀ n, IsGaussian (P.map (X n)) ∧
      ∀ L : StrongDual ℝ E, ∫ x, L x ∂P.map (X n) = 0) :
    IsGaussian (P.map Y) ∧ ∀ L : StrongDual ℝ E, ∫ x, L x ∂P.map Y = 0 := by
  refine gaussian_of_projections fun L => ?_
  have he : ∀ n, ∃ v : ℝ≥0, (P.map (X n)).map L = gaussianReal 0 v := by
    intro n
    obtain ⟨hg₁,hg₂⟩ := hg n
    have h := hg₁.map_eq_gaussianReal L
    rw [hg₂ L] at h
    exact ⟨_,h⟩
  choose v hv using he
  have : IsProbabilityMeasure (P.map Y) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit MeasurableSet.univ, preimage_univ, measure_univ]
  refine gaussianReal_limit (v := v) fun t => ?_
  have hk := (ht.continuous_comp L.continuous).tendsto_charFun t
  simp_rw [← hv]
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable ht.aemeasurable_limit]
  refine hk.congr' (Eventually.of_forall fun n => ?_)
  simp only [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable (ht.forall_aemeasurable n)]

#print axioms gaussian_limit
end KineticRiesz.Pro.T8
