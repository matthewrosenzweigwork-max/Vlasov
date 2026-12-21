module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


theorem exists_span_approx [TopologicalSpace.SeparableSpace E]
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → E} (hg : StronglyMeasurable g) {b : ℝ} (hb : ∀ x, ‖g x‖ ≤ b)
    {a : ℝ} (ha : 0 < a) :
    ∃ (V : Submodule ℂ E) (_ : FiniteDimensional ℂ V),
      ∫ x, ‖g x - V.starProjection (g x)‖ ^ 2 ∂μ < a := by
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq E
  let V (n : ℕ) := Submodule.span ℂ (v '' Iic n)
  have hV (n : ℕ) : FiniteDimensional ℂ (V n) :=
    FiniteDimensional.span_of_finite ℂ ((finite_Iic n).image v)
  have he (y : E) : Tendsto (fun n => ‖y - (V n).starProjection y‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hv y ε hε
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
    have hmem : v k ∈ V n := Submodule.subset_span (mem_image_of_mem v hn)
    exact (infDist_le_dist_of_mem hmem).trans_lt hk
  have ht : Tendsto (fun n => ∫ x, ‖g x - (V n).starProjection (g x)‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => b^2) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun n =>
        ((hg.sub ((V n).starProjection.continuous.comp_stronglyMeasurable hg)).norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ‖g x - (V n).starProjection (g x)‖ ≤ ‖g x‖ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact Submodule.norm_starProjection_apply_le _ _
      exact pow_le_pow_left₀ (norm_nonneg _) (hle.trans (hb x)) _
    · exact Eventually.of_forall fun x => by simpa using (he (g x)).pow 2
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  exact ⟨V n,hV n,hn⟩

#print axioms exists_span_approx
end KineticRiesz.Pro.Fluct
