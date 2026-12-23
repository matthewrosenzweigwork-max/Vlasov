module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology 

/-- Uniform convergence passes the Bochner time integral and its integrability together.
This formulation allows finitely many arbitrary unadmitted approximation fields. -/
theorem interval_limit_of_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t) {F : ℕ → ℝ → E} {G : ℝ → E}
    (hI : ∀ᶠ j in atTop, IntervalIntegrable (F j) volume 0 t)
    (hF : TendstoUniformlyOn F G atTop (Icc 0 t)) :
    IntervalIntegrable G volume 0 t ∧
      Tendsto (fun j => ∫ u in (0 : ℝ)..t, F j u) atTop (𝓝 (∫ u in (0 : ℝ)..t, G u)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hi : ∀ᶠ j in atTop, Integrable (F j) μ :=
    hI.mono fun _ hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hj
  have hff : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ u ∈ Icc 0 t, ‖F j u - G u‖ ≤ ε := by
    intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hF
    refine (hF ε hε).mono fun j hj u hu => ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hj u hu).le
  let A := fun j => if Integrable (F j) μ then F j else 0
  have hA : ∀ j, Integrable (A j) μ := by
    intro j
    by_cases hj : Integrable (F j) μ
    · simpa only [A, ite_eq_left hj] using hj
    · simp only [A, ite_eq_right hj, integrable_zero]
  have ha : ∀ᵐ u ∂μ, Tendsto (fun j => A j u) atTop (𝓝 (G u)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu => ?_
    have eqA : (fun j => F j u) =ᶠ[atTop] (fun j => A j u) := hi.mono fun j hj => by simp [A, hj]
    exact (hF.tendsto_at (show u ∈ Icc 0 t from Ioc_subset_Icc_self hu)).congr' eqA
  have hGm := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hA j).aestronglyMeasurable) ha
  obtain ⟨j₀, hI0, hnear⟩ := (hi.and (hff 1 one_pos)).exists
  have hdom : Integrable (fun u => ‖F j₀ u‖ + 1) μ :=
    hI0.norm.add (integrable_const _)
  have hG : Integrable G μ := by
    apply hdom.mono' hGm
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun u hu => ?_
    have hz := hnear u (Ioc_subset_Icc_self hu)
    exact (norm_le_norm_add_norm_sub' (G u) (F j₀ u)).trans (by rw [norm_sub_rev]; linarith)
  have hG' := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hG
  refine ⟨hG', Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  let η := ε / (2 * (t + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine eventually_atTop.1 ((hI.and (hff η hη)).mono fun j hj => ?_)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hj.1 hG']
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => hj.2 u ?_)).trans_lt ?_
  · rw [uIoc_of_le ht] at hu
    exact Ioc_subset_Icc_self hu
  · rw [sub_zero, abs_of_nonneg ht]
    dsimp [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

end KineticRiesz.Impl.LaneF.ContinuumUltra
