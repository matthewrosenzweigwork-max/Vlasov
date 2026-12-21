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
variable {E : Type} [MetricSpace E] [CompleteSpace E]

/-- Approximating with arbitrarily high probability and at every scale by compact sets
gives a common compact set capturing arbitrarily high probability. -/
theorem tight_of_compact_approx [MeasurableSpace E] {S : Set (Measure E)}
    (h : ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∃ K F : Set E, IsClosed K ∧ IsCompact F ∧
      (∀ x ∈ K, ∃ y ∈ F, dist x y ≤ δ) ∧ (∀ μ ∈ S, μ Kᶜ ≤ ENNReal.ofReal ε)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  let δ := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K F hK hF hd hμ using fun k => h (δ k) (e k) (by dsimp [δ]; positivity)
    (by exact_mod_cast he k)
  refine ⟨⋂ k, K k, TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter hK), ?_⟩
  · rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨k,hk⟩ := (hδ.eventually (gt_mem_nhds (half_pos hr))).exists
    obtain ⟨s,hs,hs'⟩ := Metric.totallyBounded_iff.mp (hF k).totallyBounded _ (half_pos hr)
    refine ⟨s,hs,?_⟩
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hd k x (mem_iInter.mp hx k)
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hs' hy)
    refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
    exact (dist_triangle x y z).trans_lt ((add_lt_add (hxy.trans_lt hk)
      (mem_ball.mp hyz)).trans_eq (add_halves r))
  · intro μ hm
    rw [compl_iInter]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k => ?_).trans hes.le)
    simpa using hμ k μ hm

#print axioms tight_of_compact_approx
end KineticRiesz.Pro.Fluct
