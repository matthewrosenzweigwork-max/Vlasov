module
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged

variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {S : ℕ → Type} [∀ n, MeasurableSpace (S n)]
  {Q : (n : ℕ) → Measure (S n)} [∀ n, IsProbabilityMeasure (Q n)]

theorem norm_bounded {X : (n : ℕ) → S n → E} {Y : Ω → E}
    (ht : TendstoInDistribution X atTop Y Q P) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, Q n {x | B ≤ ‖X n x‖} ≤ ε := by
  let U (n : ℕ) := {x : E | (n:ℝ) ≤ ‖x‖}
  have hc n : IsClosed (U n) := isClosed_le continuous_const continuous_norm
  have ha : Antitone U := by
    intro i j hij x hx
    exact (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij).trans hx
  have h0 : (⋂ n, U n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact hn.not_ge (mem_iInter.mp hx n)
  have hh := tendsto_measure_iInter_atTop (μ := P.map Y) (fun i => (hc i).measurableSet.nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at hh
  obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop 0).and (hh.eventually_lt_const he)).exists
  refine ⟨n,by positivity,?_⟩
  have hs := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht.tendsto (hc n)
  change limsup (fun i => (Q i).map (X i) (U n)) atTop ≤ (P.map Y) (U n) at hs
  filter_upwards [eventually_lt_of_limsup_lt (hs.trans_lt hb)] with i hi
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable i) (hc n).measurableSet] at hi
  exact hi.le

#print axioms norm_bounded
end KineticRiesz.Pro.Tagged
