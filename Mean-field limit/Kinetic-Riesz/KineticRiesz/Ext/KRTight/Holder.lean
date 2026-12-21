module
public import KineticRiesz.Ext.KRTight.Ascoli
public import KineticRiesz.Ext.KRTight.Eventual
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Tightness in path space from the marginals and a Hölder estimate in probability. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

theorem path_tight_of_holder {I E : Type} [MetricSpace I] [CompactSpace I] [Nonempty I]
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    {Q : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (Q N)]
    {X : (N : ℕ) → Ω N → C(I,E)} (hm : ∀ N, Measurable (X N))
    (ht : ∀ t : I, IsTightMeasureSet (range fun N => (Q N).map fun ω => X N ω t))
    {γ : ℝ} (hγ : 0 < γ)
    (hmod : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ N in atTop,
      Q N {ω | ¬ ∀ t s, dist (X N ω t) (X N ω s) ^ 2 ≤ M * dist t s ^ γ} ≤ ε) :
    IsTightMeasureSet (range fun N => (Q N).map (X N)) := by
  obtain ⟨t,hd⟩ := TopologicalSpace.exists_dense_seq I
  apply tight_of_eventual
  intro ε hε
  have he : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M,hM⟩ := hmod _ he
  obtain ⟨b,hb,hs⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ℕ
  choose L hL hp using fun k =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht (t k)) (b k) (hb k)
  have hK := compact_holder_constraints hd L hL hγ M
  refine ⟨_,hK,?_⟩
  filter_upwards [hM] with N hN
  rw [Measure.map_apply (hm N) hK.measurableSet.compl]
  let B : ℕ → Set (Ω N) := fun k => {ω | X N ω (t k) ∉ L k}
  have hB (k : ℕ) : Q N (B k) ≤ b k := by
    have hh : ((Q N).map fun ω => X N ω (t k)) (L k)ᶜ ≤ b k := hp k _ (mem_range_self N)
    have hc : Measurable (fun ω => X N ω (t k)) :=
      (continuous_eval_const _).measurable.comp (hm N)
    rwa [Measure.map_apply hc (hL k).measurableSet.compl] at hh
  have hi : Q N (⋃ k, B k) ≤ ε / 2 :=
    (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hB).trans hs.le)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hi hN).trans (by rw [ENNReal.add_halves])))
  intro ω hω
  refine or_iff_not_imp_left.mpr fun hω' hmod' => ?_
  exact hω ⟨fun k => Classical.byContradiction fun hk => hω' (mem_iUnion.mpr ⟨k,hk⟩), hmod'⟩

#print axioms path_tight_of_holder
end KineticRiesz.Pro.Fluct
