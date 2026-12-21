module
public import KineticRiesz.Ext.KRField.Transfer
public import Mathlib.MeasureTheory.Measure.Tight

/-! Uniform tightness from eventual tightness and transfer along contiguous laws. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

variable {E : Type} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]

theorem tight_of_eventual (ν : ℕ → Measure E) [∀ N, IsFiniteMeasure (ν N)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ᶠ N in atTop, ν N Kᶜ ≤ ε) :
    IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hN⟩ := h ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp hN
  have ht (N : ℕ) : ∃ L : Set E, IsCompact L ∧ ν N Lᶜ ≤ ε := by
    obtain ⟨L,hL,hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := ν N)) ε hε
    exact ⟨L,hL,hm _ (mem_singleton _)⟩
  choose L hL hm using ht
  refine ⟨K ∪ ⋃ i ∈ Iic n, L i, hK.union ((finite_Iic n).isCompact_biUnion
    (fun i _ => hL i)),?_⟩
  rintro _ ⟨N,rfl⟩
  rcases le_total n N with hle | hle
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hn N hle)
  · exact (measure_mono (compl_subset_compl.mpr ((subset_iUnion₂_of_subset N hle
      (Subset.refl _)).trans subset_union_right))).trans (hm N)

theorem tight_contiguous {d : ℕ} {Q P : (N : ℕ) → Measure (Config d N)}
    [∀ N, IsFiniteMeasure (Q N)] (hc : ContiguousTo Q P)
    (g : (N : ℕ) → Config d N → E) (hg : ∀ N, Measurable (g N))
    (ht : IsTightMeasureSet (range fun N => (P N).map (g N))) :
    IsTightMeasureSet (range fun N => (Q N).map (g N)) := by
  apply tight_of_eventual
  intro ε hε
  let b := fun k : ℕ => ENNReal.ofReal (1 / ((k:ℝ)+1))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose K hK hp using fun k =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (b k) (by dsimp only [b]; positivity)
  let A := fun k N => g N ⁻¹' (K k)ᶜ
  have hA (k N : ℕ) : MeasurableSet (A k N) :=
    (hK k).measurableSet.compl.preimage (hg N)
  have hm (k : ℕ) : ∀ᶠ N in atTop, P N (A k N) ≤ b k := by
    refine Eventually.of_forall fun N => ?_
    have hh := hp k _ (mem_range_self N)
    change (P N).map (g N) (K k)ᶜ ≤ b k at hh
    rwa [Measure.map_apply (hg N) (hK k).measurableSet.compl] at hh
  obtain ⟨k,hk⟩ := (contiguous_transfer hc A hA hb hm hε).exists
  refine ⟨K k,hK k,?_⟩
  filter_upwards [hk] with N hN
  rw [Measure.map_apply (hg N) (hK k).measurableSet.compl]
  exact hN.le

#print axioms tight_contiguous
end KineticRiesz.Pro.Fluct
