module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

/-- Upper domination of pushed measures is closed under uniform displacement convergence.
No inverse map or differentiability of the limiting map is required. -/
theorem map_le_of_uniform {α β : Type*} [MeasurableSpace α] [MetricSpace β] [ProperSpace β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasureOnCompacts ν] [ν.OuterRegular] [SecondCountableTopology β]
    {X : α → β} (hX : Measurable X)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ X' : α → β, Measurable X' ∧ μ.map X' ≤ ν ∧
      ∀ z, dist (X' z) (X z) ≤ ε) :
    μ.map X ≤ ν := by
  have hsmall : ∀ K : Set β, IsCompact K → μ.map X K ≤ ν K := by
    intro K hK
    have hle : ∀ ε : ℝ, 0 < ε → μ.map X K ≤ ν (cthickening ε K) := by
      intro ε he
      obtain ⟨X', hX', hν, hε⟩ := happ ε he
      rw [Measure.map_apply hX hK.isClosed.measurableSet]
      calc μ (X ⁻¹' K) ≤ μ (X' ⁻¹' cthickening ε K) := by
            apply measure_mono
            intro z hz
            exact mem_cthickening_of_dist_le _ _ _ _ hz (hε z)
        _ = μ.map X' (cthickening ε K) := (Measure.map_apply hX' isClosed_cthickening.measurableSet).symm
        _ ≤ ν (cthickening ε K) := hν _
    have ht : Tendsto (fun ε => ν (cthickening ε K)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (ν K)) :=
      (tendsto_measure_cthickening_of_isCompact hK).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (he : ε ∈ Ioi (0 : ℝ)) => hle ε he)
  have hopen : ∀ U : Set β, IsOpen U → μ.map X U ≤ ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact]
    exact iSup₂_le fun K hKU => iSup_le fun hK => (hsmall K hK).trans (measure_mono hKU)
  intro A
  rw [Set.measure_eq_iInf_isOpen A ν]
  exact le_iInf₂ fun U hAU => le_iInf fun hU => (measure_mono hAU).trans (hopen U hU)

/-- A uniformly Cauchy family on a subset has a uniform limit that is continuous there if
the approximants are eventually continuous there. The approximants need not be bounded. -/
theorem exists_continuousOn_of_uniformCauchy {α β : Type*} [TopologicalSpace α] [MetricSpace β]
    [CompleteSpace β] {A : Set α} {F : ℕ → α → β}
    (hc : ∀ᶠ j in atTop, ContinuousOn (F j) A)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ i ≥ n, ∀ j ≥ n, ∀ z ∈ A, dist (F i z) (F j z) ≤ ε) :
    ∃ f : α → β, ContinuousOn f A ∧ TendstoUniformlyOn F f atTop A := by
  classical
  have hcau : ∀ z ∈ A, CauchySeq (fun j => F j z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := hC (ε / 2) (by positivity)
    exact ⟨n, fun i hi j hj => (hn i hi j hj z hz).trans_lt (half_lt_self hε)⟩
  have hex : ∀ z, ∃ b, z ∈ A → Tendsto (fun j => F j z) atTop (𝓝 b) := by
    intro z
    by_cases hz : z ∈ A
    · obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hcau z hz)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨F 0 z, fun h => (hz h).elim⟩
  choose f hf using hex
  have hu : TendstoUniformlyOn F f atTop A := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := hC (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop n] with i hi z hz
    have he := (hf z hz).dist (tendsto_const_nhds (x := F i z))
    have hlim : dist (f z) (F i z) ≤ ε / 2 := le_of_tendsto he
      ((eventually_ge_atTop n).mono fun j hj => hn j hj i hi z hz)
    exact hlim.trans_lt (half_lt_self hε)
  exact ⟨f, hu.continuousOn hc.frequently, hu⟩

end KineticRiesz.Impl.LaneF.ContinuumUltra
