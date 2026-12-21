module
public import KineticRiesz.Ext.KRTight.Position
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct

/-! Metric-valued convergence in probability for a Cauchy family. The same argument
applies to the radius parameter and the dyadic index. -/
theorem cauchy_in_probability {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ι : Type} [LinearOrder ι] [Nonempty ι]
    [(atTop : Filter ι).IsCountablyGenerated] (F : ι → Ω → E)
    (hm : ∀ᶠ R in atTop, AEMeasurable (F R) P)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ R₀ : ι, ∀ R ≥ R₀, ∀ S ≥ R₀,
      P {ω | ε ≤ dist (F R ω) (F S ω)} ≤ δ) :
    ∃ Y : Ω → E, AEMeasurable Y P ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun R => P {ω | ε ≤ dist (F R ω) (Y ω)}) atTop (𝓝 0) := by
  classical
  let b (n : ℕ) := ((1:ℝ)/2)^n
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  choose R hR using fun n => hc (b n) (hb n) (ENNReal.ofReal (b n)) (ENNReal.ofReal_pos.mpr (hb n))
  obtain ⟨a,ha⟩ := eventually_atTop.1 hm
  obtain ⟨u,hu⟩ := (atTop : Filter ι).exists_seq_tendsto
  let r (n : ℕ) := max (max a (u n)) (max (R n) (R (n-1)))
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (le_max_left _ _)) hu
  have hfm (n : ℕ) : AEStronglyMeasurable (F (r n)) P :=
    (ha _ ((le_max_left _ _).trans (le_max_left _ _))).aestronglyMeasurable
  let S (n : ℕ) := {ω | b n ≤ dist (F (r n) ω) (F (r (n+1)) ω)}
  have hS : (∑' n, P (S n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum
      (show ∀ n, P (S n) ≤ ENNReal.ofReal (b n) from fun n =>
        hR n (r n) ((le_max_left _ _).trans (le_max_right _ _)) (r (n+1))
          ((le_max_right _ _).trans (le_max_right _ _))))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hb n).le) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hC : ∀ᵐ ω ∂P, CauchySeq (fun n => F (r n) ω) := by
    filter_upwards [ae_eventually_notMem hS] with ω hω
    apply cauchySeq_of_summable_dist
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hω] with n hn
    rw [Real.norm_of_nonneg dist_nonneg]
    exact (not_le.mp hn).le
  let Y (ω : Ω) := if h : CauchySeq (fun n => F (r n) ω) then
    Classical.choose (cauchySeq_tendsto_of_complete h) else F a ω
  have hY : ∀ᵐ ω ∂P, Tendsto (fun n => F (r n) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hC] with ω hω
    rw [show Y ω = _ from dite_eq_left hω]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete hω)
  have hμ := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_ae hfm hY)
  refine ⟨Y, (aestronglyMeasurable_of_tendsto_ae _ hfm hY).aemeasurable, fun ε hε => ?_⟩
  refine ENNReal.tendsto_atTop_zero.mpr fun δ hδ => ?_
  have hp : 0 < δ/2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨r₀, h₀⟩ := hc (ε/2) (by positivity) (δ/2) hp
  obtain ⟨n, hn, hn'⟩ := ((hr.eventually (eventually_ge_atTop r₀)).and
    ((hμ (ε/2) (by positivity)).eventually (gt_mem_nhds hp))).exists
  refine ⟨r₀, fun t ht => ?_⟩
  have hsub : {ω | ε ≤ dist (F t ω) (Y ω)} ⊆
      {ω | ε/2 ≤ dist (F t ω) (F (r n) ω)} ∪ {ω | ε/2 ≤ dist (F (r n) ω) (Y ω)} := by
    intro ω hω
    simp only [mem_union,mem_ofPred_eq] at hω ⊢
    by_contra! hf
    linarith [dist_triangle (F t ω) (F (r n) ω) (Y ω)]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (h₀ t ht _ hn) hn'.le).trans (ENNReal.add_halves δ).le))

#print axioms cauchy_in_probability
end KineticRiesz.Pro.Fluct
