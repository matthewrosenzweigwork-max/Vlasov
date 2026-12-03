import Mathlib
import HRS.Stochastic.SDE

/-!
# Joint measurability of the noise-path flow and of its inverse
(supporting estimate `hier_smooth_regularity`, G_N existence; manuscript the corresponding source passage)

Source (the corresponding source passage): "The density given the noise history is the transported initial density."  To
average the transported density over the noise, `(ω, z) ↦ G₀(Ψ^{W(ω)}_s z)` must be jointly
measurable.

* `measurable_picardIter_param`, `measurable_picardLim_param`: for a Lipschitz drift and a
  parametrized family of continuous noise paths `w θ` whose coordinates are measurable in `θ`,
  and a measurable initial point `y θ`, the Picard limit (the global path solution,
  `HRS.isPathSolution_picardLim`) at each time is measurable in `θ`.  Applied on `Θ × E` this gives
  joint measurability of the forward flow `(θ, y₀) ↦ Φ_θ(y₀)`.
* `measurable_uncurry_inverse`: if `(θ, y) ↦ Φ θ y` is jointly measurable and each `Φ θ` is a
  homeomorphism of a finite-dimensional space with inverse `Ψ θ`, then `(θ, z) ↦ Ψ θ z` is jointly
  measurable (via `z ∈ Φ_θ(K) ↔ infEDist z (Φ_θ(D)) = 0` for compact `K` with countable dense
  `D ⊆ K`, and Carathéodory).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Θ : Type*} [MeasurableSpace Θ]

theorem measurable_addNoise_param (σ : ι → E) {w : Θ → ℝ≥0 → ι → ℝ}
    (hwm : ∀ t, Measurable fun θ => w θ t) (t : ℝ) :
    Measurable fun θ => HRS.addNoise σ (w θ) t := by
  unfold HRS.addNoise
  exact Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp (hwm _)).smul_const _

/-- Measurability of the Picard iterates in a parameter. -/
theorem measurable_picardIter_param (b : ℝ → E → E) (hb : HRS.IsLipschitzDrift b) (σ : ι → E)
    {w : Θ → ℝ≥0 → ι → ℝ} (hwc : ∀ θ, Continuous (w θ)) (hwm : ∀ t, Measurable fun θ => w θ t)
    {y : Θ → E} (hy : Measurable y) (n : ℕ) :
    ∀ t : ℝ, Measurable fun θ => HRS.picardIter b σ (w θ) (y θ) n t := by
  induction n with
  | zero =>
    intro t
    simp only [HRS.picardIter]
    exact hy.add (measurable_addNoise_param σ hwm t)
  | succ n ih =>
    intro t
    simp only [HRS.picardIter]
    refine (hy.add ?_).add (measurable_addNoise_param σ hwm t)
    rcases le_or_gt t 0 with ht | ht
    · have : ∀ θ, ∫ s in (0:ℝ)..max t 0, b (max s 0)
          (HRS.picardIter b σ (w θ) (y θ) n s) = 0 := by
        intro θ; rw [max_eq_right ht]; simp
      simp only [this]; exact measurable_const
    · let G : ℝ → Θ → E := fun s θ => b (max s 0) (HRS.picardIter b σ (w θ) (y θ) n s)
      have hG : ∀ s, Measurable (G s) := fun s =>
        (hb.continuous_slice s).measurable.comp (ih s)
      have hc : ∀ θ, Continuous fun s => G s θ := fun θ =>
        HRS.continuous_bpos_comp b hb (HRS.continuous_picardIter b hb σ (hwc θ) (y θ) n)
      have h := HRS.measurable_intervalIntegral_of_continuous G hG hc ht.le
      rw [max_eq_left ht.le]
      exact h

/-- **Measurability of the global path solution in a parameter.** -/
theorem measurable_picardLim_param (b : ℝ → E → E) (hb : HRS.IsLipschitzDrift b) (σ : ι → E)
    {w : Θ → ℝ≥0 → ι → ℝ} (hwc : ∀ θ, Continuous (w θ)) (hwm : ∀ t, Measurable fun θ => w θ t)
    {y : Θ → E} (hy : Measurable y) (t : ℝ) :
    Measurable fun θ => HRS.picardLim b σ (w θ) (y θ) t :=
  measurable_of_tendsto_metrizable (fun n => measurable_picardIter_param b hb σ hwc hwm hy n t)
    (tendsto_pi_nhds.2 fun θ => HRS.tendsto_picardIter b hb σ (hwc θ) (y θ) t)

/-- **Joint measurability of the forward flow** `(θ, y₀) ↦ Φ^{w θ}_t(y₀)`. -/
theorem measurable_picardLim_uncurry (b : ℝ → E → E) (hb : HRS.IsLipschitzDrift b) (σ : ι → E)
    {w : Θ → ℝ≥0 → ι → ℝ} (hwc : ∀ θ, Continuous (w θ)) (hwm : ∀ t, Measurable fun θ => w θ t)
    (t : ℝ) : Measurable fun p : Θ × E => HRS.picardLim b σ (w p.1) p.2 t :=
  measurable_picardLim_param (Θ := Θ × E) (w := fun p => w p.1) b hb σ (fun p => hwc p.1)
    (fun s => (hwm s).comp measurable_fst) measurable_snd t

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a homeomorphism-like `Φ` with inverse `Ψ` and compact `K`, membership `Ψ z ∈ K` is
`infEDist z (Φ '' D) = 0` for any `D ⊆ K` dense in `K`. -/
theorem inv_mem_iff_infEDist {Φ Ψ : E → E} (hΦ : Continuous Φ) (hΦΨ : ∀ z, Φ (Ψ z) = z)
    (hΨΦ : ∀ y, Ψ (Φ y) = y) {K D : Set E} (hK : IsCompact K) (hDK : D ⊆ K)
    (hKD : K ⊆ closure D) (z : E) : Ψ z ∈ K ↔ Metric.infEDist z (Φ '' D) = 0 := by
  rw [← Metric.mem_closure_iff_infEDist_zero]
  have hcl : closure (Φ '' D) = Φ '' K := by
    refine le_antisymm ?_ ?_
    · exact (hK.image hΦ).isClosed.closure_subset_iff.2 (image_mono hDK)
    · exact (image_mono hKD).trans (image_closure_subset_closure_image hΦ)
  rw [hcl]
  constructor
  · intro h; exact ⟨Ψ z, h, hΦΨ z⟩
  · rintro ⟨y, hy, rfl⟩; rwa [hΨΦ]

/-- **Joint measurability of the inverse flow.** -/
theorem measurable_uncurry_inverse {Φ Ψ : Θ → E → E} (hΦm : Measurable (uncurry Φ))
    (hΦc : ∀ θ, Continuous (Φ θ)) (hΨc : ∀ θ, Continuous (Ψ θ))
    (hΦΨ : ∀ θ z, Φ θ (Ψ θ z) = z) (hΨΦ : ∀ θ y, Ψ θ (Φ θ y) = y) :
    Measurable (uncurry Ψ) := by
  have hcompact : ∀ K : Set E, IsCompact K → ∀ z, MeasurableSet {θ | Ψ θ z ∈ K} := by
    intro K hK z
    obtain ⟨D, hDK, hDc, hKD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
    have e : {θ | Ψ θ z ∈ K} = {θ | Metric.infEDist z (Φ θ '' D) = 0} := by
      ext θ
      exact inv_mem_iff_infEDist (hΦc θ) (hΦΨ θ) (hΨΦ θ) hK hDK hKD z
    rw [e]
    refine measurableSet_eq_fun ?_ measurable_const
    have : (fun θ => Metric.infEDist z (Φ θ '' D)) = fun θ => ⨅ d ∈ D, edist z (Φ θ d) := by
      funext θ; simp only [Metric.infEDist, iInf_image]
    rw [this]
    refine Measurable.biInf D hDc fun d _ => measurable_const.edist ?_
    exact hΦm.comp (measurable_id.prodMk measurable_const)
  have hz : ∀ z, Measurable fun θ => Ψ θ z := by
    intro z
    refine measurable_of_isClosed fun C hC => ?_
    have e : (fun θ => Ψ θ z) ⁻¹' C =
        ⋃ n : ℕ, {θ | Ψ θ z ∈ C ∩ Metric.closedBall 0 n} := by
      ext θ
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_ge ‖Ψ θ z‖
        exact ⟨n, h, hn⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      hcompact _ ((isCompact_closedBall 0 _).inter_left hC) z
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun z θ => Ψ θ z)
    (fun θ => hΨc θ) hz
  exact h.comp measurable_swap

end TerminalFieldCoulomb.Hierarchy
