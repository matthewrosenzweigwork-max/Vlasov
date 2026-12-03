import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxPrepTV
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch

/-!
# The mollified launch densities and the prepared-law TV instance (supporting estimate
`approx_convergence`, first clause, instance; manuscript the corresponding source passage, the corresponding source passage; advisory A23 c)

Source. (the corresponding source passage) "smooth compactly supported probability mollifications `f_{0,j}` in the prepared
density and initial mark normalizer". (the corresponding source passage) "At fixed `N, ζ` the prepared initial laws converge
in total variation as `j → ∞`".

Formal content.
* `exists_launch_mollification`: for an admissible `f₀` (C¹_c probability density on `ℝ⁶`) there
  are `f_{0,j} = ρ_j ⋆ f₀` (normed smooth bumps `ρ_j` on `B(0, 1/(j+1)) ⊆ ℝ⁶`) that are smooth,
  admissible (nonnegative, `C¹`, compactly supported, unit mass), supported in a common compact
  ball, bounded by `sup f₀`, and `‖f_{0,j} − f₀‖₁ → 0`.
* `prepared_mass_ge_half`: the deterministic form of `p_N ≥ 1/2` for large `N` (the corresponding source passage):
  `∫ f₀^{⊗N} acceptFactor ≥ 1/2` whenever a standard launch with these parameters exists (every
  consumer works inside one); the launch is used only to read off `p_N` (`acceptProb_eq`,
  `acceptProb_ge_half`). At an arbitrary fixed small `N`, `p_N > 0` can fail (e.g. `f₀`
  concentrated on a tiny ball, so that every configuration has `U ≥ 2R`); the source only uses
  large `N`.
* `approx_prepared_tv`: the prepared laws `G_{N,j} = p_{N,j}⁻¹ f_{0,j}^{⊗N} acceptFactor`
  converge in `L¹` (total variation) to `G_N⁰` for all `N ≥ N₀` (any standard launch present).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal ENNReal Convolution
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep

/-- **Smooth mollifications of the launch density**, converging in `L¹`. -/
theorem exists_launch_mollification {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      (∃ R₀ M : ℝ, ∀ j z, (R₀ < ‖z‖ → fj j z = 0) ∧ |fj j z| ≤ M) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) := by
  obtain ⟨hf0, hfc, hfs, hf1⟩ := hf₀
  have hfcont := hfc.continuous
  have hfi : Integrable f₀ := hfcont.integrable_of_hasCompactSupport hfs
  obtain ⟨Mf, hMf⟩ := hfcont.bounded_above_of_compact_support hfs
  obtain ⟨Rf, hRf⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : Phase)
  have hfz : ∀ z : Phase, Rf < ‖z‖ → f₀ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hRf h; rw [mem_closedBall_zero_iff] at this; linarith
  let φ : ℕ → ContDiffBump (0 : Phase) := fun j =>
    ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith⟩
  have hrOut : ∀ j, (φ j).rOut ≤ 1 := fun j => by
    show 1 / ((j : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hφ : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set ρ : ℕ → Phase → ℝ := fun j => (φ j).normed volume
  set fj : ℕ → Phase → ℝ := fun j => (ρ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀ : Phase → ℝ)
  have hρi : ∀ j, Integrable (ρ j) := fun j => (φ j).integrable_normed
  have hfj_def : ∀ j z, fj j z = ∫ t, ρ j t * f₀ (z - t) := fun j z => by
    simp only [fj, convolution_lsmul, smul_eq_mul]
  have hρz : ∀ j t, ρ j t ≠ 0 → ‖t‖ < 1 := fun j t ht => by
    have : t ∈ Function.support (ρ j) := ht
    rw [(φ j).support_normed_eq, mem_ball_zero_iff] at this
    exact this.trans_le (hrOut j)
  have hbound : ∀ j z, |fj j z| ≤ Mf := fun j z => by
    rw [hfj_def, ← Real.norm_eq_abs]
    calc ‖∫ t, ρ j t * f₀ (z - t)‖ ≤ ∫ t, ρ j t * Mf :=
          norm_integral_le_of_norm_le ((hρi j).mul_const _) (ae_of_all _ fun t => by
            rw [norm_mul, Real.norm_of_nonneg ((φ j).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hMf _) ((φ j).nonneg_normed t))
      _ = Mf := by rw [integral_mul_const, (φ j).integral_normed, one_mul]
  have hsupp : ∀ j z, Rf + 1 < ‖z‖ → fj j z = 0 := fun j z hz => by
    rw [hfj_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    by_cases ht : ρ j t = 0
    · simp [ht]
    · have h1 := hρz j t ht
      have h2 : Rf < ‖z - t‖ := by
        have := norm_sub_norm_le z t
        linarith
      simp [hfz _ h2]
  have : (volume : Measure Phase).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume
  have hcont : ∀ j, Continuous (fj j) := fun j =>
    (φ j).hasCompactSupport_normed.continuous_convolution_left _ (φ j).continuous_normed
      hfi.locallyIntegrable
  have hsmooth : ∀ j, ContDiff ℝ ∞ (fj j) := fun j =>
    (φ j).hasCompactSupport_normed.contDiff_convolution_left _ ((φ j).contDiff_normed (n := ⊤))
      hfi.locallyIntegrable
  refine ⟨fj, fun j => ⟨⟨fun z => ?_, (hsmooth j).of_le (by exact_mod_cast le_top),
    (φ j).hasCompactSupport_normed.convolution _ hfs, ?_⟩, hsmooth j⟩,
    ⟨Rf + 1, Mf, fun j z => ⟨hsupp j z, hbound j z⟩⟩, ?_⟩
  · rw [hfj_def]
    exact integral_nonneg fun t => mul_nonneg ((φ j).nonneg_normed t) (hf0 _)
  · show ∫ z, (ρ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z = 1
    rw [integral_convolution _ (hρi j) hfi, (φ j).integral_normed, hf1]
    simp
  · -- dominated convergence
    have hlim : ∀ z, Tendsto (fun j => |fj j z - f₀ z|) atTop (𝓝 0) := fun z => by
      have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure Phase)) (φ := φ) hφ hfcont z
      have : Tendsto (fun j => fj j z - f₀ z) atTop (𝓝 0) := by
        simpa using h.sub_const (f₀ z)
      simpa using this.abs
    have hint : Integrable ((closedBall (0 : Phase) (Rf + 1)).indicator fun _ => 2 * Mf) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    have h := tendsto_integral_of_dominated_convergence
      ((closedBall (0 : Phase) (Rf + 1)).indicator fun _ => 2 * Mf)
      (fun j => (((hcont j).sub hfcont).abs).aestronglyMeasurable) hint
      (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ hlim)
    · simpa using h
    · rw [Real.norm_eq_abs, abs_abs]
      by_cases hz : z ∈ closedBall (0 : Phase) (Rf + 1)
      · rw [indicator_of_mem hz]
        have := hbound j z
        have := hMf z
        rw [Real.norm_eq_abs] at this
        calc |fj j z - f₀ z| ≤ |fj j z| + |f₀ z| := abs_sub _ _
          _ ≤ 2 * Mf := by linarith
      · rw [indicator_of_notMem hz]
        rw [mem_closedBall_zero_iff, not_le] at hz
        rw [Pi.sub_apply, hsupp j z hz, hfz z (by linarith), sub_zero, abs_zero]

/-- **`p_N ≥ 1/2` for large `N`, deterministic form** (the corresponding source passage): the mass of the unnormalized
prepared density `f₀^{⊗N} acceptFactor` is at least `1/2` for `N ≥ N₀`, `R ≥ 1`, in every setting
where a standard launch exists. -/
theorem prepared_mass_ge_half {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
      ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
        IsStandardLaunch P N f₀ X₀ V₀ W →
        1 / 2 ≤ ∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) := by
  obtain ⟨L₀, hL₀⟩ := acceptProb_ge_half hf₀
  refine ⟨max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨N₀, hN₀⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR Ω _ P _ X₀ V₀ W hlaunch => ?_⟩
  obtain ⟨hprob, -, hlaunch', hξm, hξ, -, hind⟩ := enlarge_launch hlaunch
  have := hprob
  have hhalf := hN₀ η hη χ hχ N hN hN1 R hR _ _ _ _ Prod.snd hlaunch' hξm hξ hind
  have heq := acceptProb_eq (R := R) hf₀ hη hL0 hχ (by linarith) hN1 hlaunch' hξm hξ hind
  rw [measureReal_def, heq] at hhalf
  have hfi : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL0 hχ (by linarith) hN1).continuous
  have hAm : Measurable fun z : Fin N → Phase => acceptFactor χ η R N (fun i => (z i).pos) :=
    hacc_c.measurable.comp (measurable_pi_iff.2 fun i =>
      Comparison.measurable_pos.comp (measurable_pi_apply i))
  have hU : Integrable (fun z : Fin N → Phase =>
      (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) :=
    (Integrable.fintype_prod (f := fun _ => f₀) fun _ => hfi).mul_bdd hAm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (acceptFactor_mem hχ _).1]
        exact (acceptFactor_mem hχ _).2)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hf₀.1 _) (acceptFactor_mem hχ _).1)
    hU.aestronglyMeasurable]
  exact hhalf

/-- **Clause 1 of `approx_convergence`, instance** (the corresponding source passage): with the smooth mollifications
`f_{0,j}` of `exists_launch_mollification`, the prepared laws
`G_{N,j} = p_{N,j}⁻¹ f_{0,j}^{⊗N} acceptFactor` converge to `G_N⁰` in `L¹` (total variation) for
all `N ≥ N₀`, `R ≥ 1` (whenever a standard launch exists, which gives `p_N ≥ 1/2 > 0`). -/
theorem approx_prepared_tv {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) ∧
      ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ N₀ : ℕ, ∀ η : ℝ → ℝ, IsExcessCut η L →
        ∀ χ : ℝ → ℝ, IsAcceptCut χ → ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ R : ℝ, 1 ≤ R →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
          Tendsto (fun j => ∫ z : Fin N → Phase,
            |(∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, fj j (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos)) -
            (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos) /
              (∫ z' : Fin N → Phase, (∏ i, f₀ (z' i)) *
                acceptFactor χ η R N (fun i => (z' i).pos))|)
            atTop (𝓝 0) := by
  obtain ⟨fj, hfj, -, hconv⟩ := exists_launch_mollification hf₀
  obtain ⟨L₀, hL₀⟩ := prepared_mass_ge_half hf₀
  refine ⟨fj, hfj, hconv, max L₀ 0, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨N₀, hN₀⟩ := hL₀ L ((le_max_left _ _).trans hL)
  refine ⟨N₀, fun η hη χ hχ N hN hN1 R hR Ω _ P _ X₀ V₀ W hlaunch => ?_⟩
  have hp := hN₀ η hη χ hχ N hN hN1 R hR P X₀ V₀ W hlaunch
  exact tendsto_prepared_tv_accept hη hL0 hχ (by linarith) hN1 hf₀
    (fun j => (hfj j).1.2.1.continuous.integrable_of_hasCompactSupport (hfj j).1.2.2.1)
    (fun j => (hfj j).1.1) (fun j => (hfj j).1.2.2.2) hconv (by linarith)

end TerminalFieldCoulomb.Hierarchy
