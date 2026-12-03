import Mathlib
import TerminalFieldCoulomb.Hierarchy.ApproxPrepMollify
import TerminalFieldCoulomb.Hierarchy.MarkedEqExists

/-!
# Uniform convergence of the launch mollifications and prepared densities (`hier_j_limit`;
the corresponding source passage, the corresponding source passage)

* `exists_launch_mollification_unif`: `f_{0,j} = ρ_j ⋆ f₀` smooth admissible, common support and
  bound, `f_{0,j} → f₀` uniformly and in `L¹` (redoes the convolution argument of
  `exists_launch_mollification`, adding uniform convergence).
* `tendsto_integral_prod_launch_mul`, `tendsto_acceptMass_launch`: the normalizers converge.
* `tendstoUniformly_preparedDensityPS`: `preparedDensityPS χ η R p_j f_{0,j} →
  preparedDensityPS χ η R p f₀` uniformly when `p_j → p ≠ 0` (the `hG` input of
  `tendsto_auxDens`).
-/

namespace TerminalFieldCoulomb.Hierarchy

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Existence

/-- **Smooth mollifications of the launch density, converging uniformly and in `L¹`** (the corresponding source passage,
the corresponding source passage): `f_{0,j} = ρ_j ⋆ f₀` (normed smooth bumps on `B(0, 1/(j+1)) ⊆ ℝ⁶`) are smooth admissible
data with a common support radius `R₀` and a common bound `M`, `f_{0,j} → f₀` uniformly on `ℝ⁶`
(uniform continuity of the continuous compactly supported `f₀`) and in `L¹`. -/
theorem exists_launch_mollification_unif {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      (∃ R₀ M : ℝ, ∀ j z, (R₀ < ‖z‖ → fj j z = 0) ∧ |fj j z| ≤ M) ∧
      Tendsto (fun j => ∫ z, |fj j z - f₀ z|) atTop (𝓝 0) ∧
      TendstoUniformly fj f₀ atTop := by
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
  -- uniform convergence
  have hunif : TendstoUniformly fj f₀ atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
      (hfs.uniformContinuous_of_continuous hfcont) (ε / 2) (half_pos hε)
    filter_upwards [hφ.eventually (gt_mem_nhds hδ)] with j hj z
    have h := (φ j).dist_normed_convolution_le (μ := volume) (x₀ := z)
      hfcont.aestronglyMeasurable (ε := ε / 2) fun x hx =>
        (hu ((mem_ball.1 hx).trans hj)).le
    rw [dist_comm]
    exact h.trans_lt (half_lt_self hε)
  refine ⟨fj, fun j => ⟨⟨fun z => ?_, (hsmooth j).of_le (by exact_mod_cast le_top),
    (φ j).hasCompactSupport_normed.convolution _ hfs, ?_⟩, hsmooth j⟩,
    ⟨Rf + 1, Mf, fun j z => ⟨hsupp j z, hbound j z⟩⟩, ?_, hunif⟩
  · rw [hfj_def]
    exact integral_nonneg fun t => mul_nonneg ((φ j).nonneg_normed t) (hf0 _)
  · show ∫ z, (ρ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z = 1
    rw [integral_convolution _ (hρi j) hfi, (φ j).integral_normed, hf1]
    simp
  · -- dominated convergence
    have hlim : ∀ z, Tendsto (fun j => |fj j z - f₀ z|) atTop (𝓝 0) := fun z => by
      have : Tendsto (fun j => fj j z - f₀ z) atTop (𝓝 0) := by
        simpa using (hunif.tendsto_at z).sub_const (f₀ z)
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

/-- **Convergence of the unnormalized masses** (the corresponding source passage "the normalizers … pass to the limit"):
for launch densities with a common support radius and bound, converging pointwise, and any
bounded measurable factor `A` (e.g. the acceptance factor),
`∫ ∏ f_{0,j}(z_i) A(z) dz → ∫ ∏ f₀(z_i) A(z) dz` (dominated convergence). -/
theorem tendsto_integral_prod_launch_mul {N : ℕ} {fj : ℕ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hfjc : ∀ j, Continuous (fj j)) {R₀ M : ℝ} (hsupp : ∀ j z, R₀ < ‖z‖ → fj j z = 0)
    (hb : ∀ j z, |fj j z| ≤ M) (hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z)))
    {A : (Fin N → Phase) → ℝ} (hAm : AEStronglyMeasurable A) (hA : ∀ z, |A z| ≤ 1) :
    Tendsto (fun j => ∫ z : Fin N → Phase, (∏ i, fj j (z i)) * A z) atTop
      (𝓝 (∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * A z)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb 0 0)
  set g : Phase → ℝ := (closedBall (0 : Phase) R₀).indicator fun _ => M with hg
  have hgi : Integrable g :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hg0 : ∀ x, 0 ≤ g x := fun x => Set.indicator_nonneg (fun _ _ => hM0) x
  have hfg : ∀ j x, |fj j x| ≤ g x := fun j x => by
    by_cases hx : x ∈ closedBall (0 : Phase) R₀
    · rw [hg, indicator_of_mem hx]; exact hb j x
    · rw [hg, indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [hsupp j x hx, abs_zero]
  have hint : Integrable (fun z : Fin N → Phase => ∏ i, g (z i)) :=
    Integrable.fintype_prod (f := fun _ => g) fun _ => hgi
  refine tendsto_integral_of_dominated_convergence (fun z => ∏ i, g (z i))
    (fun j => ((continuous_finsetProd _ fun i _ => (hfjc j).comp (continuous_apply i))
      |>.aestronglyMeasurable).mul hAm) hint (fun j => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => (tendsto_finsetProd _ fun i _ => hpt (z i)).mul_const _)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  calc (∏ i, |fj j (z i)|) * |A z| ≤ (∏ i, g (z i)) * 1 :=
        mul_le_mul (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hfg j _) (hA z)
          (abs_nonneg _) (Finset.prod_nonneg fun i _ => hg0 _)
    _ = ∏ i, g (z i) := mul_one _

/-- **Uniform convergence of the prepared densities** (the corresponding source passage, the corresponding source passage): if `f_{0,j} → f₀` uniformly
with a common bound `M` and the normalizers `p_j → p ≠ 0`, then
`preparedDensityPS χ η R p_j f_{0,j} → preparedDensityPS χ η R p f₀` uniformly on `PS N`. -/
theorem tendstoUniformly_preparedDensityPS {N : ℕ} {χ η : ℝ → ℝ} (hχ : IsAcceptCut χ) {R : ℝ}
    {fj : ℕ → Phase → ℝ} {f₀ : Phase → ℝ} {M : ℝ} (hb : ∀ j z, |fj j z| ≤ M)
    (hb₀ : ∀ z, |f₀ z| ≤ M) (hf : TendstoUniformly fj f₀ atTop) {pj : ℕ → ℝ} {p : ℝ}
    (hp0 : p ≠ 0) (hp : Tendsto pj atTop (𝓝 p)) :
    TendstoUniformly (fun j => preparedDensityPS (N := N) χ η R (pj j) (fj j))
      (preparedDensityPS (N := N) χ η R p f₀) atTop := by
  set g : ℝ × (Fin N → ℝ) × ℝ → ℝ := fun c => c.1 * (∏ i, c.2.1 i) * c.2.2 with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  set K : ℝ := max (|p⁻¹| + 1) (max M 1) with hK
  set s : Set (ℝ × (Fin N → ℝ) × ℝ) := closedBall 0 K with hs
  have hgu : UniformContinuousOn g s :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hgc.continuousOn
  set F : ℕ → PS N → ℝ × (Fin N → ℝ) × ℝ := fun j y =>
    ((pj j)⁻¹, (fun i => fj j (phase (y.1 i) (y.2 i))), acceptFactor χ η R N y.1) with hF
  set f : PS N → ℝ × (Fin N → ℝ) × ℝ := fun y =>
    (p⁻¹, (fun i => f₀ (phase (y.1 i) (y.2 i))), acceptFactor χ η R N y.1) with hfdef
  have hpinv : Tendsto (fun j => (pj j)⁻¹) atTop (𝓝 p⁻¹) := hp.inv₀ hp0
  have hA : ∀ y : PS N, ‖acceptFactor χ η R N y.1‖ ≤ K := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (acceptFactor_mem hχ _).1]
    exact (acceptFactor_mem hχ _).2.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFs : ∀ᶠ j in atTop, ∀ y, F j y ∈ s := by
    filter_upwards [(hpinv.norm).eventually (gt_mem_nhds (lt_add_one ‖p⁻¹‖))] with j hj y
    rw [hs, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (hA y))
    · rw [Real.norm_eq_abs] at hj ⊢; exact hj.le.trans (le_max_left _ _)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      exact (hb j _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hfs : ∀ y, f y ∈ s := fun y => by
    rw [hs, mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ (hA y))
    · rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      exact (hb₀ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hFf : TendstoUniformly F f atTop := by
    rw [Metric.tendstoUniformly_iff] at hf ⊢
    intro ε hε
    filter_upwards [hf ε hε, (Metric.tendsto_nhds.1 hpinv) ε hε] with j hj hpj y
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    refine max_lt (by rw [dist_comm]; exact hpj) (max_lt ?_ hε)
    exact (dist_pi_lt_iff hε).2 fun i => hj _
  exact hgu.comp_tendstoUniformly_eventually hFs hfs hFf

/-- **Convergence of the acceptance normalizers** (the corresponding source passage, the corresponding source passage): the unnormalized prepared masses
`p_j = ∫ f_{0,j}^{⊗N} acceptFactor` converge to `p = ∫ f₀^{⊗N} acceptFactor`. -/
theorem tendsto_acceptMass_launch {N : ℕ} {χ η : ℝ → ℝ} {L R : ℝ} (hη : IsExcessCut η L)
    (hL : 0 ≤ L) (hχ : IsAcceptCut χ) (hR : 0 < R) (hN : 1 ≤ N) {fj : ℕ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hfjc : ∀ j, Continuous (fj j)) {R₀ M : ℝ}
    (hsupp : ∀ j z, R₀ < ‖z‖ → fj j z = 0) (hb : ∀ j z, |fj j z| ≤ M)
    (hpt : ∀ z, Tendsto (fun j => fj j z) atTop (𝓝 (f₀ z))) :
    Tendsto (fun j => ∫ z : Fin N → Phase,
        (∏ i, fj j (z i)) * acceptFactor χ η R N (fun i => (z i).pos)) atTop
      (𝓝 (∫ z : Fin N → Phase, (∏ i, f₀ (z i)) * acceptFactor χ η R N (fun i => (z i).pos))) := by
  have hacc_c : Continuous (acceptFactor χ η R N) :=
    (contDiff_acceptFactor hη hL hχ hR hN).continuous
  have hAm : Measurable fun z : Fin N → Phase => acceptFactor χ η R N (fun i => (z i).pos) :=
    hacc_c.measurable.comp (measurable_pi_iff.2 fun i =>
      Comparison.measurable_pos.comp (measurable_pi_apply i))
  exact tendsto_integral_prod_launch_mul hfjc hsupp hb hpt hAm.aestronglyMeasurable fun z => by
    rw [abs_of_nonneg (acceptFactor_mem hχ _).1]; exact (acceptFactor_mem hχ _).2

end TerminalFieldCoulomb.Hierarchy
