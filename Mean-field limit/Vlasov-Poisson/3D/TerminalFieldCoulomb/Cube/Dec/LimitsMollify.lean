import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitLaunch
import TerminalFieldCoulomb.Hierarchy.JLimitField

/-!
# `cube_limits` (the corresponding source passage), part 5: the smooth approximations with explicit constants

Source the corresponding source passage: "Use the same smooth approximations `E_j, f_{0,j}` and local regularization as in
Section `sec:hierarchy`."  The fixed-approximation bound `cube_compensated_test_smooth_expect_D`
takes its constant `A₀` from the support radius and the sup bound of the launch density, so the
approximations must carry `j`-independent constants: here `(r + 1, M_f)` for launch data with
support radius `r` and sup `M_f`.

* `exists_launch_mollification_rM`: `f_{0,j} = ρ_j ⋆ f₀` smooth admissible, `f_{0,j} ≤ M_f`,
  supported in `‖z‖ ≤ r + 1`, `f_{0,j} → f₀` uniformly.
* `spaceMollify_seq_inputs_D`: the field inputs of `spaceMollify_seq_inputs` together with the
  uniform convergence `D_xE_j → D_xE` (for uniformly continuous `D_xE`).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Prescribed TerminalFieldCoulomb.Glassey

/-- **Launch mollification with explicit constants** (the corresponding source passage, the corresponding source passage): for admissible `f₀` with
`f₀ ≤ M_f` and support in `‖z‖ ≤ r`, the mollifications `f_{0,j} = ρ_j ⋆ f₀` (normed smooth bumps
on `B(0, 1/(j+1)) ⊆ ℝ⁶`) are smooth admissible data with `f_{0,j} ≤ M_f`, supported in
`‖z‖ ≤ r + 1`, and `f_{0,j} → f₀` uniformly. -/
theorem exists_launch_mollification_rM {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {r Mf : ℝ}
    (hMf : ∀ z, f₀ z ≤ Mf) (hr : ∀ z, f₀ z ≠ 0 → ‖z‖ ≤ r) :
    ∃ fj : ℕ → Phase → ℝ, (∀ j, IsAdmissibleDatum (fj j) ∧ ContDiff ℝ ∞ (fj j)) ∧
      (∀ j z, fj j z ≤ Mf) ∧ (∀ j z, fj j z ≠ 0 → ‖z‖ ≤ r + 1) ∧
      (∀ j z, (r + 1 < ‖z‖ → fj j z = 0) ∧ |fj j z| ≤ Mf) ∧
      TendstoUniformly fj f₀ atTop := by
  obtain ⟨hf0, hfc, hfs, hf1⟩ := hf₀
  have hfcont := hfc.continuous
  have hfi : Integrable f₀ := hfcont.integrable_of_hasCompactSupport hfs
  have hMf' : ∀ z, ‖f₀ z‖ ≤ Mf := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]; exact hMf z
  have hfz : ∀ z : Phase, r < ‖z‖ → f₀ z = 0 := fun z hz => by
    by_contra h; exact absurd (hr z h) (not_le.2 hz)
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
            exact mul_le_mul_of_nonneg_left (hMf' _) ((φ j).nonneg_normed t))
      _ = Mf := by rw [integral_mul_const, (φ j).integral_normed, one_mul]
  have hsupp : ∀ j z, r + 1 < ‖z‖ → fj j z = 0 := fun j z hz => by
    rw [hfj_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    by_cases ht : ρ j t = 0
    · simp [ht]
    · have h1 := hρz j t ht
      have h2 : r < ‖z - t‖ := by
        have := norm_sub_norm_le z t
        linarith
      simp [hfz _ h2]
  have : (volume : Measure Phase).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular volume
  have hsmooth : ∀ j, ContDiff ℝ ∞ (fj j) := fun j =>
    (φ j).hasCompactSupport_normed.contDiff_convolution_left _ ((φ j).contDiff_normed (n := ⊤))
      hfi.locallyIntegrable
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
    fun j z => (le_abs_self _).trans (hbound j z),
    fun j z hz => not_lt.1 fun h => hz (hsupp j z h),
    fun j z => ⟨hsupp j z, hbound j z⟩, hunif⟩
  · rw [hfj_def]
    exact integral_nonneg fun t => mul_nonneg ((φ j).nonneg_normed t) (hf0 _)
  · show ∫ z, (ρ j ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀) z = 1
    rw [integral_convolution _ (hρi j) hfi, (φ j).integral_normed, hf1]
    simp

/-- **Field inputs with derivative convergence** (the corresponding source passage, the corresponding source passage, the corresponding source passage): `spaceMollify_seq_inputs`
together with `D_xE_j → D_xE` uniformly on `ℝ × ℝ³` when `D_xE` is uniformly continuous in
space, uniformly in time. -/
theorem spaceMollify_seq_inputs_D {ρ : ℕ → Space → ℝ} (hρ : IsMollifierSeq ρ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {M B : ℝ} (hM : ∀ r x, ‖E r x‖ ≤ M) (hB : ∀ r x, ‖DE r x‖ ≤ B)
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ r x x', dist x x' < δ → ‖DE r x - DE r x'‖ < ε) :
    (∀ j, IsC1SpaceField (spaceMollify (ρ j) E) (spaceMollifyDeriv (ρ j) DE) ∧
      (∀ r x, ‖spaceMollify (ρ j) E r x‖ ≤ M) ∧ (∀ r x, ‖spaceMollifyDeriv (ρ j) DE r x‖ ≤ B)) ∧
    (∀ j t, LipschitzWith (Real.toNNReal B) (spaceMollify (ρ j) E t)) ∧
    TendstoUniformly (fun j (p : ℝ × Space) => spaceMollify (ρ j) E p.1 p.2) (uncurry E)
      atTop ∧
    TendstoUniformly (fun j (p : ℝ × Space) => spaceMollifyDeriv (ρ j) DE p.1 p.2) (uncurry DE)
      atTop := by
  obtain ⟨hEj, hLipj, hEconv⟩ := spaceMollify_seq_inputs hρ hE hM hB
  refine ⟨fun j => ⟨(hEj j).1, (hEj j).2.1, (hEj j).2.2.1⟩, hLipj, hEconv, ?_⟩
  rw [← tendstoUniformlyOn_univ, ← univ_prod_univ]
  have : CompleteSpace (Space →L[ℝ] Space) := FiniteDimensional.complete ℝ _
  exact tendstoUniformlyOn_mollify hρ (G := DE) (S := univ)
    (fun r => hE.continuous_deriv.comp (continuous_const.prodMk continuous_id))
    (fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := huc ε hε
      exact ⟨δ, hδ, fun r _ x x' hx => h r x x' hx⟩)

end TerminalFieldCoulomb.Cube
