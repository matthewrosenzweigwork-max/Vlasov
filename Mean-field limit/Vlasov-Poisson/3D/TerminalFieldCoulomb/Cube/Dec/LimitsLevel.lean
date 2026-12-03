import Mathlib
import TerminalFieldCoulomb.Hierarchy.JLimitProduct
import TerminalFieldCoulomb.Hierarchy.JLimitOrdinary

/-!
# `cube_limits` (the corresponding source passage), part 8: launch-side inputs of the limit `j → ∞`

Source the corresponding source passage: "by bounded convergence and initial total variation".  The `j`-level bound is
written as `∫ G_{0,j} I_j ≤ K` (launch disintegration); here are the launch-side facts used to
pass it to `∫ G₀ I`.

* `integrable_prod_phase`: `y ↦ ∏ᵢ h(xᵢ, vᵢ)` is integrable on `PS N` for integrable `h`.
* `abs_preparedDensityPS_le_indicator`: a `j`-uniform integrable majorant of the prepared
  densities (`p ≥ 1/2`, common support radius and bound).
* `tendsto_integral_launch_mul`: bounded convergence for `∫ G_j I_j`.
* `pos_of_preparedLaw`: the normalizer of a prepared law is positive (so `p` is the acceptance
  mass by `eq_mass_of_preparedLaw`; no `p` premise is needed).
* `abs_integral_mul_le_of_admissible`: `|∫ f₀ u| ≤ A` for `|u| ≤ A` (centering bounds).
-/

namespace TerminalFieldCoulomb.Cube

open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Existence

/-- `y ↦ ∏ᵢ h(xᵢ, vᵢ)` is integrable on `PS N` for integrable `h` on phase space. -/
theorem integrable_prod_phase (N : ℕ) {h : Phase → ℝ} (hh : Integrable h) :
    Integrable (fun y : PS N => ∏ i, h (phase (y.1 i) (y.2 i))) := by
  have h1 := ((measurePreserving_psPhase N).integrable_comp_emb
    ((labelEquiv N).trans (toPhaseN N)).measurableEmbedding).2
      (Integrable.fintype_prod (f := fun _ => h) fun _ => hh)
  refine h1.congr (ae_of_all _ fun y => ?_)
  simp only [comp_apply, psPhase_apply]

/-- A `j`-uniform majorant of the prepared densities: for `p ≥ 1/2` and launch data supported in
`‖z‖ ≤ r` with `|f| ≤ M`, `|G_N⁰(y)| ≤ 2 ∏ᵢ M·1_{‖(xᵢ,vᵢ)‖ ≤ r}`. -/
theorem abs_preparedDensityPS_le_indicator {N : ℕ} {f : Phase → ℝ} {χ η : ℝ → ℝ}
    (hχ : IsAcceptCut χ) {R p : ℝ} (hp : 1 / 2 ≤ p) {r M : ℝ}
    (hfr : ∀ z, (r < ‖z‖ → f z = 0) ∧ |f z| ≤ M) (y : PS N) :
    |preparedDensityPS χ η R p f y| ≤
      2 * ∏ i, (closedBall (0 : Phase) r).indicator (fun _ => M) (phase (y.1 i) (y.2 i)) := by
  have hp0 : 0 < p := by linarith
  have hpi : |p⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 hp0), inv_le_comm₀ hp0 two_pos]; linarith
  have hacc := acceptFactor_mem hχ (R := R) (η := η) y.1
  have hind : ∀ z : Phase, |f z| ≤ (closedBall (0 : Phase) r).indicator (fun _ => M) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : Phase) r
    · rw [indicator_of_mem hz]; exact (hfr z).2
    · rw [indicator_of_notMem hz]
      rw [mem_closedBall_zero_iff, not_le] at hz
      rw [(hfr z).1 hz, abs_zero]
  have hprod : |∏ i, f (phase (y.1 i) (y.2 i))| ≤
      ∏ i, (closedBall (0 : Phase) r).indicator (fun _ => M) (phase (y.1 i) (y.2 i)) := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hind _
  unfold preparedDensityPS
  rw [abs_mul, abs_mul, abs_of_nonneg hacc.1]
  calc |p⁻¹| * |∏ i, f (phase (y.1 i) (y.2 i))| * acceptFactor χ η R N y.1
      ≤ 2 * (∏ i, (closedBall (0 : Phase) r).indicator (fun _ => M) (phase (y.1 i) (y.2 i))) * 1 :=
        mul_le_mul (mul_le_mul hpi hprod (abs_nonneg _) two_pos.le) hacc.2 hacc.1
          (mul_nonneg two_pos.le ((abs_nonneg _).trans hprod))
    _ = _ := mul_one _

/-- **Bounded convergence for the launch integral** (the corresponding source passage): `G_j → G`, `I_j → I` pointwise,
`|G_j| ≤ D` integrable, `|I_j| ≤ C` give `∫ G_j I_j → ∫ G I`. -/
theorem tendsto_integral_launch_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Gj : ℕ → α → ℝ} {G : α → ℝ} {Ij : ℕ → α → ℝ} {I : α → ℝ}
    (hGj : ∀ j, Measurable (Gj j)) (hIj : ∀ j, Measurable (Ij j)) {D : α → ℝ}
    (hD : Integrable D μ) (hGD : ∀ j y, |Gj j y| ≤ D y) {C : ℝ} (hIC : ∀ j y, |Ij j y| ≤ C)
    (hG : ∀ y, Tendsto (fun j => Gj j y) atTop (𝓝 (G y)))
    (hI : ∀ y, Tendsto (fun j => Ij j y) atTop (𝓝 (I y))) :
    Tendsto (fun j => ∫ y, Gj j y * Ij j y ∂μ) atTop (𝓝 (∫ y, G y * I y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => D y * C)
    (fun j => ((hGj j).mul (hIj j)).aestronglyMeasurable) (hD.mul_const C)
    (fun j => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => (hG y).mul (hI y))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hGD j y) (hIC j y) (abs_nonneg _) ((abs_nonneg _).trans (hGD j y))

/-- **The normalizer of a prepared law is positive**: if `Law(Y₀)` has the prepared density with
normalizer `p` (for admissible `f₀`), then `p > 0` (otherwise the density vanishes). -/
theorem pos_of_preparedLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Y₀ : Ω → PS N} (hY₀ : Measurable Y₀) {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀) {χ η : ℝ → ℝ} (hχ : IsAcceptCut χ) {R p : ℝ}
    (hlaw : P.map Y₀ =
      volume.withDensity fun y => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) :
    0 < p := by
  by_contra hp
  rw [not_lt] at hp
  have h0 : (fun y : PS N => ENNReal.ofReal (preparedDensityPS χ η R p f₀ y)) = 0 := by
    funext y
    refine ENNReal.ofReal_eq_zero.2 ?_
    unfold preparedDensityPS
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hp)
      (Finset.prod_nonneg fun i _ => hf₀.1 _)) (acceptFactor_mem hχ _).1
  have h1 : (P.map Y₀) univ = 1 := by
    rw [Measure.map_apply hY₀ MeasurableSet.univ, preimage_univ, measure_univ]
  rw [hlaw, h0, withDensity_zero] at h1
  simp at h1

/-- `|∫ f₀ u| ≤ A` for admissible `f₀` and `|u| ≤ A`. -/
theorem abs_integral_mul_le_of_admissible {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {u : Phase → ℝ} {A : ℝ} (hu : ∀ z, |u z| ≤ A) : |∫ z, f₀ z * u z| ≤ A := by
  have hfi : Integrable f₀ := hf₀.2.1.continuous.integrable_of_hasCompactSupport hf₀.2.2.1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun z => A * f₀ z) (hfi.const_mul A)
    (ae_of_all _ fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀.1 z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hu z) (hf₀.1 z)
  · rw [integral_const_mul, hf₀.2.2.2, mul_one]

end TerminalFieldCoulomb.Cube
