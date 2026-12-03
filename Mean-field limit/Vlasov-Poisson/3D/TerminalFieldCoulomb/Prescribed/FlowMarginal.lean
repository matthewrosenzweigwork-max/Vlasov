import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlow
import TerminalFieldCoulomb.Prescribed.FieldRegularity

/-!
# The prescribed field and the evolved densities (supporting estimate `pres_flow_volume`, the corresponding source passage)

* `vpField_isC1SpaceField`: the prescribed field of the source, i.e. the VP field `E = K * ρ`
  (time-clamped outside `[0, T]`, equal to `E` on `[0, T]`), is a `C¹` space field with `E` and
  `D_x E` bounded (from `vp_regularity`), so the results of `PresFlow` apply to it.
* `map_withDensity_presFlow`: the prescribed evolution of a density `g` is `g ∘ Ψ⁻¹`
  (volume preservation and bijectivity).
* `lintegral_vel_presFlow_le`: pathwise bound on the spatial marginal of the evolved density of
  any density bounded by `c` and supported in the phase ball `{‖y‖, ‖v‖ ≤ R₀}` (this covers `f₀`
  and `f_s + |∇_v f_s|`): at every terminal position the velocity integral is at most
  `c · |B(0, R₀ + D)|`, `D = |t - s| ‖E‖_∞ + |w t - w s|` (the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

/-- **The prescribed field** (VP field, clamped in time) is a `C¹` space field with bounded field
and bounded spatial derivative, and equals `E = K * ρ` on `[0, T]`. -/
theorem vpField_isC1SpaceField {T : ℝ} (hT : 0 ≤ T) {f₀ : Phase → ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space, IsC1SpaceField (clampField 1 f T) DE ∧
      (∃ B, 0 ≤ B ∧ ∀ r x, ‖DE r x‖ ≤ B) ∧
      (∃ M, 0 ≤ M ∧ ∀ r x, ‖clampField 1 f T r x‖ ≤ M) ∧
      ∀ r ∈ Icc 0 T, ∀ x, clampField 1 f T r x = coulombField f r x := by
  obtain ⟨R, -, hB⟩ := exists_isC1Bounded hf hfs T
  obtain ⟨-, ⟨M, hM⟩, ⟨DE, hDE, hDEc, ⟨B, hBd⟩, -⟩, -⟩ := vp_regularity hT hf hfs
  refine ⟨_, hB.isC1SpaceField_clampField_of_fieldC1 hT 1 hDE hDEc,
    ⟨max B 0, le_max_right _ _, fun r x => ?_⟩, ⟨max M 0, le_max_right _ _, fun r x => ?_⟩,
    fun r hr x => by rw [clampField_of_mem hr, one_smul]⟩
  · rw [one_smul]; exact (hBd _ (clamp_mem hT r) x).trans (le_max_left _ _)
  · simp only [clampField, one_smul]; exact (hM _ (clamp_mem hT r) x).trans (le_max_left _ _)

variable {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} {w : ℝ → Space}

/-- **The prescribed evolution of a density** `g` is the density `g ∘ Ψ⁻¹`. -/
theorem map_withDensity_presFlow (hE : IsC1SpaceField E DE) (hw : Continuous w) (s t : ℝ) :
    ∃ G : Phase → Phase, Continuous G ∧ (∀ z, G (presFlow E w s z t) = z) ∧
      (∀ z', presFlow E w s (G z') t = z') ∧
      ∀ g : Phase → ℝ≥0∞, Measurable g →
        (volume.withDensity g).map (fun z => presFlow E w s z t) = volume.withDensity (g ∘ G) := by
  obtain ⟨G, hGc, hGl, hGr⟩ := presFlow_bijective hE.toIsLipSpaceField hw s t
  refine ⟨G, hGc, hGl, hGr, fun g hg => ?_⟩
  have hmp := measurePreserving_presFlow hE hw s t
  have hm := hmp.measurable
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    ← lintegral_indicator (hm hA), ← lintegral_indicator hA,
    ← hmp.lintegral_comp ((hg.comp hGc.measurable).indicator hA)]
  refine lintegral_congr fun z => ?_
  by_cases hz : presFlow E w s z t ∈ A
  · rw [indicator_of_mem (show z ∈ (fun z => presFlow E w s z t) ⁻¹' A from hz),
      indicator_of_mem hz, comp_apply, hGl]
  · rw [indicator_of_notMem (show z ∉ (fun z => presFlow E w s z t) ⁻¹' A from hz),
      indicator_of_notMem hz]

/-- **Spatial marginal of an evolved compactly supported bounded density** (the corresponding source passage, pathwise): if
`g ≤ c` vanishes outside `{‖y‖ ≤ R₀, ‖v‖ ≤ R₀}`, then at every terminal position `y'`,
`∫ g(Ψ⁻¹(y', v')) dv' ≤ c |B(0, R₀ + D)|` with `D = |t - s| M + |w t - w s|`. -/
theorem lintegral_vel_presFlow_le (hE : IsLipSpaceField E) (hw : Continuous w) {M : ℝ}
    (hM : ∀ r x, ‖E r x‖ ≤ M) (s t : ℝ) {G : Phase → Phase}
    (hGr : ∀ z', presFlow E w s (G z') t = z') {g : Phase → ℝ≥0∞} {c : ℝ≥0∞} {R₀ : ℝ}
    (hgc : ∀ z, g z ≤ c) (hgs : ∀ z, g z ≠ 0 → ‖z.vel‖ ≤ R₀) (y' : Space) :
    ∫⁻ v', g (G (phase y' v')) ≤
      c * volume (closedBall (0 : Space) (R₀ + (|t - s| * M + ‖w t - w s‖))) := by
  set D := |t - s| * M + ‖w t - w s‖
  rw [← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun v' => ?_
  by_cases hv : g (G (phase y' v')) = 0
  · rw [hv]; exact zero_le
  · have h1 := hgs _ hv
    have h2 := norm_presFlow_vel_sub_le hE hw hM s (G (phase y' v')) t
    rw [hGr] at h2
    have h3 : ‖v'‖ ≤ R₀ + D := by
      have : ‖(phase y' v').vel‖ ≤ ‖(G (phase y' v')).vel‖ +
          ‖(phase y' v').vel - (G (phase y' v')).vel‖ := norm_le_insert' _ _
      have e : (phase y' v').vel = v' := rfl
      rw [e] at this h2
      linarith
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 h3)]
    exact hgc _

end TerminalFieldCoulomb.Prescribed
