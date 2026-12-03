import Mathlib
import TerminalFieldCoulomb.Cube.OccupationBad
import TerminalFieldCoulomb.Cube.OccupationFinal

/-!
# Pathwise inputs for `cube_volterra` from `cube_occupation` (the corresponding source passage--the corresponding source passage, the corresponding source passage--the corresponding source passage)

Two independent helper packages.

1. **Pathwise `hδ`.**  For a sample `ω` in the good event of `cube_occupation` (`ω ∈ 𝓔_N` and `ω`
   outside the exceptional event) and every mesh time `t ∈ M`, the exceptional set of times in
   `(0, t]` has outer measure at most `δ` (`N⁻³⁰` for `cube_occupation`).  This is an unfolding of the
   complement of the exceptional event (the predicate is generic), plus `Ioc ⊆ Icc`:
   * `occ_hdelta_of_not_mem`: generic form,
     `volume {s ∈ Ioc 0 t | bad ω s} ≤ δ` and `volume.restrict (Ioc 0 t) {s | bad ω s} ≤ δ`;
   * `occ_hdelta_pow`: with `δ = ofReal ((N^30)⁻¹)` as in `cube_occupation`.

2. **Measurable paths.**  For a strong solution with `τ = ⊤` a.s., almost every sample path is
   continuous on `[0, ∞)`: `s ↦ Y (max s 0) ω` is continuous on `ℝ` (`occ_ae_continuous_path_max`),
   hence `s ↦ (Y (max s 0) ω).1` is `Measurable` on `ℝ` (the form of `aemeasurable_eLpNorm_cubeSignedD`
   and `RieszTJointMeas`) and `ContinuousOn` on every `Icc 0 T` (the form of `SignedDUniform`), and
   it agrees with `s ↦ (Y s ω).1` for `s ≥ 0`.
-/

namespace TerminalFieldCoulomb.Cube

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Existence

/-- **Pathwise `hδ`, generic form.**  If `ω ∈ G` and `ω` is not in the exceptional event
`{ω ∈ G | ∃ t ∈ M, δ < vol {s ∈ [0,t] | bad ω s}}`, then for every `t ∈ M` the exceptional times in
`(0, t]` have measure at most `δ`. -/
theorem occ_hdelta_of_not_mem {Ω : Type*} {G : Set Ω} {M : Finset ℝ} {δ : ℝ≥0∞}
    {bad : Ω → ℝ → Prop} {ω : Ω} (hω : ω ∈ G)
    (hgood : ω ∉ {ω | ω ∈ G ∧ ∃ t ∈ M, δ < volume {s ∈ Icc (0 : ℝ) t | bad ω s}}) :
    ∀ t ∈ M, volume {s ∈ Ioc (0 : ℝ) t | bad ω s} ≤ δ ∧
      volume.restrict (Ioc (0 : ℝ) t) {s | bad ω s} ≤ δ := by
  intro t ht
  have h1 : volume {s ∈ Icc (0 : ℝ) t | bad ω s} ≤ δ := by
    by_contra hlt
    exact hgood ⟨hω, t, ht, not_le.1 hlt⟩
  have hsub : {s ∈ Ioc (0 : ℝ) t | bad ω s} ⊆ {s ∈ Icc (0 : ℝ) t | bad ω s} :=
    fun s hs => ⟨Ioc_subset_Icc_self hs.1, hs.2⟩
  have h2 : volume {s ∈ Ioc (0 : ℝ) t | bad ω s} ≤ δ := (measure_mono hsub).trans h1
  refine ⟨h2, ?_⟩
  rw [Measure.restrict_apply' measurableSet_Ioc]
  refine le_of_eq_of_le ?_ h2
  congr 1
  ext s
  simp [and_comm]

/-- The same with `δ = N⁻³⁰` (`ENNReal.ofReal ((N^30)⁻¹)`), the exceptional-event shape of
`cube_occupation`. -/
theorem occ_hdelta_pow {Ω : Type*} {G : Set Ω} {M : Finset ℝ} {N : ℕ}
    {bad : Ω → ℝ → Prop} {ω : Ω} (hω : ω ∈ G)
    (hgood : ω ∉ {ω | ω ∈ G ∧ ∃ t ∈ M,
      ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹) < volume {s ∈ Icc (0 : ℝ) t | bad ω s}}) :
    ∀ t ∈ M, volume {s ∈ Ioc (0 : ℝ) t | bad ω s} ≤ ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹) ∧
      volume.restrict (Ioc (0 : ℝ) t) {s | bad ω s} ≤ ENNReal.ofReal (((N : ℝ) ^ 30)⁻¹) :=
  occ_hdelta_of_not_mem hω hgood

/-- A strong solution with `τ = ⊤` a.s. has a.s. continuous paths on `[0, ∞)`:
`s ↦ Y (max s 0) ω` is continuous on `ℝ`. -/
theorem occ_ae_continuous_path_max {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ}
    {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    ∀ᵐ ω ∂P, Continuous (fun s : ℝ => Y (max s 0) ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ContinuousOn (fun s => Y s ω) (Icc 0 (n : ℝ)) :=
    ae_all_iff.2 fun n => occ_sde_ae_continuousOn hY hτ (Nat.cast_nonneg n)
  filter_upwards [hall] with ω hω
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt s₀
  -- the clamped path is continuous, and agrees with the max-path near `s₀`
  have hc : Continuous (fun s : ℝ => Y (max (min s n) 0) ω) :=
    (hω n).comp_continuous ((continuous_id.min continuous_const).max continuous_const)
      (fun s => ⟨le_max_right _ _, max_le (min_le_right _ _) (Nat.cast_nonneg n)⟩)
  have hev : (fun s : ℝ => Y (max s 0) ω) =ᶠ[𝓝 s₀] fun s : ℝ => Y (max (min s n) 0) ω := by
    filter_upwards [Iio_mem_nhds hn] with s hs
    rw [min_eq_left (le_of_lt hs)]
  exact (hc.continuousAt (x := s₀)).congr hev.symm

/-- Pathwise: from continuity of `s ↦ Y (max s 0) ω`, the position path `s ↦ (Y (max s 0) ω).1` is
`Measurable` on `ℝ` and `ContinuousOn` every `Icc 0 T`. -/
theorem occ_path_fst_of_continuous {N : ℕ} {Ŷ : ℝ → PS N} (h : Continuous Ŷ) {T : ℝ} :
    Measurable (fun s : ℝ => (Ŷ s).1) ∧ ContinuousOn (fun s : ℝ => (Ŷ s).1) (Icc 0 T) :=
  ⟨(continuous_fst.comp h).measurable, (continuous_fst.comp h).continuousOn⟩

/-- **Measurable and continuous positions, a.e.**  For a strong solution with `τ = ⊤` a.s.,
for almost every `ω`, simultaneously for all `T`:
`Measurable (s ↦ (Y (max s 0) ω).1)` on `ℝ`, `ContinuousOn` it on `Icc 0 T`, and it equals
`(Y s ω).1` for `s ≥ 0`. -/
theorem occ_ae_path_fst {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : MeasureTheory.Filtration ℝ mΩ} {N : ℕ} {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
    {b : ℝ → PS N → PS N} {σ : Fin N × Fin 3 → PS N} {Y₀ : Ω → PS N} {τ : Ω → WithTop ℝ}
    {Y : ℝ → Ω → PS N} (hY : HRS.IsAdditiveSDESolution P ℱ W b σ Y₀ τ Y)
    (hτ : ∀ᵐ ω ∂P, τ ω = ⊤) :
    ∀ᵐ ω ∂P, Measurable (fun s : ℝ => (Y (max s 0) ω).1) ∧
      (∀ T : ℝ, ContinuousOn (fun s : ℝ => (Y (max s 0) ω).1) (Icc 0 T)) ∧
      (∀ s : ℝ, 0 ≤ s → (Y (max s 0) ω).1 = (Y s ω).1) := by
  filter_upwards [occ_ae_continuous_path_max hY hτ] with ω hω
  exact ⟨(occ_path_fst_of_continuous hω (T := 0)).1,
    fun T => (occ_path_fst_of_continuous hω (T := T)).2,
    fun s hs => by rw [max_eq_left hs]⟩

end TerminalFieldCoulomb.Cube
