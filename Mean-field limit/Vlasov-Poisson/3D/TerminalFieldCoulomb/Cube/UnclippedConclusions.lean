import Mathlib
import TerminalFieldCoulomb.Cube.UnclippedTransfer
import TerminalFieldCoulomb.Recovery.AssemblyTagged

/-!
# Conclusions of `thm:simple` on the remaining indices (`cube_unclipped`, the corresponding source passage)

Source (the corresponding source passage): "... and (eq:auxpath) and the original-law argument following it prove both
conclusions."  This composes `cube_original_transfer` (`E D_N^* ≤ C/R_N` on the remaining indices
`L ≤ (log N)^{3/4}`) with `Recovery.rec_assembly_unconditional` (the Wasserstein-1 and path-law
`W₂²` bounds and the tagged error, the corresponding source passage) exactly as `Recovery.rec_conclusions` does, with
`R_N → ∞` along the remaining indices (`Γ_N = L → ∞`, `cube_parameters_remaining`).

The shape of the conclusion is that of `Cube.cube_reduction` (both limits along the index filter,
the rates eventually along it), so that `cube_index_merge` can combine the two regimes.  The
explicit hypothesis `hnc` of `cube_original_transfer` (the no-clip probability bound) is what
`cube_iteration` must prove; it is not proved here and nothing else is assumed.
-/

open Set MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal ENNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence
  TerminalFieldCoulomb.Hierarchy TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prep
  TerminalFieldCoulomb.Recovery

namespace TerminalFieldCoulomb.Cube

/-- **`cube_unclipped`, conclusions from the no-clip output** (the corresponding source passage): given `hnc` (see
`cube_original_transfer`), the conclusions of `thm:simple` hold along the remaining indices
`L ≤ (log N)^{3/4}` under the cube window, with the threshold `C_T'` and the rate constant `C`
chosen before `ν`. -/
theorem cube_unclipped_conclusions_of_noclip {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {φ : Space → ℝ} (hφ : IsRadialMollifier φ)
    (hφs : tsupport φ ⊆ Metric.closedBall (0 : Space) (1 / 2)) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ)
    (hnc : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∃ CTp : ℝ, 0 ≤ CTp ∧ ∃ cG : ℝ, 0 ≤ cG ∧
      ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, CTp < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ᶠ N : ℕ in remainingIndices ν,
        ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
          (ℱ : Filtration ℝ mΩ) {W : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
          (_hW : HRS.IsBrownianFiltration P ℱ W)
          {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
          (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
          {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
          {Y : ℝ → Ω → PS N}
          (_hY : HRS.IsAdditiveSDESolution P ℱ W
            (auxDrift (selfConv φ) (fun s => Real.smoothTransition ((4 - s) / 3)) (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
            (noiseVec N (ν N)) Y₀ τ Y)
          (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
          (_hYU : ∀ ω, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
          (_hlaw : P.map Y₀ = volume.withDensity fun y =>
            ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
          P {ω | ¬ ((T : WithTop ℝ) < τ ω ∧ NoClipOn (selfConv φ) (aC N (ν N))
            (fun _ => bC N (ν N)) (clampField 1 f T) N (fun s => Y s ω) T)} ≤
            ENNReal.ofReal (cG / (N : ℝ) ^ 8)) :
    ∃ C_T' : ℝ, 0 ≤ C_T' ∧ ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) →
      Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T' < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      ∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
          Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
              wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                (densityLaw (f t)) ∂P N) (remainingIndices ν) (𝓝 0) ∧
          Tendsto (fun N => ∫⁻ ω,
              wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N)
            (remainingIndices ν) (𝓝 0) ∧
          ∀ᶠ N : ℕ in remainingIndices ν, ∀ hN : 0 < N,
            (∫⁻ ω, wasserstein 2
                (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) := by
  obtain ⟨Cw, hCw, C, hC, H⟩ := cube_original_transfer hf₀ hf hfs hφ hφs hT hΦ hnc
  obtain ⟨K, hK, HA⟩ := rec_assembly_unconditional hf₀ hT hf hfs hΦ
  refine ⟨Cw, hCw, 2 * C + K, fun ν hpos hν0 hwin Ω _ P _ X₀ V₀ W X V hL hS => ?_⟩
  have hH := H ν hpos hν0 hwin
  obtain ⟨c, hc, hw⟩ := hwin
  have hrem := cube_parameters_remaining hpos hCw ⟨c, hc, hw⟩
  have hLt := hrem.1
  have hΓ : Tendsto (fun N => gammaN N (ν N)) (remainingIndices ν) atTop :=
    hLt.congr' (by
      filter_upwards [hrem.2.2.2] with N h
      exact h.2.2.2.2.2.symm)
  have hRt : Tendsto (fun N : ℕ => RParam N (ν N)) (remainingIndices ν) atTop :=
    Real.tendsto_exp_atTop.comp (hΓ.atTop_div_const (by norm_num))
  have hlim : Tendsto (fun N : ℕ => (2 * C + K) / RParam N (ν N)) (remainingIndices ν) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hRt
  have hN1 : ∀ᶠ N in remainingIndices ν, 1 ≤ N :=
    (remainingIndices_le ν) (eventually_ge_atTop 1)
  have hbd : ∀ᶠ N in remainingIndices ν,
      (∫⁻ ω, wasserstein 2
          (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
          ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
        ENNReal.ofReal ((2 * C + K) / RParam N (ν N))) ∧
      (∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
          wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
            (densityLaw (f t)) ∂P N ≤
        ENNReal.ofReal (Real.sqrt ((2 * C + K) / RParam N (ν N)))) ∧
      ∀ hN : 0 < N,
        ∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
            (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
          ENNReal.ofReal (C / RParam N (ν N)) := by
    filter_upwards [hH, hN1] with N hN0 hN1'
    have hνN := hpos N hN1'
    have hR0 : 0 < RParam N (ν N) := Real.exp_pos _
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
    have hN5 : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / RParam N (ν N) := by
      have h1 : RParam N (ν N) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
        (RParam_le_rpow hN1' hνN).trans
          (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
      rw [Real.rpow_neg (by positivity), one_div (RParam N (ν N))]
      exact inv_anti₀ hR0 h1
    have hD := hN0 (Ω N) (P N) (X₀ N) (V₀ N) (W N) (X N) (V N) (hL N) (hS N)
    obtain ⟨h1, h2, h3⟩ := HA N hN1' (Ω N) (P N) (X₀ N) (V₀ N) (W N) (X N) (V N) (ν N) (hL N)
      (hS N) C (RParam N (ν N)) hC hR0 hN5 hD
    exact ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · have hs : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt ((2 * C + K) / RParam N (ν N))))
        (remainingIndices ν) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbd] with N h using h.2.1
  · have hs : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 * C + K) / RParam N (ν N)))
        (remainingIndices ν) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hbd] with N h using h.1
  · filter_upwards [hbd] with N h hN0'
    obtain ⟨h1, -, h3⟩ := h
    rw [← div_RParam_eq_exp]
    refine ⟨h1, (h3 hN0').trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TerminalFieldCoulomb.Cube
