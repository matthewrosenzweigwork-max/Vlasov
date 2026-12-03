import Mathlib
import TerminalFieldCoulomb.Cube.UnclippedParams
import TerminalFieldCoulomb.Hierarchy.RecAuxPath

/-!
# The auxiliary path comparison for the cube window (`cube_unclipped`, the corresponding source passage)

Source (the corresponding source passage): "Thus (eq:pairimpulse) applies with `κ ≤ C a ≤ C √ν`, the new constant threshold
satisfies `b² ≤ ν`, and (eq:auxpath) ... prove both conclusions."

`cube_aux_path_vp` is the instance of the proved `Hierarchy.rec_aux_path` (which in turn uses
the proved `Hierarchy.pair_impulse_exact`, eq:pairimpulse) for the cube-window auxiliary system
`auxDrift ψ ξ a (fun _ => b) (clampField 1 f T) N` with `a = aC`, `b = bC`, `q = qC`, `R = RParam`
along the remaining indices `L ≤ (log N)^{3/4}`, in the order and with the premises of
`rec_aux_path_vp`; the `eq:ordinary` premise is discharged by `cube_aux_path_premises`, the premise
`q b² ≤ ν` by `cube_parameters_eventually`, and the bound is converted to `C / R_N` by
`cube_aux_rate_le`.  It does not use the output of `cube_iteration`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open TerminalFieldCoulomb TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Glassey
  TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Prep TerminalFieldCoulomb.Prescribed
  TerminalFieldCoulomb.Hierarchy

namespace TerminalFieldCoulomb.Cube

/-- **`eq:auxpath` for the cube window** (the corresponding source passage), along the remaining indices, with the rate
`C / R_N`, `C` chosen before `ν` and independent of the threshold. -/
theorem cube_aux_path_vp {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {ψ : Space → ℝ} (hψ : IsRadialMollifier ψ) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
    ∀ {C_T : ℝ}, 0 ≤ C_T →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
    ∀ᶠ N : ℕ in remainingIndices ν,
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ mΩ) {W W' : ℝ≥0 → Ω → Fin N × Fin 3 → ℝ}
        (_hW' : HRS.IsBrownianFiltration P ℱ W') (_hae : ∀ᵐ ω ∂P, ∀ t, W' t ω = W t ω)
        {ξ : ℝ → ℝ} (_hξ : IsClipProfile ξ)
        {η χ : ℝ → ℝ} {p : ℝ} (_hη : IsExcessCut η L) (_hη2 : ContDiff ℝ 2 η)
        (_hχ : IsAcceptCut χ) (_hχ2 : ContDiff ℝ 2 χ) (_hp : 1 / 2 ≤ p)
        {Y₀ : Ω → PS N} (_hY₀ : ∀ t : ℝ, Measurable[ℱ t] Y₀) {τ : Ω → WithTop ℝ}
        {Y : ℝ → Ω → PS N}
        (_hY : HRS.IsAdditiveSDESolution P ℱ W
          (auxDrift ψ ξ (aC N (ν N)) (fun _ => bC N (ν N)) (clampField 1 f T) N)
          (noiseVec N (ν N)) Y₀ τ Y)
        (_hτ : ∀ᵐ ω ∂P, τ ω = ⊤)
        (_hYU : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < τ ω → Y t ω ∈ noColl N)
        (_hlaw : P.map Y₀ = volume.withDensity fun y =>
          ENNReal.ofReal (preparedDensityPS χ η (RParam N (ν N)) p f₀ y)),
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ⨆ s ∈ Icc 0 T,
            ENNReal.ofReal (‖(Y s ω).1 i - (Φ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) s).pos‖ ^ 2 +
              ‖(Y s ω).2 i - (Φ (phase ((Y₀ ω).1 i) ((Y₀ ω).2 i)) s).vel‖ ^ 2) ∂P ≤
          ENNReal.ofReal (C / RParam N (ν N)) := by
  obtain ⟨DE, ME, BE, -, hBE0, hE, hEM, hBE, -, -, -⟩ := approx_field_convergence hT.le hf hfs
  obtain ⟨L₀, hL₀⟩ := rec_aux_path.{0} hf₀ hψ
  obtain ⟨-, -, hb', hΦb⟩ := exists_flow_eq hT.le hf hfs hΦ
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hL₀ L hL hT ME BE hBE0
  refine ⟨C * (2 ^ 16 * Real.exp 2 + 1 + 2 ^ 4), by positivity,
    fun ν hpos hν0 CT hCT hwin => ?_⟩
  obtain ⟨hq4s, hνev, hqk⟩ := cube_aux_path_premises hpos hν0 hCT hwin
  obtain ⟨c, hc, hcL⟩ := hwin
  have hcond' : ∃ c, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c < Lc N (ν N) / Jc N ^ (1 / 3 : ℝ) :=
    ⟨c, lt_of_le_of_lt hCT hc, hcL⟩
  obtain ⟨N0, hN0⟩ := hC (cubeQ ν) ν (cubeA ν) (cubeR ν) hq4s hνev hqk
  have hev := cube_parameters_eventually hpos (remainingIndices_le ν)
    (remainingIndices_eventually ν) hcond'
  have hNN : ∀ᶠ N in remainingIndices ν, N0 ≤ N :=
    (remainingIndices_le ν) (eventually_ge_atTop N0)
  filter_upwards [hev, hNN, remainingIndices_eventually ν] with N h hN0N hSN
  obtain ⟨hLpos, hL3, ha, ha1, hasq, hν1, hq4, hqJ, ha3, hainv, hk1, hk2, hqb, hb2, hΓ, hR, -⟩ := h
  have hS : N ∈ cubeRemaining ν := hSN
  have hN1 : 1 ≤ N := by
    by_contra h0
    have : N = 0 := by omega
    subst this
    simp [Lc, Jc] at hLpos
  have hνN : 0 < ν N := hpos N hN1
  have hq0 : (0 : ℝ) < qC N := by linarith
  have hbpos : 0 < bC N (ν N) := by
    unfold bC; exact div_pos (Real.sqrt_pos.2 hνN) hq0
  have hR1 : 1 ≤ RParam N (ν N) := by unfold RParam; exact Real.one_le_exp (by
    have : 0 ≤ gammaN N (ν N) := by rw [hΓ]; exact hLpos.le
    positivity)
  intro Ω mΩ P _ ℱ W W' hW' hae ξ hξ η χ p hη hη2 hχ hχ2 hp Y₀ hY₀ τ Y hY hτ hYU hlaw
  have hY' : HRS.IsAdditiveSDESolution P ℱ W
      (auxDrift ψ ξ (cubeA ν N) (fun _ => bC N (ν N)) (clampField 1 f T) N)
      (noiseVec N (ν N)) Y₀ τ Y := by rw [cubeA_of_mem hS]; exact hY
  have hlaw' : P.map Y₀ = volume.withDensity fun y =>
      ENNReal.ofReal (preparedDensityPS χ η (cubeR ν N) p f₀ y) := by
    rw [cubeR_of_mem hS]; exact hlaw
  have hqb' : ∀ s ∈ Icc 0 T, cubeQ ν N * (fun _ : ℝ => bC N (ν N)) s ^ 2 ≤ ν N := fun s _ => by
    rw [cubeQ_of_mem hS]
    exact (div_le_one hνN).1 hqb
  have key := hN0 N hN0N hN1 P ℱ hW' hae hψ hξ (by rw [cubeA_of_mem hS]; exact ha)
    continuous_const (fun _ => hbpos) hE hEM hBE hη hη2 hχ hχ2 (by rw [cubeR_of_mem hS]; exact hR1)
    hp hY₀ hY' hτ hYU hlaw' (bT := bC N (ν N)) (fun s _ => le_rfl) hqb'
  rw [cubeA_of_mem hS, cubeQ_of_mem hS, cubeR_of_mem hS] at key
  have hk0 : 0 ≤ Comparison.kappa (aC N (ν N)) (qC N : ℝ) :=
    Real.rpow_nonneg ha.le _
  have hrate := cube_aux_rate_le (N := N) (C := C) hνN (by rw [hΓ]; exact hLpos.le) hk0 hk2 hb2 hC0
  refine le_trans (le_of_eq ?_) (key.trans (ENNReal.ofReal_le_ofReal hrate))
  refine lintegral_congr fun ω => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hΦb _ s hs]
  rfl

end TerminalFieldCoulomb.Cube
