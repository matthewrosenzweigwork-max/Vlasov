import Mathlib
import TerminalFieldCoulomb.Recovery.OriginalTransfer
import TerminalFieldCoulomb.Recovery.AssemblyTagged

/-!
# `rec_conclusions` (the corresponding source passage; advisory A91 step (5))

Source (the corresponding source passage): pushing the `O(N^{-1/5})` quantization coupling forward by `Φ⁰` and matching each
actual path to its deterministic path with cost `D_N^*` proves `eq:pathclaim` with the stated
bound since `N^{-1/5} ≤ R^{-1}`; evaluation is `1`-Lipschitz, so Cauchy–Schwarz gives
`eq:benchmark`; exchangeability gives the tagged error `E sup_s |Z_1^N − Z_1^0|² = E D_N^*`.

`rec_conclusions` composes `rec_original_transfer` (`E D_N^* ≤ C/R_N` for `N ≥ N₀`) with
`rec_assembly_unconditional` (`R_N ≤ N^{1/300} ≤ N^{1/5}` from `prep_R_bound`), and states the
result in exactly the shape of the second, third and fourth conjuncts of the frozen `thm_simple`
(same binders, window, `C_T` and `C` before `ν`, rate `C exp(−min(log(1/ν_N), log(N^{2/3}ν_N))/100)`
for both the path-law squared `W₂` error and the tagged squared error). The two limits follow
from `R_N → ∞` (`Γ_N → ∞`, `tendsto_gammaN_atTop`).
-/

namespace TerminalFieldCoulomb.Recovery

open Set MeasureTheory ProbabilityTheory Filter Function Topology
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Potential TerminalFieldCoulomb.Existence TerminalFieldCoulomb.Hierarchy
  TerminalFieldCoulomb.Glassey TerminalFieldCoulomb.Prep

/-- **`rec_conclusions`** (the corresponding source passage): `eq:benchmark`, `eq:pathclaim` with the frozen rate, and the
tagged error, in the frozen `thm_simple` form, for any global collision-free solutions. -/
theorem rec_conclusions {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f) {T : ℝ} (hT : 0 < T)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.sqrt (Real.log N)) →
      (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N (ν N) (X₀ N) (V₀ N) (W N) (X N) (V N),
          Tendsto (fun N => ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
              wasserstein 1 (empiricalMeasure fun i => phase (X N t.toNNReal ω i) (V N t.toNNReal ω i))
                (densityLaw (f t)) ∂P N) atTop (𝓝 0) ∧
          Tendsto (fun N => ∫⁻ ω,
              wasserstein 2 (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N) atTop (𝓝 0) ∧
          ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N,
            (∫⁻ ω, wasserstein 2
                (empiricalMeasure fun i => particlePath T (X N) (V N) (hS N).2.1 ω i)
                ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)))) := by
  obtain ⟨Cw, hCw, C, hC, H⟩ := rec_original_transfer hf₀ hf hfs hT hΦ
  obtain ⟨K, hK, HA⟩ := rec_assembly_unconditional hf₀ hT hf hfs hΦ
  refine ⟨Cw, 2 * C + K, fun ν hpos hν0 hwin => ?_⟩
  obtain ⟨N0, hN0⟩ := H ν hpos hν0 hwin
  obtain ⟨c, hc, hw⟩ := hwin
  have hΓ := tendsto_gammaN_atTop hpos hν0 (hCw.trans_lt hc) hw
  have hRt : Tendsto (fun N : ℕ => RParam N (ν N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hΓ.atTop_div_const (by norm_num))
  have hlim : Tendsto (fun N : ℕ => (2 * C + K) / RParam N (ν N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hRt
  intro Ω _ P _ X₀ V₀ W X V hL hS
  -- the per-`N` bounds
  have hbd : ∀ N, max N0 1 ≤ N →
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
    intro N hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hνN := hpos N hN1
    have hR0 : 0 < RParam N (ν N) := Real.exp_pos _
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN5 : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / RParam N (ν N) := by
      have h1 : RParam N (ν N) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
        (RParam_le_rpow hN1 hνN).trans
          (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
      rw [Real.rpow_neg (by positivity), one_div (RParam N (ν N))]
      exact inv_anti₀ hR0 h1
    have hD := hN0 N ((le_max_left _ _).trans hN) (Ω N) (P N) (X₀ N) (V₀ N) (W N) (X N) (V N)
      (hL N) (hS N)
    obtain ⟨h1, h2, h3⟩ := HA N hN1 (Ω N) (P N) (X₀ N) (V₀ N) (W N) (X N) (V N) (ν N) (hL N)
      (hS N) C (RParam N (ν N)) hC hR0 hN5 hD
    exact ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · have hs : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.sqrt ((2 * C + K) / RParam N (ν N))))
        atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (max N0 1)] with N hN using (hbd N hN).2.1
  · have hs : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 * C + K) / RParam N (ν N)))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (max N0 1)] with N hN using (hbd N hN).1
  · filter_upwards [eventually_ge_atTop (max N0 1)] with N hN hN0'
    obtain ⟨h1, -, h3⟩ := hbd N hN
    rw [← div_RParam_eq_exp]
    refine ⟨h1, (h3 hN0').trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TerminalFieldCoulomb.Recovery
