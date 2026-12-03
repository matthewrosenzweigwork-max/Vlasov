import Mathlib
import TerminalFieldCoulomb.Cube.CubeReduction
import TerminalFieldCoulomb.Cube.UnclippedConclusions
import TerminalFieldCoulomb.Cube.IterationNode
import TerminalFieldCoulomb.Cube.MollifierHalf

/-!
# `cube_index_merge` (the corresponding source passage, the corresponding source passage): merge of the two index regimes

Source the corresponding source passage: "Write `L = log(N^{2/3} ν_N)`. On indices where `L > (log N)^{3/4}` Theorem
`thm:simple` applies. On the remaining indices `L = o(log N)`, which we assume below."
Source the corresponding source passage: "... and (eq:auxpath) and the original-law argument following it prove both
conclusions."

The two regimes are complementary: with `S = {N | (log N)^{3/4} < L_N}`,
`atTop = remainingIndices ν ⊔ (atTop ⊓ 𝓟 S)`.  On `S` the conclusions come from
`cube_reduction`; on the remaining indices from `cube_unclipped_conclusions_of_noclip`, whose
no-clip hypothesis is `cube_iteration_hnc`, for the radial mollifier `φ` supported in `B_{1/2}`
of `exists_radialMollifier_half` (the corresponding source passage).  Limits merge by `Tendsto.sup`; the rates merge by
`eventually_sup` with `C = max C₁ C₂` (the rate is monotone in `C`).  The threshold is the
`C_T'` of the remaining-index regime (`cube_reduction` needs no window premise).
-/

namespace TerminalFieldCoulomb.Cube

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- The index filter splits along `S = {N | (log N)^{3/4} < log(N^{2/3} ν_N)}` (the corresponding source passage). -/
theorem atTop_eq_remainingIndices_sup (ν : ℕ → ℝ) :
    (atTop : Filter ℕ) = remainingIndices ν ⊔
      (atTop ⊓ 𝓟 {N : ℕ | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)}) := by
  have hc : {N : ℕ | Lc N (ν N) ≤ Jc N ^ (3 / 4 : ℝ)} =
      {N : ℕ | Real.log N ^ (3 / 4 : ℝ) < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N)}ᶜ := by
    ext N; simp [Lc, Jc, not_lt]
  rw [remainingIndices, hc, ← inf_sup_left, sup_comm, sup_principal, union_compl_self,
    principal_univ, inf_top_eq]

/-- **`cube_index_merge`** (the corresponding source passage, the corresponding source passage): the conclusions of `thm:simple` (both limits along the
full sequence, and the path-law and tagged rates `C exp(-Γ_N/100)` eventually) hold for every
`ν > 0` with `ν → 0` under the cube window with threshold `C_T'`; `C_T'` and `C` are chosen before
`ν`. -/
theorem cube_index_merge (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T' : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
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
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100))) := by
  obtain ⟨φ, hφ, hφs⟩ := exists_radialMollifier_half
  obtain ⟨Cw, -, C₁, H₁⟩ := cube_unclipped_conclusions_of_noclip hf₀ hf hfs hφ hφs hT hΦ
    (cube_iteration_hnc hf₀ hf hfs hφ hφs hT)
  obtain ⟨C₂, H₂⟩ := cube_reduction T hT f₀ hf₀ f hf hfs Φ hΦ
  refine ⟨Cw, max C₁ C₂, fun ν hpos hν0 hwin Ω _ P _ X₀ V₀ W X V hL hS => ?_⟩
  obtain ⟨a₁, b₁, c₁⟩ := H₁ ν hpos hν0 hwin Ω P X₀ V₀ W X V hL hS
  obtain ⟨a₂, b₂, c₂⟩ := H₂ ν hpos hν0 Ω P X₀ V₀ W X V hL hS
  have hsplit := atTop_eq_remainingIndices_sup ν
  have hm : ∀ {C' : ℝ}, C' ≤ max C₁ C₂ → ∀ N : ℕ,
      ENNReal.ofReal (C' * Real.exp
        (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)) ≤
      ENNReal.ofReal (max C₁ C₂ * Real.exp
        (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)) :=
    fun hC N => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]; exact a₁.sup a₂
  · rw [hsplit]; exact b₁.sup b₂
  · rw [hsplit]
    refine Filter.eventually_sup.2 ⟨?_, ?_⟩
    · filter_upwards [c₁] with N h hN
      obtain ⟨h1, h2⟩ := h hN
      exact ⟨h1.trans (hm (le_max_left _ _) N), h2.trans (hm (le_max_left _ _) N)⟩
    · filter_upwards [c₂] with N h hN
      obtain ⟨h1, h2⟩ := h hN
      exact ⟨h1.trans (hm (le_max_right _ _) N), h2.trans (hm (le_max_right _ _) N)⟩

end TerminalFieldCoulomb.Cube
