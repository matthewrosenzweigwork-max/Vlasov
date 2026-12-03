import Mathlib
import TerminalFieldCoulomb.Hierarchy.WellposedFull
import TerminalFieldCoulomb.Cube.CubeIndexMerge

/-!
# `thm_cube_internal` (Theorem 6.1, thm:cube, the corresponding source passage, the corresponding source passage)

Internal proof of the frozen `thm_cube` statement (copied verbatim), assembled as in the DEPGRAPH
`thm_cube` (DEPS: cube_index_merge, wellposed_full): well-posedness of `eq:system` from
`Hierarchy.wellposed_full.1` (the corresponding source passage) and the limits, path-law rate and tagged rate, with the
threshold `C_T'` and the rate constant `C` chosen before `ν`, from `Cube.cube_index_merge`
(the corresponding source passage, the corresponding source passage).
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Theorem 6.1 (thm:cube, the corresponding source passage); statement identical to the frozen `thm_cube`. -/
theorem thm_cube_internal (T : ℝ) (hT : 0 < T) (f₀ : Phase → ℝ) (hf₀ : IsAdmissibleDatum f₀)
    (f : ℝ → Phase → ℝ) (hf : IsC1VlasovPoissonSolution 1 f₀ f)
    (hfs : HasLocallyBoundedSupport f)
    (Φ : Phase → ℝ → Phase) (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ C_T' : ℝ, ∃ C : ℝ, ∀ ν : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < ν N) → Tendsto ν atTop (𝓝 0) →
      (∃ c, C_T' < c ∧ ∀ᶠ N : ℕ in atTop,
        c < Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N) / Real.log N ^ (1 / 3 : ℝ)) →
      (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
            (∃ X V, IsGlobalCollisionFreeSolution P N (ν N) X₀ V₀ W X V) ∧
              PathwiseUnique P N (ν N) X₀ V₀ W) ∧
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
                (-(min (Real.log (1 / ν N)) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ν N))) / 100)))) :=
  by
  obtain ⟨C_T', C, H⟩ := Cube.cube_index_merge T hT f₀ hf₀ f hf hfs Φ hΦ
  exact ⟨C_T', C, fun ν hpos hν0 hwin =>
    ⟨fun N hN Ω _ P _ X₀ V₀ W hL =>
      Hierarchy.wellposed_full.1 P N hN (ν N) (hpos N hN) f₀ hf₀ X₀ V₀ W hL,
    H ν hpos hν0 hwin⟩⟩

end TerminalFieldCoulomb.Recovery
