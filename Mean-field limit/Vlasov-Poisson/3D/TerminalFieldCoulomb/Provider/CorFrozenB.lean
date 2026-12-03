import Mathlib
import TerminalFieldCoulomb.Frozen.IsAdmissibleDatum
import TerminalFieldCoulomb.Frozen.IsC1VlasovPoissonSolution
import TerminalFieldCoulomb.Frozen.HasLocallyBoundedSupport
import TerminalFieldCoulomb.Frozen.IsCharacteristicFlow
import TerminalFieldCoulomb.Frozen.CharacteristicPath
import TerminalFieldCoulomb.Frozen.Wasserstein
import TerminalFieldCoulomb.Frozen.EmpiricalMeasure
import TerminalFieldCoulomb.Frozen.DensityLaw
import TerminalFieldCoulomb.Frozen.IsStandardLaunch
import TerminalFieldCoulomb.Frozen.IsGlobalCollisionFreeSolution
import TerminalFieldCoulomb.Frozen.PathwiseUnique
import TerminalFieldCoulomb.Frozen.ParticlePath
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Recovery.CorFrozenInternal

 






namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Provider

/-- Corollary 1.2 (cor:frozen), second case, the corresponding source passage; proved internally (no trusted input). -/
theorem cor_frozen_b_proof {T : ℝ} (hT : 0 < T := by assumption) {f₀ : Phase → ℝ}
    (hf₀ : IsAdmissibleDatum f₀ := by assumption) {f : ℝ → Phase → ℝ}
    (hf : IsC1VlasovPoissonSolution 1 f₀ f := by assumption)
    (hfs : HasLocallyBoundedSupport f := by assumption)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ := by assumption) :
    ∃ C : ℝ, ∀ L : ℕ → ℝ, Tendsto (fun N : ℕ => L N / Real.sqrt (Real.log N)) atTop atTop →
      Tendsto (fun N : ℕ => L N / Real.log N) atTop (𝓝 0) →
      (∀ N, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space),
          IsStandardLaunch P N f₀ X₀ V₀ W →
            (∃ X V, IsGlobalCollisionFreeSolution P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W X V) ∧
              PathwiseUnique P N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) X₀ V₀ W) ∧
      (∀ (Ω : ℕ → Type) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
          [∀ N, IsProbabilityMeasure (P N)]
          (X₀ V₀ : ∀ N, Ω N → Fin N → Space) (W : ∀ N, Fin N → ℝ≥0 → Ω N → Space)
          (X V : ∀ N, ℝ≥0 → Ω N → Fin N → Space),
          (∀ N, IsStandardLaunch (P N) N f₀ (X₀ N) (V₀ N) (W N)) →
          ∀ hS : ∀ N, IsGlobalCollisionFreeSolution (P N) N ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)) (X₀ N) (V₀ N) (W N) (X N) (V N),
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
                (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100))) ∧
            (∫⁻ ω, edist (particlePath T (X N) (V N) (hS N).2.1 ω ⟨0, hN⟩)
                (characteristicPath T f Φ hΦ (phase (X₀ N ω ⟨0, hN⟩) (V₀ N ω ⟨0, hN⟩))) ^ 2 ∂P N ≤
              ENNReal.ofReal (C * Real.exp
                (-(min (Real.log (1 / ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N)))) (Real.log ((N : ℝ) ^ (2 / 3 : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (L N))))) / 100)))) :=
  Recovery.cor_frozen_b_internal T hT f₀ hf₀ f hf hfs Φ hΦ

end Provider

end TerminalFieldCoulomb
