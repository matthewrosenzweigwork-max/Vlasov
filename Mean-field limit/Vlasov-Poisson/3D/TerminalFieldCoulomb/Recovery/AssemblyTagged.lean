import Mathlib
import TerminalFieldCoulomb.Recovery.Assembly
import TerminalFieldCoulomb.Recovery.ExchLaw

/-!
# `rec_assembly_generic`, unconditional tagged conjunct (manuscript the corresponding source passage)

The registered `Recovery.rec_assembly_generic` proves conjuncts 1 and 2 and the tagged conjunct only
under the hypothesis `hex` (equal expectations of all tagged errors).  Here `hex` is discharged by
`Recovery.lintegral_tagged_error_eq` (exchangeability, proved from the law invariance of the
launch and pathwise uniqueness; nothing is assumed), so the three conclusions hold with the exact
hypotheses of the frozen `thm_simple` assembly.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open TerminalFieldCoulomb.Transport TerminalFieldCoulomb

/-- **`rec_assembly_generic`, unconditional** (manuscript the corresponding source passage): conjuncts 1 and 2 as in
`rec_assembly_generic`; the tagged error bound holds without the exchangeability hypothesis. -/
theorem rec_assembly_unconditional {f₀ : Phase → ℝ} (hf₀ : IsAdmissibleDatum f₀) {T : ℝ} (hT : 0 < T)
    {f : ℝ → Phase → ℝ} (hf : IsC1VlasovPoissonSolution 1 f₀ f) (hfs : HasLocallyBoundedSupport f)
    {Φ : Phase → ℝ → Phase} (hΦ : IsCharacteristicFlow T f Φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
      (X V : ℝ≥0 → Ω → Fin N → Space) (ν : ℝ), IsStandardLaunch P N f₀ X₀ V₀ W →
      ∀ hS : IsGlobalCollisionFreeSolution P N ν X₀ V₀ W X V,
      ∀ C₁ R : ℝ, 0 ≤ C₁ → 0 < R → (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / R →
      ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (particlePath T X V hS.2.1 ω i)
          (characteristicPath T f Φ hΦ (phase (X₀ ω i) (V₀ ω i))) ^ 2 ∂P ≤
        ENNReal.ofReal (C₁ / R) →
      (∫⁻ ω, wasserstein 2 (empiricalMeasure fun i => particlePath T X V hS.2.1 ω i)
          ((densityLaw f₀).map (characteristicPath T f Φ hΦ)) ^ 2 ∂P ≤
        ENNReal.ofReal ((2 * C₁ + K) / R)) ∧
      (∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T,
          wasserstein 1 (empiricalMeasure fun i => phase (X t.toNNReal ω i) (V t.toNNReal ω i))
            (densityLaw (f t)) ∂P ≤ ENNReal.ofReal (Real.sqrt ((2 * C₁ + K) / R))) ∧
      ∀ hN : 0 < N,
        ∫⁻ ω, edist (particlePath T X V hS.2.1 ω ⟨0, hN⟩)
            (characteristicPath T f Φ hΦ (phase (X₀ ω ⟨0, hN⟩) (V₀ ω ⟨0, hN⟩))) ^ 2 ∂P ≤
          ENNReal.ofReal (C₁ / R) := by
  obtain ⟨K, hK, H⟩ := rec_assembly_generic hf₀ hT hf hfs hΦ
  refine ⟨K, hK, fun N hN Ω _ P _ X₀ V₀ W X V ν hL hS C₁ R hC₁ hR hNR hD => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H N hN Ω P X₀ V₀ W X V ν hL hS C₁ R hC₁ hR hNR hD
  refine ⟨h1, h2, fun hN0 => h3 hN0 fun i => ?_⟩
  exact lintegral_tagged_error_eq hL hS
    (Prescribed.continuous_characteristicPath hT.le hf hfs hΦ).measurable i ⟨0, hN0⟩

end TerminalFieldCoulomb.Recovery
