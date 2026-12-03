import Mathlib
import TerminalFieldCoulomb.Hierarchy.EnlargedLaunch

/-!
# Product-extension integrals without measurability (advisory A25 b)

For a probability space `(Ω, P)` and the uniform law on `[0,1]`, every `G : Ω → ℝ≥0∞` (no
measurability) satisfies `∫⁻ G ∘ fst = ∫⁻ G` on `P ⊗ Unif[0,1]`, and `Prod.snd` is independent of
`Prod.fst`.
-/

namespace TerminalFieldCoulomb.Recovery

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open TerminalFieldCoulomb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `∫⁻ G ∘ fst = ∫⁻ G` on the product extension, for every `G`. -/
theorem lintegral_comp_fst_unif (G : Ω → ℝ≥0∞) :
    ∫⁻ ω', G ω'.1 ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))) = ∫⁻ ω, G ω ∂P := by
  have hU := isProbabilityMeasure_unif
  refine le_antisymm ?_ ?_
  · refine (lintegral_prod_le (μ := P) (ν := volume.restrict (Icc (0 : ℝ) 1))
      (fun z => G z.1)).trans_eq ?_
    simp
  · have h := lintegral_map_le (μ := P.prod (volume.restrict (Icc (0 : ℝ) 1))) G
      (measurable_fst.aemeasurable)
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at h

/-- `ξ = Prod.snd` is independent of `Prod.fst` on the product extension. -/
theorem indepFun_snd_fst_unif :
    IndepFun (Prod.snd : Ω × ℝ → ℝ) (Prod.fst : Ω × ℝ → Ω)
      (P.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hU := isProbabilityMeasure_unif
  exact (indepFun_prod₀ (μ := P) (ν := volume.restrict (Icc (0 : ℝ) 1)) (X := id) (Y := id)
    measurable_id.aemeasurable measurable_id.aemeasurable).symm

end TerminalFieldCoulomb.Recovery
