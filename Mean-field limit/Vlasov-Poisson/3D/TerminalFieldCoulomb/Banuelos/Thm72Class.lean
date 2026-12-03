import Mathlib
import TerminalFieldCoulomb.Banuelos.StrongRange

open MeasureTheory Set Metric Convolution ContinuousLinearMap FourierTransform
open scoped ENNReal

/-!
# Bañuelos Thm 7.2, primary form (dense class `L¹ ∩ L^p`)

the primary statement is
`∀ B, ∃ C, ∀ K, ∀ p ≥ 2, ∀ f ∈ L¹ ∩ L^p, ‖K ⋆ f‖_p ≤ C (p-1) ‖f‖_p`
for the Bochner convolution `K ⋆ f (x) = ∫ K(x-y) f(y) dy` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`,
with the source hypotheses `K ∈ L²`, `|K̂| ≤ B` (`L²` Fourier transform of the complexified `K`,
Mathlib normalisation), `K` differentiable off `0` (in particular `C¹` off `0`), and
`|∇K(x)| ≤ B |x|^{-(n+1)}`; `C` depends only on `n` and `B`.
-/

namespace TerminalFieldCoulomb.Banuelos

/-- **Bañuelos Thm 7.2 (class form).** -/
theorem banuelos_thm_7_2_class (n : ℕ) (hn : 0 < n) (B : ℝ) :
    ∃ C : ℝ, ∀ K : EuclideanSpace ℝ (Fin n) → ℝ, ∀ hK : MemLp K 2 volume,
      (∀ᵐ ξ, ‖(⇑(𝓕 (hK.ofReal.toLp (fun x => (K x : ℂ)) :
          Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) :
          Lp (α := EuclideanSpace ℝ (Fin n)) ℂ 2 volume)) ξ‖ ≤ B) →
      (∀ X, X ≠ 0 → DifferentiableAt ℝ K X) →
      (∀ X, X ≠ 0 → ‖gradient K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹) →
      ∀ p : ℝ, 2 ≤ p → ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp f 1 volume → MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (K ⋆[mul ℝ ℝ] f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * (p - 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  refine ⟨cFin n B B, fun K hK hF hdiff hgrad p hp f hf1 hfp => ?_⟩
  have hB : 0 ≤ B := nonneg_of_ae_fourier_bound hF
  have hgrad' : ∀ X, X ≠ 0 → ‖fderiv ℝ K X‖ ≤ B * (‖X‖ ^ (n + 1))⁻¹ :=
    (fderiv_bound_iff_gradient_bound K _).2 hgrad
  have hker : CZKernel n K B B :=
    { meas := measurable_of_differentiableAt_off_zero hdiff
      l2 := lintegral_enorm_sq_ne_top_of_memLp hK
      hA := hB
      hB := hB
      hL2 := hL2_of_fourier_bound hK Filter.EventuallyEq.rfl hF
      diff := hdiff
      grad := hgrad' }
  exact strong_class_ge_two hn hker hp hf1.aestronglyMeasurable hf1 hfp

end TerminalFieldCoulomb.Banuelos
