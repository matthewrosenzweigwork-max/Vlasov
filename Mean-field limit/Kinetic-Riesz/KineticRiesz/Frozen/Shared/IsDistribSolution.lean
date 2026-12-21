module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.Pos

set_option autoImplicit false

public section

namespace KineticRiesz

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Narrowly continuous distributional probability solution of eq:vlasov on `[0,T]` with force `G`,
initial datum `f₀`; integrability clauses make every integral meaningful (R-4, R-A5). -/
@[expose] def IsDistribSolution {d : ℕ} (f₀ : Phase d → ℝ) (T : ℝ)
    (g : ℝ → ProbabilityMeasure (Phase d)) (G : ℝ → Pos d → Pos d) : Prop :=
  ContinuousOn g (Icc 0 T) ∧
  ((g 0 : Measure (Phase d)) = volume.withDensity (fun z => ENNReal.ofReal (f₀ z))) ∧
  (∀ C : Set (Phase d), IsCompact C →
    ∫⁻ t in Ioo 0 T, ∫⁻ z in C, ‖G t z.1‖ₑ ∂(g t : Measure (Phase d)) < ⊤) ∧
  ∀ φ : ℝ × Phase d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T ×ˢ univ →
    IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, G t z.1)) ∂(g t : Measure (Phase d)))
      (Ioo 0 T) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun z => fderiv ℝ φ (t, z) (1, (z.2, G t z.1))) (g t : Measure (Phase d))) ∧
    ∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, G t z.1)) ∂(g t : Measure (Phase d)) = 0

end KineticRiesz
