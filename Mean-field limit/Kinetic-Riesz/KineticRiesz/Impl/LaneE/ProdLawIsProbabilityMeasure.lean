module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.prodLaw

/-!
# Provider for `KineticRiesz.prodLaw_isProbabilityMeasure` (Lane E, R-E6)

Exports `KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure`. Imports only sealed shared definitions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory

namespace KineticRiesz.Impl.LaneE

/-- `P_0 = f^{⊗N}` is a probability measure when `f` is a probability density (l.119, l.166). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) := by
  have : IsProbabilityMeasure (densMeas f₀) := by
    constructor
    rw [densMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Filter.Eventually.of_forall hf.1), hf.2.2,
      ENNReal.ofReal_one]
  unfold prodLaw
  infer_instance

end KineticRiesz.Impl.LaneE
