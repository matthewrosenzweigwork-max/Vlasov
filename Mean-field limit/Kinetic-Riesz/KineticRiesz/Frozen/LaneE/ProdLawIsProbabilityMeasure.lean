-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.densMeas
public import KineticRiesz.Frozen.Shared.prodLaw
public import KineticRiesz.Impl.LaneE.ProdLawIsProbabilityMeasure

/-!
# Frozen theorem `KineticRiesz.prodLaw_isProbabilityMeasure` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.119, l.166; R-E6)

FROZEN_UNPROVED (DRAFT_SORRY, manifest-bound). Do not edit outside the proof region.
-/

set_option autoImplicit false

public section

open MeasureTheory

namespace KineticRiesz

/-- R-E6: `P_0 = f₀^{⊗N}` is a probability measure (proved from eq:length's "probability density"). -/
theorem prodLaw_isProbabilityMeasure {d : ℕ} {f₀ : Phase d → ℝ} (hf : IsProbDensity f₀)
    (N : ℕ) : IsProbabilityMeasure (prodLaw f₀ N) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KineticRiesz.Impl.LaneE.prodLaw_isProbabilityMeasure hf N
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end KineticRiesz
-- FROZEN_ANCHOR_SUFFIX_END
