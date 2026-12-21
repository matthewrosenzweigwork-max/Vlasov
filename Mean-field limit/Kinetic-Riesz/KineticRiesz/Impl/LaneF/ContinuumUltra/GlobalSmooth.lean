module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.GlobalSmoothCore
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open KineticRiesz

/-- Exact X7g.0 statement of record, using the actual inverse-cube closing bound in the
non-GP range. -/
theorem X7g0_lifespan_top : (∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 < s → KineticRiesz.LaneH.EqLifeRange d s →
    ∀ (f₀ : Phase d → ℝ), IsProbDensity f₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ →
      HasCompactSupport f₀ → smoothLifespanFwd s 1 f₀ = ⊤) :=
  X7g0_lifespan_top_of_closing inversecube_closing

end KineticRiesz.Impl.LaneF.ContinuumUltra
