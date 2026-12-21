module
public import KineticRiesz.Ext.KRDJFlow.Trunc
public import KineticRiesz.Frozen.LaneE.IsBackwardWeakSol

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal
namespace KineticRiesz.Pro.DJ
open KineticRiesz.Impl.LaneE.Criterion
variable {d N : ℕ}

local notation "Y" => Config d N

def WeakTrace {d N : ℕ} (K : Pos d → Pos d) (T : ℝ) : Prop :=
  ∀ {R : ℝ}, 1 ≤ R →
  ∀ (X : GlobalFlow (newtonField (N := N) (truncK R K)))
    {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
  ∀ {uT : Config d N → ℂ} {u : ℝ → Config d N → ℂ}, IsBackwardWeakSol K t uT u →
  ∀ ψ : Config d N → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ X.safe R T →
    (∫ z, (X.test ψ (s,z) : ℂ) * u s z) = ∫ z, (X.test ψ (t,z) : ℂ) * uT z

end KineticRiesz.Pro.DJ
