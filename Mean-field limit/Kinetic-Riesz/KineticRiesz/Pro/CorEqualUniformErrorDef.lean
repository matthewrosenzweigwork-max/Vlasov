module
public import KineticRiesz.Pro.ClassSurvivalClose
public import KineticRiesz.Pro.CorEqualOmit
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.EqualGrid
open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneA.ThClassStab
open KineticRiesz.Impl.LaneA.LemEstPicClass KineticRiesz.Impl.LaneA.ThClass
open KineticRiesz.Impl.LaneP.LemEst KineticRiesz.Impl.LaneA KineticRiesz.Impl.LaneT.LemEst KineticRiesz.Pro.Est
variable {d n q N : ℕ} {hq : 2*q ≤ d}
variable {T Tst s c₀ β A A' A'' : ℝ} {h f₀ : Phase d → ℝ} {ζ : Pos d → ℝ}

def OrdinaryUniformError (s : ℝ) (hq : 2*q ≤ d) (f₀ h : Phase d → ℝ)
    (ζ : Pos d → ℝ) (β : ℝ)
    (T Tst A A' A'' B₀ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ ξ H₀ b₀ : ℝ, 0 < ξ ∧ 0 < b₀ ∧
  ∀ H : ℝ, H₀ ≤ H → 0 < H → ∀ bst : ℝ, 0 < bst → bst ≤ b₀ →
  ∀ φ φfar : ℝ → ℝ, IsDyadicPartition bst φ φfar →
  ∀ r₀ : ℝ, 0 < r₀ →
  ∃ D L ε : ℝ, 0 < D ∧ 0 < ε ∧
  ∀ᶠ N in atTop, ∀ Ψ, IsCompFlow s q hq f₀ ζ (count β q N) (side β N q) Tst Ψ →
  ∃ S : Finset ℕ, (∀ k ∈ S, (N : ℝ)^(-B₀) ≤ bst/2^k ∧ bst/2^k ≤ r₀) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      ComparisonError (fun i => densMeas (compDens f₀ Ψ i t))
        (comparisonRegion hq f₀ h Ψ ∅ ∅ H A A' A'' t)
        (residualMagnitude s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst ζ ∅ S t)
        S (repAvgV s hq f₀ h χ H φ (count β q N) (side β N q) Ψ bst t) D L ε ξ


end KineticRiesz.Pro.EqualGrid
