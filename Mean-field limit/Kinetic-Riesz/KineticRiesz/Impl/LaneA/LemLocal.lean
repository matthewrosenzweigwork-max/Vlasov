module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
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
public import KineticRiesz.Frozen.Shared.IsProbDensity
public import KineticRiesz.Frozen.Shared.IsSmoothCharFlow
public import KineticRiesz.Frozen.Shared.IsSmoothRieszSol
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.freeFlow
public import KineticRiesz.Frozen.Shared.rieszFieldSmooth
public import KineticRiesz.Frozen.Shared.smoothLifespanBwd
public import KineticRiesz.Frozen.Shared.smoothLifespanFwd
public import KineticRiesz.Impl.LaneA.LemLocalAssembly
public import KineticRiesz.Impl.LaneA.LemLocalDer
public import KineticRiesz.Impl.LaneD.LocalLimit
public import KineticRiesz.Impl.LaneD.L4Exp

/-!
# Provider for `KineticRiesz.lem_local` (quarantined until sealed)

Will export `KineticRiesz.Impl.LaneA.lem_local`. Imported only by the frozen anchor.
-/

public section

set_option autoImplicit false

namespace KineticRiesz.Impl.LaneA
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ENNReal NNReal SchwartzMap

/-- **lem:local** (source l.9599-9607; proof l.9608-9838). Provider for the frozen `KineticRiesz.lem_local`;
statement copied byte-for-byte from the frozen anchor by Workers/D/tools/gen_LemLocal.py.
Proof: L10 assembly (A) of L5 `lemLocal_exist` (F) applied to the L4 export `lemLocal_L4` (D), with
L7's `hDer` discharged by A's `lemLocal_der`. -/
theorem lem_local {d : ℕ} (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    (f₀ : Phase d → ℝ) (hf₀ : IsProbDensity f₀)
    (hreg : (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∨
      ∃ φ : 𝓢(Phase d, ℝ), ⇑φ = f₀) :
    -- (1) unique local smooth rapidly decreasing solution, every fixed coupling
    (∀ κ : ℝ, (∃ τ : ℝ, 0 < τ ∧ ∃ f, IsSmoothRieszSol s κ f₀ (-τ) τ f ∧
        ∀ f', IsSmoothRieszSol s κ f₀ (-τ) τ f' → ∀ t ∈ Icc (-τ) τ, f' t = f t) ∧
      ∀ (a b : ℝ), a ≤ 0 → 0 ≤ b → ∀ (f f' : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f →
        IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f t = f' t) ∧
    -- (2) compact support locally uniformly in time
    (HasCompactSupport f₀ → ∀ (κ a b : ℝ), a ≤ 0 → 0 ≤ b →
      ∀ (f : ℝ → Phase d → ℝ), IsSmoothRieszSol s κ f₀ a b f → ∃ R : ℝ, ∀ t ∈ Icc a b, tsupport (f t) ⊆ Metric.closedBall 0 R) ∧
    -- (3),(4) any fixed finite interval [a,b] ∋ 0, small coupling
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      (∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, |κ| < κ₀ → ∃ f, IsSmoothRieszSol s κ f₀ a b f) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ| < δ →
        ∃ (f : ℝ → Phase d → ℝ) (Φ : ℝ → Phase d → Phase d),
          IsSmoothRieszSol s κ f₀ a b f ∧ IsSmoothCharFlow s κ f a b Φ ∧
          (∀ (f' : ℝ → Phase d → ℝ) (Φ' : ℝ → Phase d → Phase d), IsSmoothRieszSol s κ f₀ a b f' →
            IsSmoothCharFlow s κ f' a b Φ' → ∀ t ∈ Icc a b, f' t = f t ∧ Φ' t = Φ t) ∧
          ∀ t ∈ Icc a b, ∀ z, ‖Φ t z - freeFlow t z‖ < ε) ∧
      (∀ (k : ℕ) (C : Set (Phase d)), IsCompact C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ κ : ℝ, |κ| < δ → ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f ∧
          (∀ f' : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
          ∀ t ∈ Icc a b, ∀ z ∈ C, ∀ j ≤ k,
            ‖iteratedFDeriv ℝ j (f t) z -
              iteratedFDeriv ℝ j (fun z' => f₀ (freeFlow (-t) z')) z‖ < ε)) ∧
    -- (5) continuation criterion at a finite endpoint (forward and backward); "divergence" read as
    -- unboundedness on [0, lifespan) (R-A13), not as tending to infinity
    (HasCompactSupport f₀ → ∀ κ : ℝ,
      (smoothLifespanFwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ b : ℝ≥0, (b : ℝ≥0∞) < smoothLifespanFwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ 0 b f → ∀ t ∈ Icc 0 (b : ℝ),
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B) ∧
      (smoothLifespanBwd s κ f₀ < ⊤ →
        ¬ ∃ R B : ℝ, ∀ a : ℝ≥0, (a : ℝ≥0∞) < smoothLifespanBwd s κ f₀ →
          ∀ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s κ f₀ (-(a : ℝ)) 0 f →
            ∀ t ∈ Icc (-(a : ℝ)) 0,
            tsupport (f t) ⊆ Metric.closedBall 0 R ∧
            ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j (rieszFieldSmooth s (f t)) x‖ ≤ B)) :=
  lemLocal_assembly s hs f₀ hf₀ hreg
    (KineticRiesz.Impl.LaneD.LocalLimit.lemLocal_exist s hs f₀ hf₀ hreg
      (KineticRiesz.Impl.LaneD.L4Exp.lemLocal_L4 s hs f₀ hf₀ hreg))
    (lemLocal_der s hs)

end KineticRiesz.Impl.LaneA
