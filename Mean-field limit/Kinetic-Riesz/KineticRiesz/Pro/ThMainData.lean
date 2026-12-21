module

public import KineticRiesz.Pro.ThMainRestore
public import KineticRiesz.Pro.ClassSurvival
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

variable {q : ℕ} {hq : 2*q ≤ d} {f : Phase d → ℝ}

open KineticRiesz.Impl.LaneA KineticRiesz.Pro.Class
open KineticRiesz.Impl.LaneA.ThClassPathMeas KineticRiesz.Impl.LaneE.Criterion
variable {β η lam A A' A'' R θ : ℝ} {nG m : ℕ → ℕ}
    {side : (N : ℕ) → Fin (nG N) → Fin q → ℕ}
    {Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))}
    {Φ : ℝ → Phase d → Phase d}

def smoothData (f : Phase d → ℝ) (hq : 2*q ≤ d) (θ : ℝ) (nG : ℕ → ℕ)
    (side : (N : ℕ) → Fin (nG N) → Fin q → ℕ) : Prop :=
  ∃ (Ξ : (N : ℕ) → Measure (DataSp d q (nG N) (side N))) (b : ℕ → ℝ),
    (∀ n, 0 < b n) ∧ (∀ n, b n < 1) ∧ Tendsto b atTop (𝓝 0) ∧
    (∀ N, IsProbabilityMeasure (Ξ N)) ∧
    (∀ᶠ N in atTop, rawQ f (1-b N) (arrayLaw hq N (Ξ N))) ∧
    (∀ k, 1 ≤ k → Tendsto (fun n => klDiv (marg k n (arrayLaw hq (k+n) (Ξ (k+n))))
      (prodLaw f k)) atTop (𝓝 0)) ∧
    (∀ᶠ N in atTop, between_cap hq ((4 : ℝ≥0∞) • (densMeas f).prod (densMeas f)) (Ξ N)) ∧
    (∀ᶠ N in atTop, (Ξ N).map Prod.fst ≤ (2 : ℝ≥0∞) • prodLaw f (nG N)) ∧
    (∀ᶠ N in atTop, ∀ᵐ ξ ∂Ξ N, NoiseOK θ ξ.2.1 ξ.2.2)

