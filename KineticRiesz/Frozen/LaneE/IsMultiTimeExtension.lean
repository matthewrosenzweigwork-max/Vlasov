module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Order.ProjIcc
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.LaneE.IsBackwardWeakSol
public import KineticRiesz.Frozen.LaneE.IsDJBaseSol
public import KineticRiesz.Frozen.LaneE.IsSymmFn
public import KineticRiesz.Frozen.Shared.Pos

/-!
# Frozen definition `KineticRiesz.IsMultiTimeExtension` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex -)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology SchwartzMap BesselPotentialSpace Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- [DJ26b, Def. B.1]: `Γ` is a consistent multi-time weak-duality extension of `F`: nonnegative
finite measures `Γ^{t_1..t_m}` on `(D^N)^m`, `0 ≤ t_1 < … < t_m`, `m ≥ 1` (`Γ m t` is constrained only
for such `m, t`), with (i) one-time laws, (ii) exchangeability, (iii) consistency (B.1), and
(iv) iterated duality with `ℂ`-valued symmetric `h_j ∈ C_b(D^N; ℂ)`, recursive final data (B.2) and
(B.3). Finite, not probability, measures (mass loss allowed). -/
def IsMultiTimeExtension {d N : ℕ} (K : Pos d → Pos d) (F0 : Config d N → ℝ)
    (F : ℝ → Config d N → ℝ) (Γ : (m : ℕ) → (Fin m → ℝ) → Measure (Fin m → Config d N)) :
    Prop :=
  IsDJBaseSol K F0 F ∧
  (∀ (m : ℕ) (t : Fin m → ℝ), 1 ≤ m → StrictMono t → (∀ j, 0 ≤ t j) →
    IsFiniteMeasure (Γ m t)) ∧
  (∀ t : ℝ, 0 ≤ t →
    (Γ 1 (fun _ => t)).map (fun Y => Y 0) =
      volume.withDensity (fun Z => ENNReal.ofReal (F t Z))) ∧
  (∀ (m : ℕ) (t : Fin m → ℝ), 1 ≤ m → StrictMono t → (∀ j, 0 ≤ t j) →
    ∀ σ : Equiv.Perm (Fin N), (Γ m t).map (fun Y j => Y j ∘ σ) = Γ m t) ∧
  (∀ (m m' : ℕ) (t : Fin m → ℝ) (e : Fin m' ↪o Fin m), 1 ≤ m' → StrictMono t →
    (∀ j, 0 ≤ t j) → (Γ m t).map (fun Y => Y ∘ e) ≤ Γ m' (t ∘ e)) ∧
  ∀ (m : ℕ) (t : Fin m → ℝ) (h : Fin m → BoundedContinuousFunction (Config d N) ℂ)
    (hm : 1 ≤ m), StrictMono t → (∀ j, 0 ≤ t j) → (∀ j (σ : Equiv.Perm (Fin N)) Z,
      h j (Z ∘ σ) = h j Z) →
    ∃ Φ : Fin m → ℝ → Config d N → ℂ,
      (∀ j, ∀ r ∈ Iic (t j), IsSymmFn (Φ j r)) ∧
      (∀ j : Fin m, IsBackwardWeakSol K (t j)
        (fun Z => if hj : (j : ℕ) + 1 < m then h j Z * Φ ⟨(j : ℕ) + 1, hj⟩ (t j) Z else h j Z)
        (Φ j)) ∧
      ∫ Y, ∏ j, h j (Y j) ∂(Γ m t) = ∫ Z, Φ ⟨0, hm⟩ 0 Z * (F0 Z : ℂ)

end KineticRiesz
