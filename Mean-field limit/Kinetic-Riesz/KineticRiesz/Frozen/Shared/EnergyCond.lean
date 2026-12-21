module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.NoCollision
public import KineticRiesz.Frozen.Shared.Phase
public import KineticRiesz.Frozen.Shared.VlasovEnergyFinite
public import KineticRiesz.Frozen.Shared.particleEnergy
public import KineticRiesz.Frozen.Shared.vlasovEnergy

/-!
# Frozen definition `KineticRiesz.EnergyCond` (Kinetic_Riesz_Propagation_and_Failure_Proofs_20261213_2113_EST.tex l.130)

FROZEN candidate (one-declaration split; not sealed until the manifest says so). Do not edit.
-/

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz

/-- eq:energy (l.130): `𝔼_{Q_N}|H_N - H(f₀)| → 0`, with `H(f₀)` finite and laws not charging the
collision set (watch W-1; for `s > 0` and `s = 0` the source energy is `+∞` there). -/
def EnergyCond {d : ℕ} (s : ℝ) (f₀ : Phase d → ℝ) (Q : (N : ℕ) → Measure (Config d N)) : Prop :=
  VlasovEnergyFinite s f₀ ∧ (∀ N, Q N {Z | ¬ NoCollision Z} = 0) ∧
    Tendsto (fun N => ∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - vlasovEnergy s f₀| ∂(Q N))
      atTop (𝓝 0)

end KineticRiesz
