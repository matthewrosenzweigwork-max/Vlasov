import Mathlib
import TerminalFieldCoulomb.Frozen.PhasePoint
import TerminalFieldCoulomb.Frozen.DensityLaw

 



namespace TerminalFieldCoulomb

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- `(X₀ᵢ, V₀ᵢ)` i.i.d. with density `f₀`; `W₁,…,W_N` independent standard 3D Brownian motions
(all `3N` coordinates jointly independent standard real BMs), independent of the initial sample.
Conjuncts, in order: measurable initial sample; measurable noise; Brownian coordinates;
independent coordinates; law `f₀`; i.i.d.; independence of noise and initial sample. -/
def IsStandardLaunch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ)
    (f₀ : Phase → ℝ) (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space) : Prop :=
  (Measurable fun ω => (X₀ ω, V₀ ω)) ∧
  (∀ i t, Measurable (W i t)) ∧
  (∀ i k, IsBrownianReal (fun t ω => W i t ω k) P) ∧
  iIndepFun (fun (ik : Fin N × Fin 3) ω => fun t : ℝ≥0 => W ik.1 t ω ik.2) P ∧
  (∀ i, HasLaw (fun ω => phase (X₀ ω i) (V₀ ω i)) (densityLaw f₀) P) ∧
  iIndepFun (fun i ω => phase (X₀ ω i) (V₀ ω i)) P ∧
  IndepFun (fun ω => (X₀ ω, V₀ ω)) (fun ω i t => W i t ω) P

end TerminalFieldCoulomb
