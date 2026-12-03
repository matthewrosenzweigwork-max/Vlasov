import Mathlib
import HRS.Stochastic.SDE
import TerminalFieldCoulomb.Frozen.PathwiseUnique
import TerminalFieldCoulomb.Existence.PathBridge

/-!
# Pathwise uniqueness (supporting estimate `wellposed_full`, uniqueness half)

For a.e. sample path the two solutions are collision-free continuous solutions of the same random
ODE driven by the same continuous noise path, so they agree by `HRS.ode_additive_unique`
(Gronwall on the locally Lipschitz drift off the diagonals).
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Pathwise uniqueness, given a.s. continuity of the noise paths. -/
theorem pathwiseUnique_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (ν : ℝ) (X₀ V₀ : Ω → Fin N → Space) (W : Fin N → ℝ≥0 → Ω → Space)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t => noisePath (fun t i => W i t ω) t) :
    PathwiseUnique P N ν X₀ V₀ W := by
  intro X V X' V' h h'
  filter_upwards [h.2.2.1, h'.2.2.1, h.2.2.2.1, h'.2.2.2.1, h.2.2.2.2, h'.2.2.2.2, hWc]
    with ω h0 h0' hc hc' he he' hw
  have hXc : Continuous fun t => X t ω := continuous_pi fun i => (h.2.1 ω i).1
  have hVc : Continuous fun t => V t ω := continuous_pi fun i => (h.2.1 ω i).2
  have hXc' : Continuous fun t => X' t ω := continuous_pi fun i => (h'.2.1 ω i).1
  have hVc' : Continuous fun t => V' t ω := continuous_pi fun i => (h'.2.1 ω i).2
  have hy := isPathSolution_of_frozenEq (ν := ν) (g := fun t i => W i t ω) hXc hVc hc he
  have hy' := isPathSolution_of_frozenEq (ν := ν) (g := fun t i => W i t ω) hXc' hVc' hc' he'
  have e0 : (X 0 ω, V 0 ω) = (X' 0 ω, V' 0 ω) := by rw [h0.1, h0.2, h0'.1, h0'.2]
  rw [e0] at hy
  have key := HRS.ode_additive_unique (noColl N) (isOpen_noColl N) (drift N)
    (isLocLipschitzDrift_drift N) (noiseVec N ν) _ hw _ hy hy'
    (fun s _ _ => fun i j hij => hc _ i j hij) (fun s _ _ => fun i j hij => hc' _ i j hij)
  intro t
  have := key t t.2 (by simp)
  simp only [toPath, Real.toNNReal_coe, Prod.mk.injEq] at this
  exact this

end TerminalFieldCoulomb.Existence
