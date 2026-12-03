import Mathlib
import TerminalFieldCoulomb.Frozen.PairForce

/-!
# Phase-space setting for the particle system `eq:system`

Carrier `PS N = (Fin N → Space) × (Fin N → Space)` (positions, velocities), the drift
`(x, v) ↦ (v, pairForce N x)`, the additive noise vectors (velocity coordinates scaled by
`√(2ν)`), the collision-free open set and the energy
`H(x, v) = ∑ᵢ |vᵢ|²/2 + (2N)⁻¹ ∑ᵢ ∑ⱼ |xᵢ - xⱼ|⁻¹` (`N` times the source energy of the corresponding source passage;
the diagonal terms vanish since `‖0‖⁻¹ = 0` in Lean).
-/

namespace TerminalFieldCoulomb.Existence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Configurations of `N` particles. -/
abbrev Cfg (N : ℕ) := Fin N → Space

/-- Phase space of `N` particles (positions, velocities). -/
abbrev PS (N : ℕ) := Cfg N × Cfg N

/-- The collision-free open set. -/
def noColl (N : ℕ) : Set (PS N) := {y | ∀ i j, i ≠ j → y.1 i ≠ y.1 j}

/-- Drift of `eq:system` in phase space. -/
noncomputable def drift (N : ℕ) : ℝ → PS N → PS N := fun _ y => (y.2, pairForce N y.1)

/-- Additive-noise vectors, indexed by (particle, coordinate). -/
noncomputable def noiseVec (N : ℕ) (ν : ℝ) : Fin N × Fin 3 → PS N := fun ik =>
  (0, Pi.single ik.1 (Real.sqrt (2 * ν) • EuclideanSpace.single ik.2 (1 : ℝ)))

/-- Energy (times `N`). -/
noncomputable def energy (N : ℕ) (y : PS N) : ℝ :=
  ∑ i, ‖y.2 i‖ ^ 2 / 2 + (2 * (N : ℝ))⁻¹ * ∑ i, ∑ j, ‖y.1 i - y.1 j‖⁻¹

theorem isOpen_noColl (N : ℕ) : IsOpen (noColl N) := by
  have : noColl N = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {y : PS N | y.1 i ≠ y.1 j} := by
    ext y; simp [noColl]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, iInter_true]
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)

theorem coulombForce_zero : coulombForce 0 = 0 := by simp [coulombForce]

theorem pairForce_eq_sum (N : ℕ) (x : Cfg N) (i : Fin N) :
    pairForce N x i = (N : ℝ)⁻¹ • ∑ j, coulombForce (x i - x j) := by
  unfold pairForce
  rw [Finset.sum_erase _ (by simp [coulombForce_zero])]

theorem sum_single_smul (x : Space) : ∑ k, x k • EuclideanSpace.single k (1 : ℝ) = x := by
  ext m
  simp [Pi.single_apply]

theorem sum_noiseVec (N : ℕ) (ν : ℝ) (g : Fin N → Space) :
    ∑ ik : Fin N × Fin 3, g ik.1 ik.2 • noiseVec N ν ik = (0, fun i => Real.sqrt (2 * ν) • g i) := by
  ext : 1
  · simp [noiseVec, Prod.fst_sum]
  · funext i
    simp only [noiseVec, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, smul_comm (g i _) (Real.sqrt (2 * ν)), ← Finset.smul_sum,
        sum_single_smul]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

end TerminalFieldCoulomb.Existence
