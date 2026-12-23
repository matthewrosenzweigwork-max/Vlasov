module

public import KineticRiesz.Frozen.Shared.Config
public import KineticRiesz.Frozen.Shared.rieszForce
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# lem:perturb provider: shared (unfrozen, internal) helper definitions for P2 / P4 / P5

`grpOf j` is the group of particle `j` in the `grpConfig` layout (`finProdFinEquiv`, member first);
`extForce s X j` is the un-normalised external Riesz force on particle `j` (all other groups).
The coupling `λ/N` is applied by the consumer.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneG.Perturb

/-- Group index of particle `j` (same convention as the frozen `grpConfig`). -/
@[expose] def grpOf {m n : ℕ} (j : Fin (m * n)) : Fin n := (finProdFinEquiv.symm j).2

/-- External force on particle `j`: `Σ_{j' : grpOf j' ≠ grpOf j} K_s(x_j - x_{j'})`. -/
@[expose] def extForce {d m n : ℕ} (s : ℝ) (X : Config d (m * n)) (j : Fin (m * n)) : Pos d :=
  ∑ j' ∈ Finset.univ.filter (fun j' => grpOf j' ≠ grpOf j), rieszForce s ((X j).1 - (X j').1)

end KineticRiesz.Impl.LaneG.Perturb
