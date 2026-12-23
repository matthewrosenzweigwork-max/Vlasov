module
public import KineticRiesz.Ext.ICMatrix.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal ContDiff
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def testBound (A : X → Mat) (M : ℝ) : Prop :=
  ∀ F : X → X, ContDiff ℝ ∞ F → (∀ y, ‖F y‖ ≤ 1) →
    (∫ x, icTrace A F x) ≤ M

end KineticRiesz.Pro.IC
