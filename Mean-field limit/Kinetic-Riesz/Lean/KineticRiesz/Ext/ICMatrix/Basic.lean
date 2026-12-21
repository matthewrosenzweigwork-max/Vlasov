module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def icGram (T : X ≃L[ℝ] X) : Mat :=
  Matrix.of fun i j => ∑ k, T (EuclideanSpace.single k 1) i * T (EuclideanSpace.single k 1) j
def icTrace (A : X → Mat) (F : X → X) (z : X) : ℝ :=
  ∑ i, ∑ j, A z i j * fderiv ℝ (fun y => F y i) z (EuclideanSpace.single j 1)
def icAdj (T : X ≃L[ℝ] X) : X →L[ℝ] X := T.toContinuousLinearMap.adjoint
end KineticRiesz.Pro.IC
