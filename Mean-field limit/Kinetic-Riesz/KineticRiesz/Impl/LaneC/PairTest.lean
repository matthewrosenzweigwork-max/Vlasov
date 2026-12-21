module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneC.Elimination
variable {X : Type*}

def pairTest (A : X → X → ℝ) : Prop :=
  ∀ {m : ℕ} (z y : Fin m → X),
    0 ≤ (∑ i, ∑ j, A (z i) (z j)) + (∑ i, ∑ j, A (y i) (y j)) -
      2 * ∑ i, ∑ j, A (z i) (y j)

end KineticRiesz.Impl.LaneC.Elimination
