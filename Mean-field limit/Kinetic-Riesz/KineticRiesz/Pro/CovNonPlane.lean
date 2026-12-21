module
public import KineticRiesz.Pro.CovComposition

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.Cov
open KineticRiesz.LaneF KineticRiesz.LaneG

def RotationHyp (d : ℕ) (s : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ d/2 ∧ 2 ≤ d-q ∧ orbitExp d s q < 1/4 ∧
    (4 ≤ d-q → Extra d s q)

def AxisHyp (d : ℕ) (s : ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ 2*q < d ∧ 2 ≤ d-q ∧ orbitExp d s q < 1/4 ∧
    (4 ≤ d-q → Extra d s q)

/-- Restricted checking fixture. Outside EqRange the actual admissible index must leave
the last axis fixed. The outside-range full-plane-only case is deliberately not claimed. -/
theorem nonplane (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s)
    (hyp : EqRange d s ∨ RotationHyp d s) (resolve : RotationHyp d s → EqRange d s ∨ AxisHyp d s) :
    UnitCov d s ∧ (EqRange d s → ProductCov d s) ∧ (RotationHyp d s → HorizonCov d s) := by
  have hI : EqRange d s → ProductCov d s := cor_cov_iid d hd s hs0
  have hG (hr : RotationHyp d s) : HorizonCov d s := by
    rcases resolve hr with hR | ⟨q, -, hq, hp, he, hExtra⟩
    · exact horizon_of_reselect d hd s hs0 hR hr
    · exact axial_cov d q hd s hs0 hq hp he hExtra
  refine ⟨?_,hI,hG⟩
  rcases hyp with hr|hr
  · exact unit_of_product (hI hr)
  · exact unit_of_horizon (hG hr)

#print axioms nonplane
#print axioms cor_cov_iid
#print axioms axial_cov
#print axioms horizon_of_reselect

end KineticRiesz.Pro.Cov
