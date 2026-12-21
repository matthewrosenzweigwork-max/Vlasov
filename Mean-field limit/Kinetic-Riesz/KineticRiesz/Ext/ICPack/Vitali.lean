module
public import KineticRiesz.Ext.ICPack.Geometry

/-! Apply the measurable Vitali theorem on one layer of bounded
eccentricity.  The doubling constant will not enter the estimate. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Function Topology
namespace KineticRiesz.Pro.IC
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Iso" => X ≃L[ℝ] X

def icGood (Q : Iso → X → Prop) (k : ℕ) : Set X :=
  {x | ∃ T : Iso, ‖T.toContinuousLinearMap‖ ≤ (k:ℝ) ∧
    ‖T.symm.toContinuousLinearMap‖ ≤ (k:ℝ) ∧ ∀ᶠ y in 𝓝 x, Q T y}

def icCore (Q : Iso → X → Prop) (m : ℝ) : Set (X × ℝ × Iso) :=
  {p | 0 < p.2.1 ∧ ‖p.2.2.toContinuousLinearMap‖ ≤ m ∧
    ‖p.2.2.symm.toContinuousLinearMap‖ ≤ m ∧
    ∀ y ∈ icEllClosed p.1 p.2.1 p.2.2, Q p.2.2 y}

theorem ic_vitali (Q : Iso → X → Prop) (k : ℕ) (hk : 0 < (k:ℝ)) :
    ∃ u ⊆ icCore Q k, u.Countable ∧
      u.PairwiseDisjoint (fun p => icEllClosed p.1 p.2.1 p.2.2) ∧
      volume (icGood Q k \ ⋃ p ∈ u, icEllClosed p.1 p.2.1 p.2.2) = 0 := by
  let m := (k:ℝ)
  let D := (3*m*m) ^ Module.finrank ℝ X
  have hd : 0 ≤ D := by dsimp only [D,m]; positivity
  refine Vitali.exists_disjoint_covering_ae volume _ _ D.toNNReal
    (fun p => p.2.1 * m) (fun p => p.1) _ ?_ ?_ ?_ ?_ ?_
  · exact fun p hp => icEllClosed_subset _ hp.1 _ hp.2.1
  · intro p hp
    change _ ≤ ENNReal.ofReal D * _
    exact icEllClosed_doubling _ hp.1 hk _ hp.2.2.1
  · intro p hp
    refine ⟨p.1, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (closedBall_mem_nhds _ (div_pos hp.1 hk))
      (icEllClosed_contains _ hp.1 hk _ hp.2.2.1)
  · exact fun p _ => (icEllClosed_compact _ _ _).isClosed
  · intro x hx ε hε
    obtain ⟨T,ht,ht',hq⟩ := hx
    obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hq
    let r := min ε δ / m
    have hr : 0 < r := div_pos (lt_min hε hδ) hk
    have he : r*m = min ε δ := div_mul_cancel₀ _ hk.ne'
    refine ⟨(x,r,T),⟨hr,ht,ht',?_⟩,he.le.trans (min_le_left _ _),rfl⟩
    exact fun y hy => hδ' (closedBall_subset_closedBall
      (he.le.trans (min_le_right _ _)) (icEllClosed_subset x hr T ht hy))

#print axioms ic_vitali
end KineticRiesz.Pro.IC
