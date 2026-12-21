module
public import KineticRiesz.Pro.CovPlaneGeometry
public import KineticRiesz.Impl.LaneA.LemEstRot

set_option autoImplicit false
public section
noncomputable section

namespace KineticRiesz.Pro.CovPlane
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneA.LemEst

/-- Every standard product rotation preserves the final two-plane when all coordinates
are paired. General orthogonal transformations of the phase variables are not assumed. -/
theorem full_rot_bandGroup {d q : ℕ} (hq : 2 * q ≤ d) (he : 2 * q = d) (α : Fin q → ℝ) :
    KineticRiesz.Impl.LaneE.X5a.rotLIE q hq α ∈ bandGroup d := by
  intro x
  change coordMask (planeE d) (planeRotation q hq α x) =
    planeRotation q hq α (coordMask (planeE d) x)
  ext i
  rw [coordMask_apply]
  have hi (j : Fin d) : j ∈ planeE d ↔ d - 2 ≤ j.val := by simp [planeE]
  simp only [hi i]
  simp only [planeRotation, WithLp.ofLp_toLp]
  have hr : i.val / 2 < q := by have := i.isLt; omega
  simp only [hr, dite_true]
  have hm (j : Fin d) : (coordMask (planeE d) x).ofLp j =
      if d - 2 ≤ j.val then x.ofLp j else 0 := by
    simpa only [hi j] using coordMask_apply (planeE d) x j
  split_ifs with ht hEven
  · have hf : d - 2 ≤ i.val + 1 := by omega
    simp [hm, ht, hf]
  · have hf : d - 2 ≤ i.val - 1 := by omega
    simp [hm, ht, hf]
  · have hf : ¬ d - 2 ≤ i.val + 1 := by omega
    simp [hm, ht, hf]
  · have hf : ¬ d - 2 ≤ i.val - 1 := by omega
    simp [hm, ht, hf]

end KineticRiesz.Pro.CovPlane
