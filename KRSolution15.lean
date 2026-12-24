module
public import KRStatements15
public import KineticRiesz.Frozen.LaneG.LemPerturb
public section
/-- Definitional transport from the original Lean proof. -/
theorem PalomarKR15.LaneG.lem_perturb (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) : PalomarKR15.LaneG.PerturbStatement d s := by
  exact KineticRiesz.LaneG.lem_perturb d s hs
end
