module

public import KineticRiesz.Impl.LaneA.BumpIdent

/-!
# A: second assertion of `rieszTMax_spec` (existence below `T_max`)

`T_max` is the literal supremum (FREEZE-2 `rieszTMax`); below it a solution exists by restriction
(`rieszCharSol_mono`). Stated with the exact binders of `rieszTMax_spec` (candidates_v2 l.76-82).
-/

set_option autoImplicit false

public section

namespace KineticRiesz.LaneA

open MeasureTheory Set
open scoped ENNReal NNReal

theorem rieszTMax_spec_exists {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1)
    (q : ℕ) (hq : 2 * q ≤ d) (f₀ : Phase d → ℝ) (hf₀ : IsRotationAdmissible s q hq f₀) :
    ∀ T : ℝ≥0, (T : ℝ≥0∞) < rieszTMax s f₀ → ∃ Φ, IsRieszCharSol s f₀ T Φ := by
  intro T hT
  unfold rieszTMax at hT
  obtain ⟨T', hT'⟩ := lt_iSup_iff.1 hT
  obtain ⟨⟨Φ, hΦ⟩, hlt⟩ := lt_iSup_iff.1 hT'
  exact ⟨Φ, rieszCharSol_mono hΦ (by exact_mod_cast (ENNReal.coe_lt_coe.1 hlt).le)⟩

end KineticRiesz.LaneA
