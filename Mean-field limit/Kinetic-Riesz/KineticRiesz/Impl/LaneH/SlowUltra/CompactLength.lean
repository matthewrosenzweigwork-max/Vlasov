module
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactEasy
public import KineticRiesz.Impl.LaneH.SlowUltra.WeightPhase
public import KineticRiesz.Impl.LaneC.ThmMainEasyImpliesLength
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open KineticRiesz MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

/-- Compact smooth probability data satisfy the exact length hypothesis of
the singular particle theorem with one explicit shared admissible weight. -/
theorem compact_length_actual {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    IsLengthAdmissible (phaseWeight d) f := by
  exact KineticRiesz.Impl.LaneC.thm_main_easy_implies_length (phaseWeight d) f
    phaseWeight_isAdmissible (easyHyp_compact_smooth phaseWeight_pos phaseWeight_smooth hf hfs hfc)

end KineticRiesz.Impl.LaneH.SlowUltra
