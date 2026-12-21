module

public import KineticRiesz.Impl.LaneF.ContinuumUltra.RoughPositiveCore
public import KineticRiesz.Impl.LaneF.ContinuumUltra.IC9

set_option autoImplicit false
@[expose] public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open MeasureTheory Set Filter Topology
open KineticRiesz
open scoped ENNReal NNReal

variable {d : ℕ}

theorem rieszTMax_positive_global (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ min ((d : ℝ) - 2) (max 2 (3 * ((d : ℝ) - 1) / ((d : ℝ) + 2))))
    {q : ℕ} {hq : 2 * q ≤ d} {f : Phase d → ℝ} (hf : IsRotationAdmissible s q hq f) :
    rieszTMax s f = ⊤ :=
  rieszTMax_positive_global_of_closing inversecube_closing hd hs0 hs hf

end KineticRiesz.Impl.LaneF.ContinuumUltra
