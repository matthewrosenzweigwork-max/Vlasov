module
public import KineticRiesz.Pro.GlobalLate
public import KineticRiesz.Pro.BootFinal

/-! # The bootstrap applied to the differentiated density -/

set_option autoImplicit false
public section
namespace KineticRiesz.Pro.Packet
open KineticRiesz.Impl.LaneH.Packet
open scoped ContDiff

theorem conformal_of_average {d m : ℕ} {s δ : ℝ} {f₀ : Phase d → ℝ}
    (hs : 0 < s ∧ s < d) (hδ : 0 < δ) (hδs : δ < s) (hm : 8 ≤ m)
    (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    (h : TerminalAverage s δ m f₀) :
    ConformalBounds s f₀ :=
  conformal_of_directions hs hδ hδs hm hp hsm hc
    (actual_late_of_average hs hδs hm hp hsm hc h)

#print axioms conformal_of_average
end KineticRiesz.Pro.Packet
