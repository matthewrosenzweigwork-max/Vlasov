module
public import KineticRiesz.Pro.BootTimes
public import KineticRiesz.Pro.GlobalLate
public import KineticRiesz.Pro.TopLate
public import KineticRiesz.Pro.JetConformal

/-! # Estimate of the averaged terminal jets on the actual solution
Take the conformal time corresponding to a late physical time and the same
inverse graph as in the formula for the density. Every spatial field
average uses the rescaled solution at the intermediate integration time. -/

set_option autoImplicit false
public section
noncomputable section
namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneH.RemStab KineticRiesz.Impl.LaneH.G4b
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ} {s κ T : ℝ} {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ}

open KineticRiesz.Pro.Top
variable {m : ℕ} {δ : ℝ}

theorem terminal_average (hd : 2 ≤ d) (hm : 8 ≤ m) (hs : 0 < s ∧ s < d)
    (hδ : 0 < δ) (hδs : δ < s) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) :
    TerminalAverage s δ m f₀ := by
  intro K L hK hL M hM
  obtain ⟨_,hGc,_⟩ := sheared_datum_bounds hsm hc m
  obtain ⟨N,R,hN,hI⟩ := integration_interval hm hs hδs hc M hM
  obtain ⟨c,D,hc',hD,havg⟩ := late_average hd hm hs hδ hδs hGc K L N M R hK hL hN hM.le
  refine ⟨D,hD,?_⟩
  filter_upwards [hI c hc'] with k hk
  intro T hT F Φ hF hΦ t ht ht1 hb W hW y L' hL' hLs
  obtain ⟨hE,hY,hq⟩ := hk.2.2 T hT F Φ hF hΦ t ht ht1 hb
  obtain ⟨_,hτ1,he,hqτ⟩ := confT_inv ht.1
  have hτ : 1/2 ≤ t/(1+t) := by
    rw [le_div_iff₀ (by linarith : 0 < 1+t)]
    linarith
  have htτ := he.le.trans ht.2
  obtain ⟨hEs,hEc,hYs,hYc,hode⟩ :=
    packet_regularity hs hT hF hΦ (by linarith) hτ1 htτ
  obtain ⟨hEj,hYj⟩ := conformal_joint hs hT hF hΦ hτ1 htτ
  have h := havg _ k hτ hτ1 hk.2.1 (shearedY Φ) (confE s F) hEs hE hEc hYs hYc
    hode hY (hYj.of_le (by simp)) (hEj.of_le (by simp)) hq W hW y L' hL' hLs
  rw [abs_of_pos hk.1, hqτ, Real.inv_rpow (by linarith : 0 ≤ 1+t),
    ← Real.rpow_neg (by linarith : 0 ≤ 1+t), neg_neg] at h
  exact h

#print axioms terminal_average
end KineticRiesz.Pro.Packet
