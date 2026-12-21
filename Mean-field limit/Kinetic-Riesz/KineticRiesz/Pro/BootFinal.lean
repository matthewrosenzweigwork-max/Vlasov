module

public import KineticRiesz.Pro.BootClosure
public import KineticRiesz.Pro.GlobalBridge

/-! # Conformal estimates from directional bounds at large times -/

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

variable {δ : ℝ} {m : ℕ}

theorem conformal_of_directions (hs : 0 < s ∧ s < d) (hδ : 0 < δ) (hδs : δ < s)
    (hm : 8 ≤ m) (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    (h : ∀ j ≤ m, ∀ I : Fin j → Fin d,
      LateEstimate s δ m f₀ (fun q x => |pdList (List.ofFn I) q x|)) :
    ConformalBounds s f₀ := by
  obtain ⟨M,hM,k1,hk1,hhigh⟩ := uniform_high_of_late hs hδ hp hsm hc h
  obtain ⟨R,K,_,_,hlo⟩ := uniform_low_of_boot hs hδs (show 2 ≤ m by omega) hp hsm hc
  obtain ⟨k2,hk2,hlo⟩ := hlo M hM
  refine ⟨min k1 k2,lt_min hk1 hk2,m,δ,M,K,R,hm,hδs.le,?_⟩
  intro k hk U hU F hF t ht
  have hhi := hhigh k ⟨hk.1,(lt_min_iff.mp hk.2).1⟩ U hU F hF
  exact ⟨hhi t ht,hlo k ⟨hk.1,(lt_min_iff.mp hk.2).2⟩ U hU F hF t ht
    (fun r hr => hhi r ⟨hr.1,hr.2.trans ht.2⟩)⟩

#print axioms conformal_of_directions
end KineticRiesz.Pro.Packet
