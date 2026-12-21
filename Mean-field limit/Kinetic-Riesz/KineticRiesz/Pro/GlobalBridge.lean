module

public import KineticRiesz.Pro.GlobalLow
public import KineticRiesz.Pro.PacketJets
public import KineticRiesz.Pro.BootSupport

/-! # Low derivatives under the original bootstrap

The large-time estimate uses the actual characteristic flow of the solution.
The constants come from the datum before fixing M. The small-coupling
threshold is the only quantity chosen after M.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Pro.Packet

open Set Metric KineticRiesz
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open scoped ContDiff

variable {d : ℕ} {s δ : ℝ} {f₀ : Phase d → ℝ} {m : ℕ}

theorem uniform_low_of_boot (hs : 0 < s ∧ s < d) (hδ : δ < s) (hm : 2 ≤ m)
    (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀) :
    ∃ R K : ℝ, 0 ≤ R ∧ 0 ≤ K ∧ ∀ M > 0, ∃ κ₀ > 0, ∀ κ ∈ Ioo 0 κ₀, ∀ T > 0,
      ∀ f, IsSmoothRieszSol s κ f₀ 0 T f →
      ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, CkB m (M * (1+r)^δ) (confDensity f r)) →
        CkB (m - 2) K (confDensity f t) ∧ tsupport (confDensity f t) ⊆ closedBall 0 R := by
  obtain ⟨R, D, hR, _, hsup⟩ := uniform_support_of_boot hs hδ hm hc
  obtain ⟨K₁, κ₁, hK₁, hκ₁, hearly⟩ := early_density hs hp hsm hc (m-2)
  obtain ⟨ε₀, hε₀, K₂, _, hdens⟩ := density_of_Ysmall (Or.inl hs) hp hsm hc m hm
  refine ⟨R, max K₁ K₂, hR, hK₁.trans (le_max_left _ _), ?_⟩
  intro M hM
  obtain ⟨κ₂, hκ₂, hsup'⟩ := hsup M hM
  obtain ⟨κ₃, hκ₃, hsmall⟩ := packet_small d m s δ (D*M) hs hδ ε₀ hε₀
  refine ⟨min κ₁ (min κ₂ κ₃), lt_min hκ₁ (lt_min hκ₂ hκ₃), ?_⟩
  intro κ hκ T hT f hf t ht hboot
  obtain ⟨h1, h23⟩ := lt_min_iff.mp hκ.2
  obtain ⟨h2, h3⟩ := lt_min_iff.mp h23
  obtain ⟨hsupp, hE⟩ := hsup' κ ⟨hκ.1, h2⟩ T hT f hf t ht hboot
  refine ⟨?_, hsupp⟩
  rcases le_total t 1 with ht1 | ht1
  · have h := hearly κ (by rwa [abs_of_pos hκ.1]) T hT f hf t ht ht1
    exact ⟨h.1, fun j hj x => (h.2 j hj x).trans (le_max_left _ _)⟩
  · obtain ⟨Φ, hΦ⟩ := KineticRiesz.Impl.LaneH.G4b.exists_smoothCharFlow (Or.inl hs) hf le_rfl hT.le
    have hY := hsmall κ ⟨hκ.1,h3⟩ hT hf hΦ t ht (zero_lt_one.trans_le ht1) hE
    have hτ : 1 / 2 ≤ t / (1+t) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + t)]
      linarith
    have h := (hdens hT hf hΦ ht _ ε₀ hτ (confT_inv ht.1).2.1 le_rfl hY).1
    exact ⟨h.1, fun j hj x => (h.2 j hj x).trans (le_max_right _ _)⟩

#print axioms uniform_low_of_boot

end KineticRiesz.Pro.Packet
