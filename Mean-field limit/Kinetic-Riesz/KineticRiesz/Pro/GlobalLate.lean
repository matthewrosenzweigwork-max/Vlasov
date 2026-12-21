module

public import KineticRiesz.Pro.GlobalTop
public import KineticRiesz.Pro.BootClosure

/-! # Directional estimates from averaging the two terminal tensors -/

set_option autoImplicit false
public section

namespace KineticRiesz.Pro.Packet
open Set Filter Topology MeasureTheory KineticRiesz KineticRiesz.Pro.Top
open KineticRiesz.Impl.LaneH.Packet KineticRiesz.Impl.LaneN.Packet
open KineticRiesz.Impl.LaneSF.Packet.TopOrder
open scoped ContDiff

variable {d m : ℕ} {s δ : ℝ} {f₀ : Phase d → ℝ}

@[expose] def TerminalAverage (s δ : ℝ) (m : ℕ) (f₀ : Phase d → ℝ) : Prop :=
  ∀ K B : ℝ, 1 ≤ K → 0 ≤ B → ∀ M > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ),
    ∀ T > 0, ∀ f Φ, IsSmoothRieszSol s k f₀ 0 T f → IsSmoothCharFlow s k f 0 T Φ →
    ∀ t ∈ Icc 0 T, 1 < t → (∀ r ∈ Icc 0 t, CkB m (M*(1+r)^δ) (confDensity f r)) →
    ∀ W : Phase d → Pos d, Low m K (shearedY Φ (t/(1+t))) W (f₀ ∘ packetShear) →
    ∀ (y : Pos d) (L : Pos d → TopPair d m →L[ℝ] ℝ),
      CkBOn 2 B L → (∀ ξ ∉ Prod.fst '' tsupport (f₀ ∘ packetShear), L ξ = 0) →
      |∫ ξ, L ξ (jets m (shearedY Φ (t/(1+t))) (ξ,W (ξ,y)))| ≤ D*k*(1+t)^δ

theorem actual_late_of_average (hs : 0 < s ∧ s < d) (hδ : δ < s) (hm : 8 ≤ m)
    (hp : IsProbDensity f₀) (hsm : ContDiff ℝ ∞ f₀) (hc : HasCompactSupport f₀)
    (havg : TerminalAverage s δ m f₀) :
    ∀ j ≤ m, ∀ I : Fin j → Fin d,
      LateEstimate s δ m f₀ (fun q x => |pdList (List.ofFn I) q x|) := by
  intro j hj I
  obtain ⟨K,B,C,hK,hB,hC,h⟩ :=
    actual_density_split hs hδ hm hp hsm hc (List.ofFn I) (by simpa using hj)
  refine ⟨C,hC,?_⟩
  intro M hM
  obtain ⟨κ₀,hκ₀,h'⟩ := h M hM
  obtain ⟨D,hD,ha⟩ := havg K B hK hB M hM
  refine ⟨D,hD,?_⟩
  filter_upwards [ha,Ioo_mem_nhdsGT hκ₀] with k hk hk'
  intro T hT f hf t ht ht1 hb y
  obtain ⟨Φ,hΦ⟩ := Impl.LaneH.G4b.exists_smoothCharFlow (Or.inl hs) hf le_rfl hT.le
  obtain ⟨W,hW,hj⟩ := h' k hk' T hT f Φ hf hΦ t ht ht1 hb
  obtain ⟨L,r,hL,hLs,-,hr,he⟩ := hj y
  rw [he,add_comm C]
  exact (abs_add_le _ _).trans (add_le_add
    (hk T hT f Φ hf hΦ t ht ht1 hb W hW y L hL hLs) hr)

#print axioms actual_late_of_average

end KineticRiesz.Pro.Packet
