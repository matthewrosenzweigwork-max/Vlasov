module

public import KineticRiesz.Pro.Tail
public import KineticRiesz.Impl.LaneH.Packet.Scale

/-!
# The two symmetries of the scaled packet

We use the unit-coupling symmetry theorems after scaling. The involution
(x,v) ↦ (Sx,−Sv) interchanges the incoming and outgoing velocities, up to
a signed permutation. Central symmetry removes the minus sign in the law.
For the quadratic form the signed permutation already reverses its sign.
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open Set MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.LaneA.LocalUniq (vflip vflip_apply)
open KineticRiesz.LaneH (IsUniqueSmoothSol swapFirstTwo)

variable {d : ℕ}

theorem packetB_neg_swap (hd : 2 ≤ d) (v : Pos d) :
    packetB hd (-(swapIso hd v)) (-(swapIso hd v)) = -packetB hd v v := by
  simp [packetB_apply, swapIso_apply, Equiv.swap_apply_def]
  ring

/-- The datum is fixed by the signed swap, which negates the quadratic form. -/
theorem datum_packetB_zero (hd : 2 ≤ d) (r : ℝ) :
    ∫ z, packetB hd z.2 z.2 ∂(densMeas (datum hd r)) = 0 := by
  let σ := phaseIso (swapIso hd) ((swapIso hd).trans (LinearIsometryEquiv.neg ℝ))
  have hσ : MeasurePreserving σ (densMeas (datum hd r)) (densMeas (datum hd r)) :=
    measurePreserving_densMeas σ (measurePreserving_phaseIso _ _) (datum_swap hd r)
  have heq : ∫ z, packetB hd z.2 z.2 ∂(densMeas (datum hd r)) =
      -∫ z, packetB hd z.2 z.2 ∂(densMeas (datum hd r)) := by
    refine (hσ.integral_comp σ.toHomeomorph.measurableEmbedding
      (fun z : Phase d => packetB hd z.2 z.2)).symm.trans ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
    exact packetB_neg_swap hd z.2
  linarith

theorem mapsTo_tsupport_of_symmetry {g : Phase d → ℝ}
    {σ : Phase d ≃ₗᵢ[ℝ] Phase d} (h : ∀ z, g (σ z) = g z) :
    MapsTo σ (tsupport g) (tsupport g) := by
  have hm : MapsTo σ (Function.support g) (Function.support g) := by
    intro z hz
    rw [Function.mem_support, h]
    exact hz
  exact hm.closure σ.continuous

theorem scaled_packet_swap (hd : 2 ≤ d) (A r : ℝ) (z : Phase d) :
    scaleDatum A (datum hd r) (diagO (swapIso hd) (vflip z)) = scaleDatum A (datum hd r) z := by
  simp only [scaleDatum, diagO_apply, vflip_apply, map_neg, ← map_smul]
  exact congrArg ((A ^ d)⁻¹ * ·) (datum_swap hd r (A⁻¹ • z.1, z.2))

theorem scaled_packet_neg (hd : 2 ≤ d) (A r : ℝ) (z : Phase d) :
    scaleDatum A (datum hd r) (diagO (LinearIsometryEquiv.neg ℝ) z) =
      scaleDatum A (datum hd r) z := by
  change (A ^ d)⁻¹ * datum hd r (A⁻¹ • -z.1, -z.2) = _
  rw [smul_neg]
  exact congrArg ((A ^ d)⁻¹ * ·) (datum_neg hd r (A⁻¹ • z.1, z.2))

/-- Change variables by the signed swap on the initial phase space. -/
theorem packetB_incoming (hd : 2 ≤ d) {g : Phase d → ℝ}
    {σ : Phase d ≃ₗᵢ[ℝ] Phase d} {Up Um : Phase d → Pos d}
    (hσ : MeasurePreserving σ (densMeas g) (densMeas g))
    (hrel : ∀ z ∈ tsupport g, Um (σ z) = -swapIso hd (Up z)) :
    ∫ z, packetB hd (Um z) (Um z) ∂(densMeas g) =
      -∫ z, packetB hd (Up z) (Up z) ∂(densMeas g) := by
  have hae : ∀ᵐ z ∂(densMeas g), z ∈ tsupport g := ae_iff.mpr (densMeas_compl_tsupport g)
  rw [← hσ.integral_comp σ.toHomeomorph.measurableEmbedding
    (fun z : Phase d => packetB hd (Um z) (Um z)), ← integral_neg]
  refine integral_congr_ae (hae.mono (fun z hz => ?_))
  beta_reduce
  rw [hrel z hz, packetB_neg_swap]

theorem incoming_moments_ne (hd : 2 ≤ d) {g : Phase d → ℝ}
    {Up Um : Phase d → Pos d}
    (hInt : ∀ i : Fin d, Integrable (fun z => (Um z i) ^ 2) (densMeas g))
    (hneg : ∫ z, packetB hd (Um z) (Um z) ∂(densMeas g) =
      -∫ z, packetB hd (Up z) (Up z) ∂(densMeas g))
    (hpos : 0 < ∫ z, packetB hd (Up z) (Up z) ∂(densMeas g)) :
    ∫ z, (Um z ⟨0, by omega⟩) ^ 2 ∂(densMeas g) ≠
      ∫ z, (Um z ⟨1, by omega⟩) ^ 2 ∂(densMeas g) := by
  have hlt := hneg.trans_lt (neg_lt_zero.mpr hpos)
  simp only [packetB_apply, ← pow_two] at hlt
  rw [integral_sub (hInt _) (hInt _)] at hlt
  exact (sub_neg.mp hlt).ne

/-- The last five conclusions of the frozen packet statement at unit coupling. -/
theorem packet_anisotropy (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    {A r : ℝ} {G : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {Up Um : Phase d → Pos d}
    (h0 : G 0 = scaleDatum A (datum hd r))
    (hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G)
    (hΦ : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s 1 G a b Φ)
    (hp : TendstoUniformlyOn (fun t z => (Φ t z).2) Up atTop (tsupport (G 0)))
    (hm : TendstoUniformlyOn (fun t z => (Φ t z).2) Um atBot (tsupport (G 0)))
    (hUp : Continuous Up) (hUm : Continuous Um)
    (hInt : ∀ i : Fin d, Integrable (fun z => (Um z i) ^ 2) (densMeas (G 0)))
    (hpos : 0 < ∫ z, packetB hd (Up z) (Up z) ∂(densMeas (G 0))) :
    (densMeas (G 0)).map Um = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Up z)) ∧
    ∫ z, Um z ∂(densMeas (G 0)) = 0 ∧
    Integrable (fun z => (Um z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
    Integrable (fun z => (Um z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
    ∫ z, (Um z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
      ∫ z, (Um z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  let N : Pos d ≃ₗᵢ[ℝ] Pos d := LinearIsometryEquiv.neg ℝ
  let σ := phaseIso (swapIso hd) ((swapIso hd).trans N)
  let τ := diagO N
  have hσz (z : Phase d) : σ z = diagO (swapIso hd) (vflip z) := by
    change (swapIso hd z.1, -swapIso hd z.2) = (swapIso hd z.1, swapIso hd (-z.2))
    rw [map_neg]
  have hinv : ∀ z, G 0 (diagO (swapIso hd) (vflip z)) = G 0 z := by
    rw [h0]
    exact scaled_packet_swap hd A r
  have hσg : ∀ z, G 0 (σ z) = G 0 z := fun z => by rw [hσz, hinv]
  have hτg : ∀ z, G 0 (τ z) = G 0 z := by
    rw [h0]
    exact scaled_packet_neg hd A r
  have hσ := measurePreserving_densMeas σ (measurePreserving_phaseIso _ _) hσg
  have hτ := measurePreserving_densMeas τ (measurePreserving_phaseIso N N) hτg
  have hrel : ∀ z ∈ tsupport (G 0), Um (σ z) = -swapIso hd (Up z) := by
    intro z hz
    have hmem := mapsTo_tsupport_of_symmetry hσg hz
    rw [hσz] at hmem ⊢
    exact lim_rev_rel (swapIso hd) (flow_rev_eq hs' hG hΦ (swapIso hd) hinv) hp hm hz hmem
  have hodd := flow_diagO_eq hs' hG hΦ N hτg
  have hoddP : ∀ z ∈ tsupport (G 0), Up (τ z) = -Up z :=
    fun z hz => lim_diagO_rel N hodd hp hz (mapsTo_tsupport_of_symmetry hτg hz)
  have hoddM : ∀ z ∈ tsupport (G 0), Um (τ z) = -Um z :=
    fun z hz => lim_diagO_rel N hodd hm hz (mapsTo_tsupport_of_symmetry hτg hz)
  have hK := densMeas_compl_tsupport (G 0)
  refine ⟨?_, integral_eq_zero_of_odd τ hτ hK hoddM, hInt _, hInt _,
    incoming_moments_ne hd hInt (packetB_incoming hd hσ hrel) hpos⟩
  simpa only [swapIso_apply_eq] using map_eq_of_rel hσ hτ hK (swapIso hd)
    hrel hoddP hUp.measurable.aemeasurable hUm.measurable.aemeasurable

#print axioms datum_packetB_zero
#print axioms packet_anisotropy

end KineticRiesz.Impl.LaneH.Packet
end
