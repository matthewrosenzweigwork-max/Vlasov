module
public import KineticRiesz.Impl.LaneH.SlowUltra.StageCenters
public import KineticRiesz.Impl.LaneH.GavgEnergyThm

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneH
open scoped ContDiff ENNReal
variable {d : ℕ}

theorem positive_vlasovEnergy_mono {s : ℝ} (hs : 0 < s) {g G : Phase d → ℝ}
    (hGG : VlasovEnergyFinite s G) (h : ∀ z, g z ≤ G z) :
    VlasovEnergyFinite s g ∧ vlasovEnergy s g ≤ vlasovEnergy s G := by
  have hkin : kineticPart g ≤ kineticPart G := by
    unfold kineticPart
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h z) (sq_nonneg _))
  have hr (x : Pos d) : spatialDensityL g x ≤ spatialDensityL G x :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (h (x,v))
  have hpot : interactionPos s g ≤ interactionPos s G := by
    unfold interactionPos
    exact lintegral_mono fun q => mul_le_mul' (mul_le_mul' le_rfl (hr q.1)) (hr q.2)
  refine ⟨⟨hkin.trans_lt hGG.1,hpot.trans_lt hGG.2.1,interactionNeg_lt_top hs g⟩,?_⟩
  simp only [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero]
  linarith [ENNReal.toReal_mono hGG.1.ne hkin,ENNReal.toReal_mono hGG.2.1.ne hpot]

/-- One fixed-stage envelope, independent of the particle number and of almost
every original parameter, for the actual central densities. -/
theorem CompactStage.central_envelope (hd : 2 ≤ d) {s : ℝ} {f G₀ : Phase d → ℝ}
    {k : ℕ} {ε : ℝ} (A : CompactStage hd s f G₀ k ε) (hA : A.CenterBounded)
    (hs : 0 < s) (hsd : s < d)
    (hG : ContDiff ℝ ∞ G₀) (hGK : HasCompactSupport G₀) (hGP : IsProbDensity G₀) :
    ∃ B R H : ℝ, 0 < B ∧ 0 ≤ R ∧ 0 ≤ H ∧ ∀ᵐ ϖ ∂A.π,
      ContDiff ℝ ∞ (gZero G₀ A.ℓ ϖ) ∧ IsProbDensity (gZero G₀ A.ℓ ϖ) ∧
      tsupport (gZero G₀ A.ℓ ϖ) ⊆ closedBall 0 R ∧ (∀ z, gZero G₀ A.ℓ ϖ z ≤ B) ∧
      VlasovEnergyFinite s (gZero G₀ A.ℓ ϖ) ∧ vlasovEnergy s (gZero G₀ A.ℓ ϖ) ≤ H := by
  obtain ⟨U,hU,hAp⟩ := hA
  let Ψ := G4b.packetFun G₀ A.ℓ
  have hΨc : Continuous Ψ := (G4b.contDiff_packetFun hG A.ℓ).continuous
  have hΨK : HasCompactSupport Ψ := G4b.hasCompactSupport_packetFun hGK A.hℓ
  obtain ⟨B₀,hB₀⟩ := hΨK.exists_bound_of_continuous hΨc
  obtain ⟨ρ,hρ⟩ := hΨK.isCompact.isBounded.exists_norm_le
  let B := max 1 B₀
  let R := U + max 0 ρ
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hR : 0 ≤ R := add_nonneg hU (le_max_left _ _)
  let G := (closedBall (0:Phase d) R).indicator fun _ => B
  have hGcap (z : Phase d) : G z ≤ B := indicator_le_self' (fun _ _ => hB.le) _
  have hGK' (z : Phase d) (hz : G z ≠ 0) : ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
    have h : z ∈ closedBall (0:Phase d) R := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    have h := mem_closedBall_zero_iff.1 h
    exact ⟨(norm_fst_le z).trans h,(norm_snd_le z).trans h⟩
  have hGE := vlasovEnergyFinite_of_bdd_box (by omega : 1 ≤ d) hs hsd hGcap hGK'
  have hH : 0 ≤ vlasovEnergy s G := by
    simp only [vlasovEnergy,interactionNeg_eq_zero hs,ENNReal.toReal_zero,sub_zero]
    positivity
  refine ⟨B,R,vlasovEnergy s G,hB,hR,hH,?_⟩
  filter_upwards [hAp] with ϖ hϖ
  have hK : tsupport (gZero G₀ A.ℓ ϖ) ⊆ closedBall 0 R := by
    rw [G4b.gZero_eq_sum]
    exact G4b.tsupport_avg_subset (fun z hz => mem_closedBall_zero_iff.2 ((hρ z hz).trans (le_max_right _ _)))
      (fun j => (norm_le_pi_norm ϖ j : ‖ϖ j‖ ≤ ‖ϖ‖).trans hϖ)
  have hCap (z : Phase d) : gZero G₀ A.ℓ ϖ z ≤ B := by
    have hL : (0:ℝ) < A.L := by exact_mod_cast A.hL
    calc gZero G₀ A.ℓ ϖ z = (1 / (A.L : ℝ)) * ∑ j : Fin A.L, Ψ (z - ϖ j) := by rw [G4b.gZero_eq_sum]
      _ ≤ (1 / (A.L : ℝ)) * ∑ _ : Fin A.L, B := by
        gcongr with j
        exact (le_abs_self _).trans ((hB₀ _).trans (le_max_right _ _))
      _ = B := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  have hDom (z : Phase d) : gZero G₀ A.ℓ ϖ z ≤ G z := by
    by_cases hz : z ∈ closedBall (0:Phase d) R
    · simpa only [G,indicator_of_mem hz] using hCap z
    · change gZero G₀ A.ℓ ϖ z ≤ (closedBall (0:Phase d) R).indicator (fun _ => B) z
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hK hs)),indicator_of_notMem hz]
  obtain ⟨hfE,hfH⟩ := positive_vlasovEnergy_mono hs hGE hDom
  exact ⟨(g4b_gZero_reg ⟨hG,hGK⟩ A.hℓ ϖ).1,G4b.isProbDensity_gZero A.hL hGP A.hℓ ϖ,hK,hCap,hfE,hfH⟩

end KineticRiesz.Impl.LaneH.SlowUltra
