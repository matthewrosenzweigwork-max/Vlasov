module
public import KineticRiesz.Pro.PacketScale
public import KineticRiesz.Pro.PacketLimit
public import KineticRiesz.Pro.TailLaw
public import KineticRiesz.Pro.GlobalFamily

/-! Small coupling, scattering data and rescaling, lines 7593–7652.
The conformal estimates are used for the datum and its velocity reflection.
This module is a consumer of these estimates, with no frozen theorem imports. -/
set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneH.Packet
open MeasureTheory Set Filter Topology KineticRiesz
open scoped ContDiff
variable {d : ℕ}

open KineticRiesz.LaneH
open KineticRiesz.LaneA.LocalUniq (vflip)

theorem unit_flow {s κ A : ℝ} (hs : 0 < s) (hsd : s < d) (ha : 0 < A)
    (hrel : κ * A ^ s = 1) {g : Phase d → ℝ} {f : ℝ → Phase d → ℝ}
    {Φ : ℝ → Phase d → Phase d}
    (hsol : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ g a b f ∧
      (∀ f', IsSmoothRieszSol s κ g a b f' → ∀ t ∈ Icc a b, f' t = f t) ∧
      IsSmoothCharFlow s κ f a b Φ) :
    ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      IsUniqueSmoothSol s (scaleDatum A g) a b (packetScale A f) ∧
      IsSmoothCharFlow s 1 (packetScale A f) a b (flowScale A Φ) := by
  intro a b ha' hb
  obtain ⟨hf,hu,hΦ⟩ := hsol (a/A) (b/A)
    (div_nonpos_of_nonpos_of_nonneg ha' ha.le) (div_nonneg hb ha.le)
  have h₁ := isUniqueSmoothSol_packetScale ⟨hs,hsd⟩ ha hrel hf hu
  have h₂ := isSmoothCharFlow_packetScale (Or.inl ⟨hs,hsd⟩) ha hf hΦ
  rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne'] at h₁ h₂
  rw [hrel] at h₂
  exact ⟨h₁,h₂⟩

theorem packet_from_estimates (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hsd : s < d)
    (hconf : ∀ g : Phase d → ℝ, IsProbDensity g → ContDiff ℝ ∞ g →
      HasCompactSupport g → ConformalBounds s g) :
    ∃ G : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d, ∃ Uplus Uminus : Phase d → Pos d,
      ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) ∧
      (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ) ∧
      (∃ C : ℝ, ∀ t x, |spatialDensity (G t) x| ≤ C * (1 + |t|) ^ (-(d : ℝ))) ∧
      (∃ M : ℝ, ∀ z ∈ tsupport (G 0), ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uplus atTop (tsupport (G 0)) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Uminus atBot (tsupport (G 0)) ∧
      AEMeasurable Uplus (densMeas (G 0)) ∧ Integrable Uminus (densMeas (G 0)) ∧
      (densMeas (G 0)).map Uminus = (densMeas (G 0)).map (fun z => swapFirstTwo hd (Uplus z)) ∧
      ∫ z, Uminus z ∂(densMeas (G 0)) = 0 ∧
      Integrable (fun z => (Uminus z ⟨0, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      Integrable (fun z => (Uminus z ⟨1, by omega⟩) ^ 2) (densMeas (G 0)) ∧
      ∫ z, (Uminus z ⟨0, by omega⟩) ^ 2 ∂(densMeas (G 0)) ≠
        ∫ z, (Uminus z ⟨1, by omega⟩) ^ 2 ∂(densMeas (G 0)) := by
  obtain ⟨r, hr, hfree⟩ := positive_free_radius hd hs hsd
  let g := datum hd r
  have hsm := datum_contDiff hd r
  have hc := datum_hasCompactSupport hd hr.1
  have hp := datum_isProbDensity hd hr.1
  obtain ⟨hpr, hsr, hcr⟩ := datum_vflip hp hsm hc
  obtain ⟨κ₀, hκ₀, C, F, Ψ, hfamily⟩ := global_family (Or.inl ⟨hs, hsd⟩) hp hsm hc
    (hconf g hp hsm hc) (hconf _ hpr hsr hcr)
  obtain ⟨hJ, hlim⟩ := packet_integral_limit hd hs hsd hp hsm hc hκ₀ F
    (fun κ hκ T hT => ((hfamily κ hκ).2.1 0 T le_rfl hT.le).1)
    (fun κ hκ => (hfamily κ hκ).2.2.2)
  obtain ⟨κ, hk, hsmall, hpos⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hκ₀)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).and
        (hlim.eventually (lt_mem_nhds hfree)))).exists
  obtain ⟨hinit, hsol, hρ, hF⟩ := hfamily κ hk
  have hf := fun a b ha hb => (hsol a b ha hb).1
  have hΨ := fun a b ha hb => (hsol a b ha hb).2.2
  obtain ⟨Up, Um, hM, hup, hum, cp, cm, -⟩ := velocity_limits hs hsd hc hf hΨ hF
  have hi := moment_identity_infty hd hs hsd hc hf hΨ hM hup (hJ κ hk)
  rw [datum_packetB_zero, sub_zero] at hi
  have hV : 0 < ∫ z, packetB hd (Up z) (Up z) ∂(densMeas g) := by
    rw [hi]
    exact mul_pos (mul_pos (by norm_num) hk.1) hpos
  let A := κ ^ (-1 / s)
  have ha : 0 < A := packet_scale_pos hk.1
  have ha1 : 1 ≤ A := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hk.1 hsmall.2.le
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le)
  let G := packetScale A (F κ)
  let Φ := flowScale A (Ψ κ)
  have h0 : G 0 = scaleDatum A g := by simp only [G, packetScale, zero_div, hinit, g]
  have hG : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
      IsUniqueSmoothSol s (G 0) a b G ∧ IsSmoothCharFlow s 1 G a b Φ := by
    rw [h0]
    exact unit_flow hs hsd ha (packet_scale_rel hs hk.1) hsol
  have hreg : ContDiff ℝ ∞ (G 0) ∧ HasCompactSupport (G 0) ∧ IsProbDensity (G 0) := by
    rw [h0]
    exact scaleDatum_regular ha hsm hc hp
  have : IsFiniteMeasure (densMeas (G 0)) :=
    isFiniteMeasure_withDensity_ofReal hreg.2.2.2.1.hasFiniteIntegral
  let L := scaleLs d A
  have hP : TendstoUniformlyOn (fun t z => (Φ t z).2) (Up ∘ L) atTop (tsupport (G 0)) := by
    rw [h0]
    exact scale_uniform (tendsto_id.atTop_div_const ha) hup
  have hN : TendstoUniformlyOn (fun t z => (Φ t z).2) (Um ∘ L) atBot (tsupport (G 0)) := by
    rw [h0]
    exact scale_uniform (tendsto_id.atBot_div_const ha) hum
  refine ⟨G, Φ, Up ∘ L, Um ∘ L, hreg.1, hreg.2.1, hreg.2.2, hG,
    ⟨_, scale_density_decay ha1 hρ⟩, ?_, hP, hN, (cp.comp L.continuous).aemeasurable,
    packet_integrable_of_continuous hreg.2.1 (cm.comp L.continuous), ?_⟩
  · rw [h0]
    obtain ⟨M,hM'⟩ := hM
    exact ⟨M, fun z hz t => hM' _ (scaleDatum_support hz) (t / A)⟩
  · refine packet_anisotropy hd hs hsd h0 (fun a b ha hb => (hG a b ha hb).1)
      (fun a b ha hb => (hG a b ha hb).2) hP hN (cp.comp L.continuous) (cm.comp L.continuous)
      (fun i => packet_integrable_of_continuous hreg.2.1 ?_) ?_
    · exact ((PiLp.continuous_apply 2 _ i).comp (cm.comp L.continuous)).pow 2
    · rw [h0]
      exact hV.trans_eq (integral_scaleDatum ha hsm.continuous.measurable
        (fun z => packetB hd (Up z) (Up z))
        ((continuous_const.clm_apply cp).clm_apply cp)).symm

#print axioms packet_from_estimates
end KineticRiesz.Impl.LaneH.Packet
