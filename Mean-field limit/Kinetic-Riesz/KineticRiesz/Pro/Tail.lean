module

public import KineticRiesz.Pro.TailForward

/-! # Two-sided velocity limits and the infinite-time moment formula -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.Packet

open MeasureTheory Set Filter Topology KineticRiesz
open KineticRiesz.LaneA.LocalUniq
  (vflip vflip_apply vflip_vflip isSmoothRieszSol_rev rieszFieldSmooth_vflip)

variable {d : ℕ} {s κ C : ℝ}
  {f₀ : Phase d → ℝ} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}

/-- Reversing time reverses velocities in both arguments of the flow. -/
theorem velocity_flow_rev {T : ℝ} (hΦ : IsSmoothCharFlow s κ f (-T) 0 Φ) :
    IsSmoothCharFlow s κ (fun t z => f (-t) (vflip z)) 0 T
      (fun t z => vflip (Φ (-t) (vflip z))) := by
  have hm : MapsTo (fun u => -u) (Icc 0 T) (Icc (-T) 0) := fun u hu =>
    ⟨neg_le_neg hu.2, neg_nonpos.mpr hu.1⟩
  refine ⟨fun z => ?_, fun z t ht => ?_⟩
  · simp only [neg_zero, hΦ.1, vflip_vflip]
  · let L : Phase d →L[ℝ] Phase d := (vflip : Phase d ≃ₗᵢ[ℝ] Phase d)
    have hL : ∀ v, L v = (v.1, -v.2) := fun v => vflip_apply v
    have hd := hΦ.2 (vflip z) (-t) (hm ht)
    have hneg : HasDerivWithinAt (fun r : ℝ => -r) (-1) (Icc 0 T) t :=
      (hasDerivAt_neg t).hasDerivWithinAt
    have h1 := hd.scomp t hneg hm
    refine (L.hasFDerivAt.comp_hasDerivWithinAt t h1).congr_deriv ?_
    rw [hL, rieszFieldSmooth_vflip]
    simp only [neg_smul, one_smul, Prod.fst_neg, Prod.snd_neg, neg_neg, add_zero, vflip_apply]

theorem packet_integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure (densMeas f₀)] (hc : HasCompactSupport f₀)
    {u : Phase d → E} (hu : Continuous u) : Integrable u (densMeas f₀) := by
  have hae : ∀ᵐ z ∂(densMeas f₀), z ∈ tsupport f₀ := ae_iff.mpr (densMeas_compl_tsupport f₀)
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hu.continuousOn
  exact ⟨hu.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) (hae.mono hM)⟩

theorem velocity_limits (hs : 0 < s) (hsd : s < d)
    (hc : HasCompactSupport f₀)
    (hf : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ f₀ a b f)
    (hΦ : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s κ f a b Φ)
    (hF : ∀ t x, ‖rieszFieldSmooth s (f t) x‖ ≤ C * (1 + |t|) ^ (-(1 + s))) :
    ∃ Up Um : Phase d → Pos d,
      (∃ M : ℝ, ∀ z ∈ tsupport f₀, ∀ t, ‖(Φ t z).2‖ ≤ M) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Up atTop (tsupport f₀) ∧
      TendstoUniformlyOn (fun t z => (Φ t z).2) Um atBot (tsupport f₀) ∧
      Continuous Up ∧ Continuous Um ∧ Integrable Um (densMeas f₀) ∧
      (∀ i : Fin d, Integrable (fun z => (Up z i) ^ 2) (densMeas f₀)) ∧
      (∀ i : Fin d, Integrable (fun z => (Um z i) ^ 2) (densMeas f₀)) := by
  obtain ⟨Up, hUp, hp, hbp⟩ := forward_velocity_limits (C := C) hs hsd
    (fun T hT => hf 0 T le_rfl hT.le) (fun T hT => hΦ 0 T le_rfl hT.le)
    (fun t ht x => by simpa only [abs_of_nonneg ht] using hF t x)
  have hr : ∀ T : ℝ, 0 < T → IsSmoothRieszSol s κ (fun z => f₀ (vflip z)) 0 T
      (fun t z => f (-t) (vflip z)) := by
    intro T hT
    simpa only [neg_zero, neg_neg] using isSmoothRieszSol_rev (hf (-T) 0 (neg_nonpos.mpr hT.le) le_rfl)
  obtain ⟨U, hU, hm, hbm⟩ := forward_velocity_limits (C := C) hs hsd hr
    (fun T hT => velocity_flow_rev (hΦ (-T) 0 (neg_nonpos.mpr hT.le) le_rfl))
    (fun t ht x => by simpa only [rieszFieldSmooth_vflip, abs_neg, abs_of_nonneg ht] using hF (-t) x)
  let Um (z : Phase d) := -U (vflip z)
  have hUm : Continuous Um := (hU.comp (vflip : Phase d ≃ₗᵢ[ℝ] Phase d).continuous).neg
  have hfin : IsFiniteMeasure (densMeas f₀) :=
    densMeas_init_finite zero_lt_one (hf 0 1 le_rfl zero_le_one) hc
  refine ⟨Up, Um, ?_, hp.tendstoUniformlyOn, ?_, hUp, hUm, packet_integrable_of_continuous hc hUm,
    fun i => packet_integrable_of_continuous hc (((PiLp.continuous_apply 2 _ i).comp hUp).pow 2),
    fun i => packet_integrable_of_continuous hc (((PiLp.continuous_apply 2 _ i).comp hUm).pow 2)⟩
  · obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_snd.continuousOn
    refine ⟨R + ∫ u in Ioi (0 : ℝ), (‖κ‖ * C) * (1 + u) ^ (-(1 + s)), fun z hz t => ?_⟩
    refine le_trans ?_ (add_le_add_left (hR z hz) _)
    rcases le_total 0 t with ht | ht
    · exact hbp z t ht
    · have h := hbm (vflip z) (-t) (neg_nonneg.mpr ht)
      rw [neg_neg, vflip_vflip] at h
      simpa only [vflip_apply, norm_neg] using h
  · refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [tendsto_neg_atBot_atTop.eventually
      (Metric.tendstoUniformly_iff.mp hm ε hε)] with t ht z _
    have h := ht (vflip z)
    rw [neg_neg, vflip_vflip] at h
    rw [show Um z = -U (vflip z) from rfl, ← dist_neg_neg (-(U (vflip z))) ((Φ t z).2), neg_neg]
    simpa only [vflip_apply] using h

#print axioms velocity_flow_rev
#print axioms velocity_limits

/-- Pass to the infinite endpoint in both terms of the finite-time identity.
The time integrability condition is the one furnished by domination and
measurability in the coupling limit. -/
theorem moment_identity_infty (hd : 2 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hc : HasCompactSupport f₀)
    (hf : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothRieszSol s κ f₀ a b f)
    (hΦ : ∀ a b : ℝ, a ≤ 0 → 0 ≤ b → IsSmoothCharFlow s κ f a b Φ)
    {Up : Phase d → Pos d} (hbd : ∃ M : ℝ, ∀ z ∈ tsupport f₀, ∀ t, ‖(Φ t z).2‖ ≤ M)
    (hUp : TendstoUniformlyOn (fun t z => (Φ t z).2) Up atTop (tsupport f₀))
    (hJ : IntegrableOn (fun t => ∫ z, packetB hd z.2 (rieszFieldSmooth s (f t) z.1)
      ∂(densMeas (f t))) (Ioi (0 : ℝ))) :
    ∫ z, packetB hd (Up z) (Up z) ∂(densMeas f₀) - ∫ z, packetB hd z.2 z.2 ∂(densMeas f₀) =
      2 * κ * ∫ t in Ioi (0 : ℝ),
        ∫ z, packetB hd z.2 (rieszFieldSmooth s (f t) z.1) ∂(densMeas (f t)) := by
  have hs' : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs, hsd⟩
  have hfin : IsFiniteMeasure (densMeas f₀) :=
    densMeas_init_finite zero_lt_one (hf 0 1 le_rfl zero_le_one) hc
  have hae : ∀ᵐ z ∂(densMeas f₀), z ∈ tsupport f₀ := ae_iff.mpr (densMeas_compl_tsupport f₀)
  obtain ⟨M, hM⟩ := hbd
  have hv : Tendsto (fun t => ∫ z, packetB hd (Φ t z).2 (Φ t z).2 ∂(densMeas f₀))
      atTop (𝓝 (∫ z, packetB hd (Up z) (Up z) ∂(densMeas f₀))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (M * M)) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hΨ := (flow_mp hs' ht (hf 0 t le_rfl ht.le) (hΦ 0 t le_rfl ht.le) t ⟨ht.le, le_rfl⟩).1
      have hv := continuous_snd.comp hΨ
      exact ((continuous_const.clm_apply hv).clm_apply hv).aestronglyMeasurable
    · refine Eventually.of_forall (fun t => hae.mono (fun z hz => ?_))
      rw [Real.norm_eq_abs]
      have hb := hM z hz t
      exact (abs_packetB_le hd _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hb hb (norm_nonneg _) ((norm_nonneg _).trans hb)) (by norm_num))
    · refine hae.mono (fun z hz => ?_)
      have ht := hUp.tendsto_at hz
      have hdiag : Continuous (fun v : Pos d => packetB hd v v) :=
        ((continuous_const (y := packetB hd)).clm_apply continuous_id).clm_apply continuous_id
      exact (hdiag.tendsto (Up z)).comp ht
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hJ tendsto_id
  refine tendsto_nhds_unique (hv.sub_const _) ((ht.const_mul (2 * κ)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  exact (moment_identity hd hs' ht0 (hf 0 t le_rfl ht0.le) (hΦ 0 t le_rfl ht0.le)
    hc (t := t) ⟨ht0.le, le_rfl⟩).symm

#print axioms moment_identity_infty

end KineticRiesz.Impl.LaneH.Packet
end
