module

public import KineticRiesz.Impl.LaneH.GibbsUltra.GibbsEntropySigned
public import KineticRiesz.LaneG.FailureAssemblyEnergy
public import KineticRiesz.Impl.LaneH.SlowUltra.CompactWeighted

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneH.GibbsUltra
open MeasureTheory Filter Set Metric KineticRiesz KineticRiesz.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneH.SlowUltra
open scoped ENNReal ContDiff

variable {d : ℕ}

private theorem spatialDensityL_ae_ofReal {f : Phase d → ℝ} (hf : IsProbDensity f) :
    ∀ᵐ y : Pos d, spatialDensityL f y = ENNReal.ofReal (spatialDensity f y) := by
  have hi : Integrable f ((volume : Measure (Pos d)).prod volume) := hf.2.1
  filter_upwards [hi.prod_right_ae] with y hy
  rw [spatialDensity,spatialDensityL,ofReal_integral_eq_lintegral_ofReal hy
    (ae_of_all _ fun v => hf.1 (y,v))]

/-- Signed potential integrals transfer from phase space to the spatial density. -/
theorem signed_spatial_expectation {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    {ψ : Pos d → ℝ} (hψ : Measurable ψ) (hi : Integrable (fun x => ψ x * spatialDensity f x)) :
    Integrable (fun z => ψ z.1) (densMeas f) ∧
      (∫ z, ψ z.1 ∂densMeas f) = ∫ x, ψ x * spatialDensity f x := by
  have hL (F : Pos d → ℝ) (hFm : Measurable F) :
      (∫⁻ z, ENNReal.ofReal (F z.1) ∂densMeas f) =
        ∫⁻ x, ENNReal.ofReal (F x * spatialDensity f x) := by
    rw [KineticRiesz.Impl.LaneG.Failure.lintegral_fst_densMeas hfm hFm.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [spatialDensityL_ae_ofReal hf] with x hx
    rw [hx, mul_comm (F x), ENNReal.ofReal_mul (spatialDensity_nonneg hf.1 x), mul_comm]
  have hp := hL ψ hψ
  have hn := hL (fun x => -ψ x) hψ.neg
  simp only [neg_mul] at hn
  have hJ : Integrable (fun z => ψ z.1) (densMeas f) :=
    integrable_of_lintegral_pos_neg (hψ.comp measurable_fst).aestronglyMeasurable
      (hp ▸ hi.lintegral_lt_top.ne) (hn ▸ hi.neg.lintegral_lt_top.ne)
  exact ⟨hJ, by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hJ,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,hp,hn]⟩

private theorem weighted_signedPair_integrable {s : ℝ} {f : Phase d → ℝ}
    (hf : IsProbDensity f) (hfm : Measurable f) (hfin : VlasovEnergyFinite s f) :
    Integrable fun q : Pos d × Pos d => rieszPotential s (q.1-q.2) *
      spatialDensity f q.1 * spatialDensity f q.2 := by
  have hm : Measurable (spatialDensity f) := hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hV : Measurable fun q : Pos d × Pos d => rieszPotential s (q.1-q.2) :=
    (restore_measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)
  have hL (F : Pos d × Pos d → ℝ) (hF : Measurable F) :
      (∫⁻ p : Phase d × Phase d, ENNReal.ofReal (F (p.1.1,p.2.1))
        ∂((densMeas f).prod (densMeas f))) =
        ∫⁻ q : Pos d × Pos d, ENNReal.ofReal (F q * spatialDensity f q.1 * spatialDensity f q.2) := by
    rw [lintegral_pair_densMeas hfm hF.ennreal_ofReal]
    rw [Measure.volume_eq_prod]
    apply lintegral_congr_ae
    have hρm := KineticRiesz.Impl.LaneG.Failure.measurable_spatialDensityL hfm
    have hp : MeasurableSet {q : Pos d × Pos d |
        spatialDensityL f q.1 = ENNReal.ofReal (spatialDensity f q.1) ∧
        spatialDensityL f q.2 = ENNReal.ofReal (spatialDensity f q.2)} :=
      (measurableSet_eq_fun (hρm.comp measurable_fst) (hm.ennreal_ofReal.comp measurable_fst)).inter
        (measurableSet_eq_fun (hρm.comp measurable_snd) (hm.ennreal_ofReal.comp measurable_snd))
    have ha := (Measure.ae_prod_iff_ae_ae hp).2 ((spatialDensityL_ae_ofReal hf).mono fun x hx =>
      (spatialDensityL_ae_ofReal hf).mono fun y hy => And.intro hx hy)
    filter_upwards [ha] with q hq
    rw [hq.1,hq.2]
    rw [mul_comm (F q * spatialDensity f q.1), ENNReal.ofReal_mul (spatialDensity_nonneg hf.1 q.2),
      mul_comm (F q), ENNReal.ofReal_mul (spatialDensity_nonneg hf.1 q.1)]
    ac_rfl
  obtain ⟨hIP,hIN⟩ := interaction_eq_lintegral hfm s
  rw [hL _ hV] at hIP
  rw [hL (fun q => -rieszPotential s (q.1-q.2)) hV.neg] at hIN
  simp only [neg_mul] at hIN
  refine integrable_of_lintegral_pos_neg
    ((hV.mul (hm.comp measurable_fst)).mul (hm.comp measurable_snd)).aestronglyMeasurable ?_ ?_
  · rw [← hIP]; exact hfin.2.1.ne
  · rw [← hIN]; exact hfin.2.2.ne

/-- The signed modulation is defined for smooth compact data on the entire failure range,
and the real pair integral is exactly the one in the frozen total energy. -/
theorem signedPotential_compact {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {f : Phase d → ℝ} (hf : IsProbDensity f) (hfs : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) :
    ModEnergyWellDefined s f ∧ Measurable (potP s f) ∧
      Integrable (fun z => potP s f z.1) (densMeas f) ∧
      (∫ z, potP s f z.1 ∂densMeas f) = potI s f ∧
      vlasovEnergy s f = ((kineticPart f).toReal + potI s f)/2 := by
  have hd := one_le_d_of_range hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨hρ,hρK,_⟩ := KineticRiesz.Impl.LaneH.Packet.regularity_of_smooth_compact (show 0 < (d:ℝ)/2 by positivity)
    (show (d:ℝ)/2 < d by linarith) hfs hK
  have hfm := hfs.continuous.measurable
  have hV : LocallyIntegrable (rieszPotential (d := d) s) := fun x =>
    ⟨ball 0 (‖x‖+1),isOpen_ball.mem_nhds (by simp),integrableOn_ball_rieszPotential hs _⟩
  have hi (x : Pos d) : Integrable fun y => rieszPotential s (x-y) * spatialDensity f y := by
    have h0 := hV.integrable_smul_left_of_hasCompactSupport
      (hρ.continuous.comp (continuous_const.sub continuous_id)) (KineticRiesz.Impl.LaneH.hasCompactSupport_comp_sub hρK x)
    have h1 := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable h0
    refine h1.congr (ae_of_all _ fun y => ?_)
    change spatialDensity f (x-(x-y)) * rieszPotential s (x-y) = _
    rw [sub_sub_cancel,mul_comm]
  have hm : Measurable (potP s f) :=
    (((restore_measurable_rieszPotential s).comp (measurable_fst.sub measurable_snd)).mul
      (hρ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hfin := vlasovEnergyFinite_of_cc hs hf hfs.continuous hK
  have hIp := weighted_signedPair_integrable hf hfm hfin
  rw [Measure.volume_eq_prod] at hIp
  have hiI : Integrable fun x => potP s f x * spatialDensity f x := by
    apply hIp.integral_prod_left.congr
    refine ae_of_all _ fun x => ?_
    change (∫ y, rieszPotential s (x-y) * spatialDensity f x * spatialDensity f y) = _
    simp_rw [mul_right_comm _ (spatialDensity f x),integral_mul_const,potP]
  obtain ⟨hJ,heJ⟩ := signed_spatial_expectation hf hfm hm hiI
  have he (x : Pos d) : (∫ w : Phase d, rieszPotential s (x-w.1) ∂densMeas f) = potP s f x :=
    (signed_spatial_expectation hf hfm
      ((restore_measurable_rieszPotential s).comp (measurable_const.sub measurable_id)) (hi x)).2
  let : IsProbabilityMeasure (densMeas f) := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_densMeas hf
  have hVm := measurable_rieszPotential_diff (d := d) s
  obtain ⟨hIP,hIN⟩ := interaction_eq_lintegral hfm s
  have hVi : Integrable (fun p : Phase d × Phase d => rieszPotential s (p.1.1-p.2.1))
      ((densMeas f).prod (densMeas f)) :=
    integrable_of_lintegral_pos_neg hVm.aestronglyMeasurable
      (by rw [← hIP]; exact hfin.2.1.ne) (by rw [← hIN]; exact hfin.2.2.ne)
  have hVI := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hVi
  rw [← hIP,← hIN,integral_prod _ hVi] at hVI
  simp_rw [he] at hVI
  change (∫ z, potP s f z.1 ∂densMeas f) = _ at hVI
  rw [heJ] at hVI
  change potI s f = _ at hVI
  refine ⟨⟨hi,hiI⟩,hm,hJ,heJ,?_⟩
  rw [vlasovEnergy,hVI]

end KineticRiesz.Impl.LaneH.GibbsUltra
