module
public import KineticRiesz.Ext.ICLocal.IC5Stress
public import KineticRiesz.Impl.LaneF.ContinuumUltra.ICVelocity

set_option autoImplicit false
public section
namespace KineticRiesz.Impl.LaneF.ContinuumUltra

open Set MeasureTheory Metric Filter KineticRiesz.Impl.LaneI KineticRiesz.Impl.LaneK
open X7gIC5 X7gGP5a X7gJoint

variable {d : ℕ}

/-- Galilean interior forcing cost on exactly the original labels. -/
theorem labelInterior_eq {s : ℝ} (hs0 : 0 < s) (hsd : s + 1 < (d : ℝ))
    {f₀ : Phase d → ℝ} (hn : ∀ z, 0 ≤ f₀ z) (hc : HasCompactSupport f₀)
    {b : ℝ} (hb : 0 < b) {f : ℝ → Phase d → ℝ} (hf : IsSmoothRieszSol s 1 f₀ 0 b f)
    {Φ : ℝ → Phase d → Phase d} (hΦ : IsSmoothCharFlow s 1 f 0 b Φ)
    {Yi : ℝ → Phase d → Phase d}
    (hYi : ∀ t ∈ Icc (0 : ℝ) b, (∀ z, Yi t (Φ t z) = z) ∧ ∀ w, Φ t (Yi t w) = w)
    {H : Set (Phase d)} (hH : MeasurableSet H) (ν : Pos d) :
    (∫ p in Ioo (0 : ℝ) b ×ˢ (univ : Set (Pos d)),
      spatialDensity (labelDensity H f₀ Yi ν p.1) p.2 *
        ‖rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν)‖) =
      ∫ z in H, f₀ z * accel s f Φ b z := by
  let I := Ioo (0 : ℝ) b
  let D := fun p : ℝ × Pos d => spatialDensity (labelDensity H f₀ Yi ν p.1) p.2
  let Kf : ℝ × Pos d → Pos d := fun p => rieszFieldSmooth s (f (pr b hb p.1)) p.2
  let X : ℝ × Phase d → Pos d := fun p => (Φ (pr b hb p.1) p.2).1
  let E : ℝ × Pos d → ℝ := fun p => ‖Kf (p.1, p.2 + p.1 • ν)‖
  let G : ℝ × Phase d → ℝ := fun p => ‖Kf (p.1, X p)‖
  have hr : (0 < s ∧ s < (d : ℝ)) ∨ (s = 0 ∧ 2 ≤ d) := Or.inl ⟨hs0,by linarith⟩
  have hf0c : Continuous f₀ := by
    have h :=
      (LaneD.SpatialDecay.contDiff_slice
        (show (0 : ℝ) ∈ Icc (0 : ℝ) b from ⟨le_rfl,hb.le⟩) hf.smooth).continuous
    rwa [hf.initial] at h
  obtain ⟨Yc,R,B,hYcc,hYYc,hR0,hB0,hRC⟩ := X7gIC5Push.label_data hr hn hc hb hf hΦ hYi
  have hlb := X7gIC5M.label_bounds hn H ν hRC
  have htime : ∀ t ∈ I, t ∈ Icc 0 b := fun _ ht => Ioo_subset_Icc_self ht
  have hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, labelDensity H f₀ Yi ν t w ≠ 0 →
      ‖w‖ ≤ R + b * ‖ν‖ + ‖ν‖ := fun t ht => (hlb t ht).1
  have hB : ∀ t ∈ Icc (0 : ℝ) b, ∀ w, |labelDensity H f₀ Yi ν t w| ≤ B :=
    fun t ht => (hlb t ht).2
  have hml (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (labelDensity H f₀ Yi ν t) := by
    rw [X7gIC5Int.labelDensity_congr (f₀ := f₀) H ν (hYYc t ht)]
    exact (X7gIC5Int.measurable_hl hf0c hH ν hYcc).comp (measurable_const.prodMk measurable_id)
  have hKf : Continuous Kf := continuous_field_pr hs0 hsd hb hf
  have hMapE : Continuous (fun p : ℝ × Pos d => (p.1, p.2 + p.1 • ν)) :=
    continuous_fst.prodMk (continuous_snd.add (continuous_fst.smul continuous_const))
  have hEc : Continuous E := (hKf.comp hMapE).norm
  have hY : Continuous (fun p : ℝ × Phase d => Φ (pr b hb p.1) p.2) :=
    continuous_charFlow_joint hr hb hf hΦ
  have hX : Continuous X := continuous_fst.comp hY
  have hMapG : Continuous (fun p : ℝ × Phase d => (p.1, X p)) :=
    continuous_fst.prodMk hX
  have hGc : Continuous G := (hKf.comp hMapG).norm
  have hReg := KineticRiesz.Pro.IC.Applications.labelField_regular hf0c hn hH ν le_rfl hYcc hYYc
    (show 0 ≤ R + b * ‖ν‖ + ‖ν‖ by positivity) hB0 hR hB
  have hIntE := hReg.2.2.2 hEc
  have htE (t : ℝ) (ht : t ∈ I) (x : Pos d) :
      E (t,x) = ‖rieszFieldSmooth s (f t) (x + t • ν)‖ := by
    simp [E, Kf, pr_eq_self hb (htime t ht)]
  have htG (t : ℝ) (ht : t ∈ I) (z : Phase d) :
      G (t,z) = ‖rieszFieldSmooth s (f t) (Φ t z).1‖ := by
    simp [G, Kf, X, pr_eq_self hb (htime t ht)]
  have hsetE :
      (∫ p in I ×ˢ (univ : Set (Pos d)), D p *
        ‖rieszFieldSmooth s (f p.1) (p.2 + p.1 • ν)‖) =
      (∫ p in I ×ˢ (univ : Set (Pos d)), D p * E p) := by
    apply setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
    intro p hp
    rcases p with ⟨t,x⟩
    change D (t,x) * ‖rieszFieldSmooth s (f t) (x + t • ν)‖ = D (t,x) * E (t,x)
    rw [htE t hp.1 x]
  have hsE : ∀ t ∈ I, (∫ x, D (t,x) * E (t,x)) =
      ∫ z, H.indicator f₀ z * G (t,z) := by
    intro t ht
    rw [show (fun x => D (t,x) * E (t,x)) =
      (fun x => spatialDensity (labelDensity H f₀ Yi ν t) x * E (t,x)) from rfl]
    have hx : Continuous (fun x : Pos d => E (t,x)) :=
      hEc.comp (continuous_const.prodMk continuous_id)
    calc
      _ = ∫ w : Phase d, labelDensity H f₀ Yi ν t w * E (t,w.1) :=
        X7gIC5Meas.density_int (hml t (htime t ht)) (hR t (htime t ht)) (hB t (htime t ht)) hx
      _ = ∫ z : Phase d, H.indicator f₀ z * E (t,(Φ t z - (t • ν,ν)).1) :=
        X7gIC5Push.label_integral hr hb hf hΦ hYi H ν (htime t ht) (fun w => E (t,w.1))
      _ = _ := by
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [htE t ht, htG t ht]
        simp
  have hGcB := (isCompact_Icc.prod hc :
    IsCompact (Icc (0 : ℝ) b ×ˢ tsupport f₀)).exists_bound_of_continuousOn hGc.continuousOn
  obtain ⟨K,hK⟩ := hGcB
  have hDom : Integrable ((fun p : ℝ × Phase d => H.indicator f₀ p.2 * G p))
      ((volume.restrict I).prod volume) := by
    have hmass : Integrable f₀ (volume : Measure (Phase d)) :=
      hf0c.integrable_of_hasCompactSupport hc
    have hweight := hmass.indicator hH
    have hmajor : Integrable (fun p : ℝ × Phase d => (1 : ℝ) * (H.indicator f₀ p.2 * |K|))
        ((volume.restrict I).prod volume) := (integrable_const (1 : ℝ)).mul_prod (hweight.mul_const _)
    have hm : Measurable (fun p : ℝ × Phase d => H.indicator f₀ p.2 * G p) :=
      ((hf0c.measurable.indicator hH).comp measurable_snd).mul hGc.measurable
    have hmB : Measurable (fun p : ℝ × Phase d => H.indicator f₀ p.2 * |K|) :=
      ((hf0c.measurable.indicator hH).comp measurable_snd).mul measurable_const
    refine hmajor.mono' hm.aestronglyMeasurable ?_
    simp only [one_mul]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm hmB)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ H ∧ z ∈ tsupport f₀
      · have hK' : ‖G (t,z)‖ ≤ |K| := (hK (t,z) ⟨htime t ht,hz.2⟩).trans (le_abs_self _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (indicator_nonneg (fun y _ => hn y) z)]
        exact mul_le_mul_of_nonneg_left hK' (indicator_nonneg (fun y _ => hn y) z)
      · have hz' : H.indicator f₀ z = 0 := by
          by_cases hh : z ∈ H
          · rw [indicator_of_mem hh]
            exact image_eq_zero_of_notMem_tsupport (fun h => hz ⟨hh,h⟩)
          · rw [indicator_of_notMem hh]
        simp [hz']
  have hmeasure : (volume : Measure (ℝ × Pos d)).restrict (I ×ˢ (univ : Set (Pos d))) =
      (volume.restrict I).prod volume := by
    rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hi : Integrable (fun p => D p * E p) ((volume.restrict I).prod volume) := by
    rw [← hmeasure]
    exact hIntE
  rw [hsetE]
  unfold MeasureTheory.IntegrableOn at hIntE
  change (∫ p, D p * E p ∂((volume : Measure (ℝ × Pos d)).restrict (I ×ˢ univ))) = _
  rw [hmeasure, integral_prod _ hi]
  rw [setIntegral_congr_fun measurableSet_Ioo hsE,
    integral_integral_swap (f := fun t z => H.indicator f₀ z * G (t,z)) hDom]
  rw [← integral_indicator hH]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [integral_const_mul]
  have htAcc : ∫ t in I, G (t,z) = accel s f Φ b z := by
    unfold accel
    rw [intervalIntegral.integral_of_le hb.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => htG t ht z)
  rw [htAcc]
  by_cases hz : z ∈ H <;> simp [hz]

end KineticRiesz.Impl.LaneF.ContinuumUltra
