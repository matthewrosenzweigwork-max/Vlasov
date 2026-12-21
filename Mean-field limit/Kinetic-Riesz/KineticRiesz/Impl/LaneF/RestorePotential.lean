module

public import KineticRiesz.Impl.LaneF.RestoreEnergy
public import KineticRiesz.Frozen.Shared.rieszPotential
public import KineticRiesz.Frozen.LaneF.LogPotTrunc
public import KineticRiesz.Frozen.Shared.interactionNeg
public import KineticRiesz.Frozen.Shared.kineticPart

/-!
# lem:restore, nodes R6 (instances) and R9: the potentials `g_s` and `max(g_0, -L)`

The hypotheses of `restore_energy_small` for `W = g_s` (`0 ≤ s < d-1`, l.4978-4991) and for the
truncated logarithm (l.4958, l.4999); for `s = 0` the `W₋` term is controlled by
`log₊|x-y| ≤ log(1+|x|) + log(1+|y|)` and `∫ log(1+|x|) ρ_f < ∞`, which follows from
`∬ log₊|x-y| ρ ρ < ∞` (finite `H(f)`, l.4997).
-/

set_option autoImplicit false

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace KineticRiesz.Impl.LaneF

open KineticRiesz KineticRiesz.LaneF

variable {d : ℕ}

theorem restore_measurable_rieszPotential (s : ℝ) : Measurable (rieszPotential (d := d) s) := by
  unfold rieszPotential
  split_ifs
  · exact (Real.measurable_log.comp measurable_norm).neg
  · exact (measurable_norm.pow_const (-s)).div_const s

theorem restore_measurable_logPotTrunc (L : ℝ) : Measurable (logPotTrunc (d := d) L) := by
  unfold logPotTrunc
  exact (restore_measurable_rieszPotential 0).max measurable_const

theorem restore_abs_log_le_inv {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : |Real.log t| ≤ t ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one, abs_of_nonpos (Real.log_nonpos ht.le ht1)]
  have := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
  rw [Real.log_inv] at this
  linarith

/-- Near integrability from a power bound `|W u| ≤ C |u|^{-α}`, `α < d`. -/
theorem restore_ball_ne_top_of_bound (hd : 2 ≤ d) {W : Pos d → ℝ} (hWm : Measurable W) {C α : ℝ}
    (hα : α < d) (hb : ∀ u : Pos d, u ≠ 0 → ‖u‖ < 1 → |W u| ≤ C * ‖u‖ ^ (-α)) :
    ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (W u) ≠ ⊤ := by
  have : Nontrivial (Pos d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hfin : Module.finrank ℝ (Pos d) = d := finrank_euclideanSpace_fin
  have hne : ∀ᵐ y ∂(volume : Measure (Pos d)), y ≠ 0 := by
    rw [ae_iff]; simp
  have hint : IntegrableOn W (ball (0 : Pos d) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C) (α := α) (by rw [hfin]; omega)
      (by rw [hfin]; exact hα) ?_ hWm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with u hu0 hu
    rw [Real.norm_eq_abs]
    exact hb u hu0 (by simpa using hu)
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun u => ?_) hint.2)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem restore_rieszPotential_ball (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < (d : ℝ) - 1) :
    ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (rieszPotential s u) ≠ ⊤ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rcases hs0.eq_or_lt with h | h
  · subst h
    refine restore_ball_ne_top_of_bound hd (restore_measurable_rieszPotential 0) (C := 1) (α := 1)
      (by linarith) fun u hu0 hu => ?_
    rw [rieszPotential, if_pos rfl, abs_neg, one_mul]
    exact restore_abs_log_le_inv (norm_pos_iff.2 hu0) hu.le
  · refine restore_ball_ne_top_of_bound hd (restore_measurable_rieszPotential s) (C := 1 / s)
      (α := s) (by linarith) fun u _ _ => ?_
    rw [rieszPotential, if_neg h.ne',
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h.le), div_eq_mul_inv,
      one_div, mul_comm]

theorem restore_rieszPotential_far {s : ℝ} (hs0 : 0 ≤ s) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ u : Pos d, R ≤ ‖u‖ → rieszPotential s u ≤ C := by
  refine ⟨if s = 0 then -Real.log R else R ^ (-s) / s, fun u hu => ?_⟩
  unfold rieszPotential
  split_ifs with h
  · linarith [Real.log_le_log hR hu]
  · have hs : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hu (by linarith)) hs.le

theorem restore_logPotTrunc_ball (hd : 2 ≤ d) (L : ℝ) :
    ∫⁻ u in ball (0 : Pos d) 1, ENNReal.ofReal (logPotTrunc L u) ≠ ⊤ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine restore_ball_ne_top_of_bound hd (restore_measurable_logPotTrunc L) (C := 1 + |L|)
    (α := 1) (by linarith) fun u hu0 hu => ?_
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hlog := restore_abs_log_le_inv hn hu.le
  have hge : 1 ≤ ‖u‖ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact one_le_inv₀ hn |>.2 hu.le
  unfold logPotTrunc
  rw [rieszPotential, if_pos rfl]
  have h1 : |max (-Real.log ‖u‖) (-L)| ≤ |Real.log ‖u‖| + |L| := by
    rcases le_total (-Real.log ‖u‖) (-L) with h | h
    · rw [max_eq_right h, abs_neg]; linarith [abs_nonneg (Real.log ‖u‖)]
    · rw [max_eq_left h, abs_neg]; linarith [abs_nonneg L]
  nlinarith [abs_nonneg L]

theorem restore_logPotTrunc_far (L : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ u : Pos d, R ≤ ‖u‖ → logPotTrunc L u ≤ C := by
  obtain ⟨C, hC⟩ := restore_rieszPotential_far (d := d) le_rfl hR
  exact ⟨max C (-L), fun u hu => max_le_max (hC u hu) le_rfl⟩

/-- The `W₋` bound for the truncated logarithm: a constant. -/
theorem restore_logPotTrunc_neg (L : ℝ) (z w : Phase d) :
    ENNReal.ofReal (-logPotTrunc L (z.1 - w.1)) ≤ ENNReal.ofReal L + ENNReal.ofReal L := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
  unfold logPotTrunc
  linarith [le_max_right (rieszPotential 0 (z.1 - w.1)) (-L)]

theorem restore_rieszPotential_neg_pos {s : ℝ} (hs : 0 < s) (z w : Phase d) :
    ENNReal.ofReal (-rieszPotential s (z.1 - w.1)) ≤ 0 + 0 := by
  rw [add_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, rieszPotential, if_neg hs.ne',
    neg_nonpos]
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le

/-- `log₊ |x-y| ≤ log(1+|x|) + log(1+|y|)` (l.4997). -/
theorem restore_rieszPotential_neg_zero (z w : Phase d) :
    ENNReal.ofReal (-rieszPotential 0 (z.1 - w.1)) ≤
      ENNReal.ofReal (Real.log (1 + ‖z.1‖)) + ENNReal.ofReal (Real.log (1 + ‖w.1‖)) := by
  have hx : 0 ≤ Real.log (1 + ‖z.1‖) := Real.log_nonneg (by linarith [norm_nonneg z.1])
  have hy : 0 ≤ Real.log (1 + ‖w.1‖) := Real.log_nonneg (by linarith [norm_nonneg w.1])
  rw [← ENNReal.ofReal_add hx hy, rieszPotential, if_pos rfl, neg_neg]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (norm_nonneg (z.1 - w.1)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; linarith
  · rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log h ?_
    have := norm_sub_le z.1 w.1
    nlinarith [norm_nonneg z.1, norm_nonneg w.1, mul_nonneg (norm_nonneg z.1) (norm_nonneg w.1)]

/-- `∫ |v|² f = kineticPart f`. -/
theorem restore_kinetic_eq {f : Phase d → ℝ} (hf : IsProbDensity f) :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(densMeas f) = kineticPart f := by
  unfold densMeas kineticPart
  rw [lintegral_withDensity_eq_lintegral_mul₀ (g := fun z : Phase d => ENNReal.ofReal (‖z.2‖ ^ 2))
    (restore_densMeas_aemeasurable hf)
    (ENNReal.measurable_ofReal.comp (measurable_snd.norm.pow_const 2)).aemeasurable]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hf.1 z), mul_comm]

theorem restore_spatialDensityL_aemeasurable {f : Phase d → ℝ} (hf : IsProbDensity f) :
    AEMeasurable (spatialDensityL f) (volume : Measure (Pos d)) := by
  have h := restore_densMeas_aemeasurable hf
  rw [Measure.volume_eq_prod] at h
  exact h.lintegral_prod_right'

theorem restore_lintegral_spatialDensityL {f : Phase d → ℝ} (hf : IsProbDensity f) :
    ∫⁻ x, spatialDensityL f x = 1 := by
  have h := restore_densMeas_aemeasurable hf
  rw [Measure.volume_eq_prod] at h
  unfold spatialDensityL
  rw [← lintegral_prod _ h, ← Measure.volume_eq_prod,
    ← ofReal_integral_eq_lintegral_ofReal hf.2.1 (Eventually.of_forall hf.1), hf.2.2,
    ENNReal.ofReal_one]

theorem restore_log_one_add_le (x₀ y : Pos d) :
    ENNReal.ofReal (Real.log (1 + ‖y‖)) ≤
      ENNReal.ofReal (Real.log (2 * (1 + ‖x₀‖))) + ENNReal.ofReal (Real.log ‖x₀ - y‖) := by
  set a := 1 + ‖x₀‖ with ha
  set t := ‖x₀ - y‖ with ht
  have ha1 : 1 ≤ a := by linarith [norm_nonneg x₀]
  have hy : 1 + ‖y‖ ≤ a + t := by
    have := norm_sub_le x₀ (x₀ - y)
    simp only [sub_sub_cancel] at this
    linarith
  have hpos : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h2a : 0 ≤ Real.log (2 * a) := Real.log_nonneg (by linarith)
  rcases le_or_gt t 1 with h | h
  · refine le_trans ?_ le_self_add
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log hpos (by linarith))
  · have ht0 : 0 ≤ Real.log t := Real.log_nonneg h.le
    rw [← ENNReal.ofReal_add h2a ht0, ← Real.log_mul (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log hpos (by nlinarith))

/-- R9: finite `∬ log₊|x-y| ρ ρ` gives `∫ log(1+|x|) ρ < ∞` (used at l.4997). -/
theorem restore_log_moment {f : Phase d → ℝ} (hf : IsProbDensity f)
    (hneg : interactionNeg 0 f < ⊤) :
    ∫⁻ z, ENNReal.ofReal (Real.log (1 + ‖z.1‖)) ∂(densMeas f) ≠ ⊤ := by
  set ρ := spatialDensityL f with hρdef
  have hρm : AEMeasurable ρ volume := restore_spatialDensityL_aemeasurable hf
  have hρ1 : ∫⁻ x, ρ x = 1 := restore_lintegral_spatialDensityL hf
  have hlm : Measurable fun p : Pos d × Pos d => ENNReal.ofReal (Real.log ‖p.1 - p.2‖) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm)
  set Ψ : Pos d → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (Real.log ‖x - y‖) * ρ y with hΨ
  have hI : interactionNeg 0 f = ∫⁻ x, ρ x * Ψ x := by
    unfold interactionNeg
    have hm : AEMeasurable (fun p : Pos d × Pos d =>
        ENNReal.ofReal (-rieszPotential 0 (p.1 - p.2)) * spatialDensityL f p.1 *
          spatialDensityL f p.2) ((volume : Measure (Pos d)).prod volume) := by
      refine (((ENNReal.measurable_ofReal.comp ((restore_measurable_rieszPotential 0).comp
        (measurable_fst.sub measurable_snd)).neg).aemeasurable).mul (hρm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
        (hρm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [Measure.volume_eq_prod, lintegral_prod _ hm]
    refine lintegral_congr fun x => ?_
    have hAE : AEMeasurable (fun y : Pos d => ENNReal.ofReal (Real.log ‖x - y‖) * ρ y) volume :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
        (measurable_const.sub measurable_id).norm)).aemeasurable).mul hρm
    show ∫⁻ y, ENNReal.ofReal (-rieszPotential 0 (x - y)) * spatialDensityL f x *
        spatialDensityL f y = ρ x * ∫⁻ y, ENNReal.ofReal (Real.log ‖x - y‖) * ρ y
    rw [← lintegral_const_mul'' _ hAE]
    refine lintegral_congr fun y => ?_
    rw [rieszPotential, if_pos rfl, neg_neg]
    ring
  have hfin : ∫⁻ x, ρ x * Ψ x ≠ ⊤ := hI ▸ hneg.ne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Ψ x₀ ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hfin
    simp only [h]
    rw [lintegral_mul_const'' _ hρm, hρ1, one_mul]
  have hFm : Measurable fun x : Pos d => ENNReal.ofReal (Real.log (1 + ‖x‖)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (measurable_const.add measurable_norm))
  rw [restore_lintegral_fst hf hFm (fun _ => ENNReal.ofReal_ne_top)]
  set c := ENNReal.ofReal (Real.log (2 * (1 + ‖x₀‖)))
  show ∫⁻ y, ENNReal.ofReal (Real.log (1 + ‖y‖)) * ρ y ≠ ⊤
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun y => (by
    gcongr; exact restore_log_one_add_le x₀ y :
      ENNReal.ofReal (Real.log (1 + ‖y‖)) * ρ y ≤ (c + ENNReal.ofReal (Real.log ‖x₀ - y‖)) * ρ y)) ?_)
  simp only [add_mul]
  rw [lintegral_add_left' (hρm.const_mul c), lintegral_const_mul'' _ hρm, hρ1, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hx₀.lt_top⟩

end KineticRiesz.Impl.LaneF
