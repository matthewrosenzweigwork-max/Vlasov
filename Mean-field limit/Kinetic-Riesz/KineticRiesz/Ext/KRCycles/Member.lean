module
public import KineticRiesz.Ext.KRCycles.Marginal
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}

theorem integrate_fixed (hd : 2 ≤ d) (hδ : IsFailData d s δ)
    {F : Phase d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, ((∫⁻ y, fixed δ w y * F y) + ∫⁻ y, fixed δ (-w) y * F y)
      ∂capLawPlus δ.π δ.g) =
      2 * ∫⁻ y, F y ∂densMeas (failF δ s) := by
  have := cap_prob hd hδ
  let G (z : Pos d × Phase d) := (fixed δ z.1 z.2 + fixed δ (-z.1) z.2) * F z.2
  have m : Measurable G :=
    ((m_fixed hδ).add ((m_fixed hδ).comp (measurable_fst.neg.prodMk measurable_snd))).mul
      (hF.comp measurable_snd)
  have e (w : Pos d) : ((∫⁻ y, fixed δ w y * F y) + ∫⁻ y, fixed δ (-w) y * F y) =
      ∫⁻ y, G (w,y) := by
    have mm : Measurable (fun y => fixed δ w y * F y) :=
      ((m_fixed hδ).comp (measurable_const.prodMk measurable_id)).mul hF
    rw [← lintegral_add_left mm]
    exact lintegral_congr fun _ => (add_mul _ _ _).symm
  have mf : Measurable (failF δ s) := (isCcProbDensity_failF hd hδ).1.continuous.measurable
  simp_rw [e]
  rw [← lintegral_prod G m.aemeasurable, lintegral_prod_symm G m.aemeasurable,
    densMeas, lintegral_withDensity_eq_lintegral_mul _ mf.ennreal_ofReal hF,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  refine lintegral_congr fun y => ?_
  have mf' : Measurable (fun w => fixed δ w y) :=
    by
      unfold fixed
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (hδ.2.2.2.1.continuous.comp (continuous_const.sub continuous_id)).measurable)
  have mg : Measurable (fun w => fixed δ w y + fixed δ (-w) y) :=
    mf'.add (mf'.comp measurable_neg)
  simp only [G, Pi.mul_apply]
  rw [lintegral_mul_const _ mg, lintegral_add_left mf', fixed_pair hd hδ, mul_assoc]

theorem test_bound (hd : 2 ≤ d) (hδ : IsFailData d s δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, |h| < η →
    ∀ (o : Bool) (F : Phase d → ℝ≥0∞), Measurable F →
      (∫⁻ y, F (KRObs.broken h y).1 + F (KRObs.broken h y).2 ∂activeLaw δ j o) ≤
      (2 * ENNReal.ofReal (Real.exp ε)) * ∫⁻ y, F y ∂densMeas (failF δ s) := by
  have := cap_prob hd hδ
  obtain ⟨B,hB⟩ := cap_bound hd hδ
  filter_upwards [cpWt_shift hδ hε B] with j hj
  obtain ⟨r,hr,hj⟩ := hj
  refine ⟨r/2, by positivity, fun h hh o F hF => ?_⟩
  have m : Measurable (fun y => F (KRObs.broken h y).1 + F (KRObs.broken h y).2) :=
    (hF.comp (KRObs.measurable_broken h).fst).add (hF.comp (KRObs.measurable_broken h).snd)
  rw [disintegrate hd hδ j o m, mul_comm (2 : ℝ≥0∞), mul_assoc, ← integrate_fixed hd hδ hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hB] with w hw
  refine le_trans ?_ (show (∫⁻ _ : ℝ, ENNReal.ofReal (Real.exp ε) *
    ((∫⁻ y, fixed δ w y * F y) + ∫⁻ y, fixed δ (-w) y * F y) ∂tauLaw o) ≤ _ by simp)
  refine lintegral_mono_ae ?_
  filter_upwards [tau_bound o] with t ht
  have ht' : |h*t| < r := by rw [abs_mul]; nlinarith [abs_nonneg h]
  have m1 : Measurable (fun x => F (shifted w (h*t) x)) :=
    hF.comp (mp_shifted w (h*t)).measurable
  have he (x : Phase d) : KRObs.broken h (x.1,x.2,w,t) =
      (shifted w (h*t) x, shifted (-w) (h*t) x) := by
    simp [KRObs.broken, shifted, sub_eq_add_neg]
  simp_rw [he]
  rw [lintegral_add_left m1, mul_add]
  exact add_le_add (shifted_integral hδ j w _ ε (hj w hw _ ht') hF)
    (shifted_integral hδ j _ _ ε (hj (-w) (by simpa) _ ht') hF)

end KRCycles
end
