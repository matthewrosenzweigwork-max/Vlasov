module
public import KineticRiesz.Impl.LaneH.SlowUltra.TimeBridge
public import KineticRiesz.Impl.LaneH.SlowUltra.ProductEnergy
public import KineticRiesz.LaneG.FailureScaleEnergy
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Impl.LaneH.SlowUltra
open MeasureTheory Set Filter Topology KineticRiesz KineticRiesz.LaneH KineticRiesz.Impl.LaneH
open KineticRiesz.Impl.LaneG.Failure KineticRiesz.LaneG.Scaling
open scoped ENNReal ContDiff
variable {d : ℕ}

/-- Use the exact physical time-unit dilation and its corresponding
energy multiplication, without changing the Riesz power or its sign. -/
theorem unit_time_energy {s T a : ℝ} (hs : 0 < s) (hT : 0 < T) (ha : 0 < a)
    (hr : T^2 * a^(s+2) = 1) {f : Phase d → ℝ} (hf : IsProbDensity f) (hfm : Measurable f)
    (hfin : VlasovEnergyFinite s f) :
    let g := pushDens (phaseScale d ha.ne' (mul_pos ha hT).ne') f
    VlasovEnergyFinite s g ∧ vlasovEnergy s g = (a*T)^2 * vlasovEnergy s f := by
  intro g
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_densMeas hf
  let P := phaseScale d ha.ne' (mul_pos ha hT).ne'
  have hm : Measurable P := P.continuous.measurable
  have hmW := KineticRiesz.Impl.LaneD.X7g.measurable_rieszPotential (d := d) s
  let W : Phase d × Phase d → ℝ≥0∞ := fun p => ENNReal.ofReal (rieszPotential s (p.1.1-p.2.1))
  have hW : Measurable W := (hmW.comp ((measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd))).ennreal_ofReal
  have hK : kineticPart g = ENNReal.ofReal ((a*T)^2) * kineticPart f :=
    kineticPart_pushDens hfm ha.ne' (mul_pos ha hT).ne'
  have hI : interactionPos s g = ENNReal.ofReal ((a*T)^2) * interactionPos s f := by
    change interactionPos s (pushDens P f) = _
    rw [(interaction_eq_lintegral (measurable_pushDens hfm P) s).1,(interaction_eq_lintegral hfm s).1]
    change (∫⁻ p, W p ∂((densMeas (pushDens P f)).prod (densMeas (pushDens P f)))) =
      ENNReal.ofReal ((a*T)^2) * (∫⁻ p, W p ∂((densMeas f).prod (densMeas f)))
    rw [densMeas_pushDens hfm ha.ne' (mul_pos ha hT).ne',Measure.map_prod_map _ _ hm hm,
      lintegral_map hW (hm.prodMap hm),← lintegral_const_mul _ hW]
    apply lintegral_congr
    intro p
    change ENNReal.ofReal (rieszPotential s (a • p.1.1 - a • p.2.1)) =
      ENNReal.ofReal ((a*T)^2) * ENNReal.ofReal (rieszPotential s (p.1.1-p.2.1))
    rw [← smul_sub,KineticRiesz.LaneG.Scaling.rieszPotential_smul ha (lam := 1) (T := T) (by simpa using hr) _
      (fun he => (hs.ne' he).elim),ite_eq_right hs.ne',sub_zero,one_mul,ENNReal.ofReal_mul (sq_nonneg _)]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [hK]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.1.ne).lt_top
  · rw [hI]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.2.1.ne).lt_top
  · rw [interactionNeg_eq_zero hs]; exact ENNReal.zero_lt_top
  · rw [vlasovEnergy,vlasovEnergy,interactionNeg_eq_zero hs,interactionNeg_eq_zero hs,
      ENNReal.toReal_zero,sub_zero,sub_zero,hK,hI,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    ring

theorem unit_time_energy_error_map {s T a : ℝ} (hs : 0 < s) (_hT : 0 < T) (ha : 0 < a)
    (hr : T^2 * a^(s+2) = 1) {N : ℕ} (Q : Measure (Config d N)) (e : ℝ) :
    (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z - (a*T)^2*e| ∂(Q.map (scaleMap a (a*T)))) =
      ENNReal.ofReal ((a*T)^2) * (∫⁻ Z, ENNReal.ofReal |particleEnergy s Z-e| ∂Q) := by
  have hM (c : ℝ) : Measurable (fun Z : Config d N => ENNReal.ofReal |particleEnergy s Z - c|) :=
    ((particleEnergy_measurable s N).sub_const c).abs.ennreal_ofReal
  rw [lintegral_map (hM _) (measurable_scaleMap _ _),← lintegral_const_mul _ (hM e)]
  refine lintegral_congr (fun Z => ?_)
  have h := particleEnergy_scale ha (lam := 1) (T := T) (by simpa using hr) Z (fun he => (hs.ne' he).elim)
  simp only [ite_eq_right hs.ne',sub_zero,one_mul] at h
  change particleEnergy s (scaleMap a (a*T) Z) = (a*T)^2 * particleEnergy s Z at h
  rw [h,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),ENNReal.ofReal_mul (sq_nonneg _)]

end KineticRiesz.Impl.LaneH.SlowUltra
