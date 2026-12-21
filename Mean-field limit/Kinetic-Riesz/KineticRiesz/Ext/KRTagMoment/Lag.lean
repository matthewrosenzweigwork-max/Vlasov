module
public import KineticRiesz.Pro.MainCSameTime
public import KineticRiesz.Pro.MainCSameRegular
public import KineticRiesz.Ext.SF14.Derivative
/-! A variant of manuscript lines 3550–3564. We pay the derivative factor
h/r instead of τ/r. For δ = 1/100 the resulting r^(d−2α−δ) still suffices
against the repeated-label gain N^(-1/2) throughout the four rows. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {α δ r τ t u₀ : ℝ} {y : Pos d}
  {C A : ℝ≥0∞} {F : Phase d → ℝ≥0∞}

def lagPower (d : ℕ) (α δ : ℝ) := (d:ℝ) - α + 1 - 2*δ

theorem lag_short (hδ : δ ≤ 1) (hr : 0 < r) (ht : 0 < τ) (htr : τ ≤ r) :
    r^d * r^(-α) ≤ sameRate r τ (lagPower d α δ) δ := by
  unfold sameRate lagPower
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ht htr (by linarith : -(1-δ) ≤ 0)) (by positivity))
  rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_add hr]
  exact le_of_eq (congrArg (fun q : ℝ => r^q) (by ring))

theorem lag_long (ha : 1 ≤ α) (hδ : 0 ≤ δ) (hr : 0 < r) (hrt : r ≤ τ) :
    r^d * τ^(-α) ≤ sameRate r τ (lagPower d α δ) δ := by
  have ht := hr.trans_le hrt
  unfold sameRate lagPower
  rw [show -α = (1-δ-α) + (-(1-δ)) by ring, Real.rpow_add ht,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hrt (by linarith : 1-δ-α ≤ 0)) (by positivity)) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hr]
  exact le_of_eq (congrArg (fun q : ℝ => r^q) (by ring))

theorem lag_bound {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel y C α)
    (hF : HitMass d F A r τ 0) (ha : 1 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < τ) (ht1 : τ ≤ 1) :
    ∫⁻ z, kernel z.1 * F z ≤ diagConst C A * ENNReal.ofReal
      (sameRate r τ (lagPower d α δ) δ) := by
  rcases le_total τ r with h|h
  · exact (diag_short hK hF hr hr1).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (lag_short hδ.2 hr ht h)))
  · exact (diag_long hK hF ht ht1 hr).trans (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (lag_long ha hδ.1 hr h)))

variable {P : Phase d × Phase d → ℝ → Phase d × Phase d} {wt : Phase d → ℝ}

theorem lag_weighted (z : Phase d)
    {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel z.1 C α)
    (hF : ∀ u ∈ Icc u₀ t, u < t → HitMass d (hitWt P z u r 0 wt) A r (t-u) 0)
    (ha : 1 ≤ α) (hδ : δ ∈ Ioc (0:ℝ) 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hut : u₀ ≤ t) (htu : t-u₀ ≤ 1) (hwt : Measurable wt)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t)) :
    ∫⁻ w : Phase d, ∫⁻ u in Icc u₀ t,
       kernel w.1 * hitWt P z u r 0 wt w ≤
      diagConst C A * ENNReal.ofReal (1 / δ) *
        ENNReal.ofReal (r^(lagPower d α δ+δ)) := by
  refine lag_integral (g := fun u w => kernel w.1 *
    hitWt P z u r 0 wt w) ?_ hut htu hδ.1 hr fun u hu hu' =>
    lag_bound hK (hF _ hu hu') ha ⟨hδ.1.le,hδ.2⟩ hr hr1 (sub_pos.mpr hu')
      ((sub_le_sub_left hu.1 t).trans htu)
  let ν := (volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))
  have hQ : AEMeasurable (fun q : ℝ × Phase d => P (q.2,z) q.1) ν := by
    have hQc : ContinuousOn (fun q : ℝ × Phase d => P (q.2,z) q.1) (Icc u₀ t ×ˢ univ) :=
      hPc.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst).continuousOn
        (fun q hq => ⟨mem_univ _, hq.1⟩)
    have hμ : ν = ((volume : Measure ℝ).prod (volume : Measure (Phase d))).restrict
        (Icc u₀ t ×ˢ univ) := by rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ]
    exact hQc.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hv := (hQ.fst.snd.sub hQ.snd.snd).enorm
  have hx := ((show Measurable (1 : Pos d → ℝ≥0∞) from measurable_one).indicator (show MeasurableSet (closedBall
    (0:Pos d) (3*r)) from measurableSet_closedBall)).comp_aemeasurable (hQ.fst.fst.sub hQ.snd.fst)

  exact ((hK.1.comp measurable_snd.fst).aemeasurable).mul
    ((hx.mul (hv.pow_const _)).mul (hwt.comp measurable_snd).ennreal_ofReal.aemeasurable)

#print axioms lag_weighted
end KineticRiesz.Pro.Tagged
