module

public import KineticRiesz.Pro.MainCSameLagCost
public import KineticRiesz.Pro.MainCSameIntegration

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PairFlow
open KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {f : ℝ → Phase d → ℝ}
  {R u₀ t h u : ℝ} {L LR : ℝ≥0} {P : Phase d × Phase d → ℝ → Phase d × Phase d}

open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {r α δ : ℝ} {wt : Phase d → ℝ} {C A D : ℝ≥0∞}

theorem lag_cost_integral (z : Phase d)
    {kernel : Pos d → ℝ≥0∞} (hK : PairDecay kernel z.1 C α)
    (hχ : d = 2 → ∀ x, 2*r^(0.46:ℝ) < ‖x-z.1‖ → kernel x = 0)
    (hF : ∀ u ∈ Icc u₀ t, u < t → HitMass d (hitWt P z u r 0 wt) A r (t-u) 0)
    (hV : ∀ u ∈ Icc u₀ t, u < t → HitMass d (hitWt P z u r (2-δ) wt) D r (t-u) (2-δ))
    (hd : 2 ≤ d) (hg : SameGap d α δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hut : u₀ ≤ t) (htu : t-u₀ ≤ 1) (hwt : Measurable wt)
    (hPc : ContinuousOn (fun p : (Phase d × Phase d) × ℝ => P p.1 p.2) (univ ×ˢ Icc u₀ t)) :
    ∫⁻ w : Phase d, ∫⁻ u in Icc u₀ t,
       kernel w.1 * lagCost P z u (t-u) r wt w ≤
      (3 * diagConst C A + diagConst C D) * ENNReal.ofReal (1 / δ) *
        ENNReal.ofReal (r^(α+δ)) := by
  refine lag_integral (g := fun u w => kernel w.1 *
    lagCost P z u (t-u) r wt w) ?_ hut htu hg.pos hr fun u hu hu' =>
    lag_cost_le hK hχ (hF _ hu hu') (hV _ hu hu') hd hg hr hr1 (sub_pos.mpr hu')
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
  have he : Measurable (fun q : ℝ × Phase d => (1:ℝ≥0∞) + ENNReal.ofReal ((t-q.1)/r)) :=
    by fun_prop
  exact ((hK.1.comp measurable_snd.fst).aemeasurable).mul
    (((hx.mul (hv.pow_const _)).mul (hwt.comp measurable_snd).ennreal_ofReal.aemeasurable).mul
      (he.aemeasurable.add hv.inv))

#print axioms lag_cost_integral

end KineticRiesz.Pro.MainC
