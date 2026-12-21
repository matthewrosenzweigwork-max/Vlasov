module
public import KineticRiesz.Ext.KRCycles.Member
public import KineticRiesz.Ext.KRCycles.Law
public section
noncomputable section
namespace KRCycles
open KineticRiesz KineticRiesz.LaneG KineticRiesz.Impl.LaneG.Failure
  KineticRiesz.Impl.LaneC.FailIII KineticRiesz.Impl.LaneG.FailEnt KineticRiesz.Pro.Round
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
variable {d : ℕ} {δ : FailData d} {s : ℝ}
open KineticRiesz.LaneH KineticRiesz.Impl.LaneG.Round

@[expose] def pairs (δ : FailData d) (j : ℕ) (o : Bool) (h : ℝ)
    (D : Phase d → Phase d) : Measure (KRObs.Duo d) :=
  (activeLaw δ j o).map (Prod.map D D ∘ KRObs.broken h)

theorem prob_active (hd : 2 ≤ d) (hδ : IsFailData d s δ) (j : ℕ) (o : Bool) :
    IsProbabilityMeasure (activeLaw δ j o) := by
  have := cap_prob hd hδ
  have := KineticRiesz.Impl.LaneG.Failure.isProbabilityMeasure_cpLaw hδ j
  constructor
  rw [← lintegral_one, disintegrate hd hδ j o measurable_const]
  simp

theorem marg_pair (hd : 2 ≤ d) (hδ : IsFailData d s δ) {ε : ℝ} (hε : 0 < ε)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ o D, Measurable D →
      let J := pairs δ j o (stepH a (2*n)) D
      J.map Prod.fst + J.map Prod.snd ≤ (2 * ENNReal.ofReal (Real.exp ε)) •
        (densMeas (failF δ s)).map D := by
  filter_upwards [test_bound hd hδ hε] with j hj
  obtain ⟨r,hr,hj⟩ := hj
  have h0 : Tendsto (fun n : ℕ => stepH a (2*n)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by decide : 1 ≤ (2:ℕ))))
  filter_upwards [h0.eventually (Metric.ball_mem_nhds _ hr)] with n hn
  rw [dist_zero_right, Real.norm_eq_abs] at hn
  intro o D hD J
  let T := Prod.map D D ∘ KRObs.broken (stepH a (2*n))
  have hT : Measurable T := (hD.prodMap hD).comp (KRObs.measurable_broken _)
  refine Measure.le_iff.mpr fun A hA => ?_
  let F := A.indicator (fun _ => (1 : ℝ≥0∞))
  have m : Measurable F := measurable_const.indicator hA
  have mm : Measurable (fun z => F (T z).1) := m.comp hT.fst
  have le := hj _ hn o (F ∘ D) (m.comp hD)
  change (∫⁻ z, F (T z).1 + F (T z).2 ∂activeLaw δ j o) ≤
     _ * ∫⁻ y, F (D y) ∂densMeas (failF δ s) at le
  rw [lintegral_add_left mm,
    ← lintegral_map m hD,
    ← lintegral_map (show Measurable (fun z : KRObs.Duo d => F z.1) from m.comp measurable_fst) hT,
    ← lintegral_map (show Measurable (fun z : KRObs.Duo d => F z.2) from m.comp measurable_snd) hT,
    ← lintegral_map m measurable_fst, ← lintegral_map m measurable_snd] at le
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  simpa only [J, pairs, T, F, lintegral_indicator_const hA, one_mul] using le

end KRCycles
end
