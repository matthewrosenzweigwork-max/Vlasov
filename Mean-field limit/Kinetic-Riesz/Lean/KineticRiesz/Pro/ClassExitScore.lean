module

public import KineticRiesz.Impl.LaneF.EstBasic
public import KineticRiesz.Impl.LaneP.LemEst.LE10f
public import KineticRiesz.Pro.ClassExitSlab

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class

open KineticRiesz KineticRiesz.LaneF KineticRiesz.Impl.LaneF KineticRiesz.Impl.LaneP.LemEst Metric

/-- A score cutoff has exponentially small mass at one mesh time. -/
theorem score_exit_at_time {d n q : ℕ} {hq : 2 * q ≤ d} {c R H t nr : ℝ}
    {f₀ h : Phase d → ℝ} (hb : BumpWith q hq c h f₀)
    {Ψ : Fin n → ℝ → ℝ → Phase d → Phase d}
    (hΨ : ∀ i, Continuous (Ψ i t 0))
    [∀ i, IsProbabilityMeasure (densMeas (compDens f₀ Ψ i t))]
    (hR : ∀ i z, compDens f₀ Ψ i t z ≠ 0 → ‖z‖ ≤ R)
    (hH : 0 < H) (hn : 1 < nr) (i : Fin n) :
    Measurable (fun z : Fin n → Phase d => h (Ψ i t 0 (z i))) ∧
    (Measure.pi (fun j => densMeas (compDens f₀ Ψ j t)))
        {z | h (Ψ i t 0 (z i)) ≤ 2 * (1 / (H * Real.log nr))} ≤
      ENNReal.ofReal (c * (volume (closedBall (0 : Phase d) R)).toReal * nr ^ (-H/2)) := by
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hc := bump_c_pos hb
  let S := {z : Phase d | h (Ψ i t 0 z) ≤ 2 * (1 / (H * Real.log nr))}
  have hm := (hb.1.continuous.comp (hΨ i)).measurable
  have hS : MeasurableSet S := measurableSet_le hm measurable_const
  refine ⟨hm.comp (measurable_pi_apply i), ?_⟩
  have he := (measurePreserving_eval (fun j => densMeas (compDens f₀ Ψ j t)) i).measure_preimage
    hS.nullMeasurableSet
  refine he.le.trans ?_
  unfold densMeas
  rw [withDensity_apply _ hS]
  have hpt : ∀ z ∈ S, ENNReal.ofReal (compDens f₀ Ψ i t z) ≤
      (closedBall (0 : Phase d) R).indicator (fun _ => ENNReal.ofReal (c * nr ^ (-H/2))) z := by
    intro z hz
    by_cases hpos : 0 < compDens f₀ Ψ i t z
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (hR i z hpos.ne'))]
      have h' := hpos_of_compDens_pos hb hpos
      apply ENNReal.ofReal_le_ofReal
      rw [compDens, hb.2.2.1, ite_eq_left h', Real.rpow_def_of_pos hn0]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.exp_le_exp.mpr
      have hz' : h (Ψ i t 0 z) ≤ 2 * (1 / (H * Real.log nr)) := hz
      field_simp at hz' ⊢
      linarith
    · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hpos)]
      exact bot_le
  refine (setLIntegral_mono' hS hpt).trans (le_trans (lintegral_mono' (Measure.restrict_le_self) le_rfl) ?_)
  rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const,
    show c * (volume (closedBall (0 : Phase d) R)).toReal * nr ^ (-H/2) =
      (volume (closedBall (0 : Phase d) R)).toReal * (c * nr ^ (-H/2)) by ring,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, mul_comm]

/-- Restrict the output of lem:mom to the smaller correction threshold. -/
theorem correction_cost {X : Type*} [MeasurableSpace X] {Q : X → ℝ} {ν : Measure X}
    {r B K : ℝ} (hr : r ≤ B) (hK : 2 ≤ K) :
    (∫⁻ z, scoreCost r Q z ∂ν) ≤
      (∫⁻ z, ENNReal.ofReal (Real.exp (K * |Q z|)) * {z | |Q z| ≤ B}.indicator 1 z ∂ν) := by
  apply lintegral_mono
  intro z
  unfold scoreCost
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hK (abs_nonneg _)))) ?_
  exact indicator_le_indicator_of_subset (fun _ h => h.trans hr) (fun _ => bot_le) _

end KineticRiesz.Pro.Class
