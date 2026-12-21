module

public import KineticRiesz.Pro.MainCSamePowers
public import KineticRiesz.Impl.LaneC.LemFieldderRepeatSum

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open KineticRiesz.Impl.LaneC.LemFieldderAux

theorem lag_integral {d : ℕ} {u₀ t α δ r : ℝ} {C : ℝ≥0∞}
    {g : ℝ → Phase d → ℝ≥0∞}
    (hm : AEMeasurable (Function.uncurry g)
      ((volume.restrict (Icc u₀ t)).prod (volume : Measure (Phase d))))
    (hut : u₀ ≤ t) (htu : t-u₀ ≤ 1) (hδ : 0 < δ) (hr : 0 < r)
    (hg : ∀ u ∈ Icc u₀ t, u < t → ∫⁻ z, g u z ≤ C * ENNReal.ofReal (sameRate r (t-u) α δ)) :
    ∫⁻ z, ∫⁻ u in Icc u₀ t, g u z ≤
      C * ENNReal.ofReal (1 / δ) * ENNReal.ofReal (r^(α+δ)) := by
  rw [← lintegral_lintegral_swap hm]
  have he : ∀ᵐ u ∂volume, u ≠ t := by simp [ae_iff]
  refine le_trans (lintegral_mono_ae (g := fun u => C * ENNReal.ofReal (sameRate r (t-u) α δ)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae he] with u hu hne
    exact hg _ hu (lt_of_le_of_ne hu.2 hne)
  have hb : 1-δ < 1 := by linarith
  have hi := lintegral_lag_rpow_le hut htu hb
  rw [Real.one_rpow, sub_sub_cancel] at hi
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp only [sameRate,ENNReal.ofReal_mul (show 0 ≤ r^(α+δ) by positivity)]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop)]
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl hi)).trans_eq (by ac_rfl)

#print axioms lag_integral

end KineticRiesz.Pro.MainC
