module
public import KineticRiesz.Ext.SF14Center.Reg
public import KineticRiesz.Impl.LaneC.LemFieldderLpGen

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct
open KineticRiesz.Impl.LaneC.LemPairAux

variable {d : ℕ}

namespace CenterVel

open KineticRiesz.Impl.LaneC.LemFieldderAux

/-- Jensen in the second phase variable and the norm-one projection onto the first velocity. -/
theorem bound {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {F : Phase d × Phase d → D d} (h : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (mean μ F) (ENNReal.ofReal p) (μ.prod μ) ≤
      eLpNorm F (ENNReal.ofReal p) (μ.prod μ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hm := meas_mean (μ := μ) h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hn ENNReal.ofReal_ne_top h.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [lintegral_prod _ (hm.enorm.pow_const p).aemeasurable,
      lintegral_prod _ (h.enorm.pow_const p).aemeasurable]
  refine lintegral_mono fun x => ?_
  simp only [mean, lintegral_const, measure_univ, mul_one]
  have hj := lintegral_rpow_le_mass_mul (μ := μ) (g := fun y => ‖F (x,y)‖ₑ)
      (h.comp measurable_prodMk_left).enorm.aemeasurable hp
  rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
  refine le_trans (ENNReal.rpow_le_rpow ?_ hp0.le) hj
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (((F (x,y)).opNorm_comp_le (P d)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_P d)))

end CenterVel
end KineticRiesz.Pro.Fluct
