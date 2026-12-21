module
public import KineticRiesz.Ext.FTime.Modulus

/-! Combine the two scalar moments prior to time transfer. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

theorem scalarCost_bound {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Y D : α → ℂ} {k : ℕ} {ν : ℝ} {A B : ℝ≥0∞}
    (hν : 0 < ν) (hy : Measurable Y)
    (hY : (∫⁻ z, ENNReal.ofReal (‖Y z‖^(4*k)) ∂μ) ≤ A)
    (hD : (∫⁻ z, ENNReal.ofReal ((‖D z‖ / ν)^((7:ℝ)/5)) ∂μ) ≤ B) :
    (∫⁻ z, ENNReal.ofReal (scalarCost k ν (Y z) (D z)) ∂μ) ≤ 1 + A + B := by
  have he (z : α) : ENNReal.ofReal (scalarCost k ν (Y z) (D z)) =
      1 + ENNReal.ofReal (‖Y z‖^(4*k)) +
      ENNReal.ofReal ((‖D z‖ / ν)^((7:ℝ)/5)) := by
    unfold scalarCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  simp_rw [he]
  have hm : Measurable (fun z => ENNReal.ofReal (‖Y z‖^(4*k))) :=
    (hy.norm.pow_const _).ennreal_ofReal
  have hm1 : Measurable (fun z => 1 + ENNReal.ofReal (‖Y z‖^(4*k))) := measurable_const.add hm
  rw [lintegral_add_left hm1,lintegral_add_left (show Measurable (fun _ : α => (1:ℝ≥0∞)) from measurable_const),
    lintegral_const,measure_univ,mul_one]
  exact add_le_add (add_le_add le_rfl hY) hD

#print axioms scalarCost_bound
end KineticRiesz.Pro.Fluct
