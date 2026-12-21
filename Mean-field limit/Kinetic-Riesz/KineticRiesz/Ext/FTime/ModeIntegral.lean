module
public import KineticRiesz.Ext.FTime.Modulus
public import KineticRiesz.Ext.KRFluct.Transfer

/-! Uniform expected Fourier cost, before transfer along the interacting paths. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {d k : ℕ} {q M : ℝ}

def integratedCost (q : ℝ) (k : ℕ) (Y D : PhaseE d → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (modeCost q k Y D ξ)

theorem integratedCost_measurable {α : Type} [MeasurableSpace α]
    (q : ℝ) (k : ℕ) {Y D : α → PhaseE d → ℂ}
    (hy : Measurable (Function.uncurry Y)) (hm : Measurable (Function.uncurry D)) :
    Measurable (fun p => integratedCost q k (Y p) (D p)) := by
  exact Measurable.lintegral_prod_right (modeCost_measurable q k hy hm).ennreal_ofReal

theorem integratedCost_bound {α : Type} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ]
    (q : ℝ) (k : ℕ) {Y D : α → PhaseE d → ℂ}
    (hy : Measurable (Function.uncurry Y)) (hm : Measurable (Function.uncurry D))
    (h : ∀ ξ, (∫⁻ z, ENNReal.ofReal (scalarCost k (1+‖ξ‖^2) (Y z ξ) (D z ξ)) ∂μ)
      ≤ ENNReal.ofReal M) :
    (∫⁻ z, integratedCost q k (Y z) (D z) ∂μ) ≤ ENNReal.ofReal M *
      ∫⁻ ξ : PhaseE d, ENNReal.ofReal (decay (q-3/(k:ℝ)) ξ ^ 2) := by
  unfold integratedCost
  rw [lintegral_lintegral_swap
      (f := fun z ξ => ENNReal.ofReal (modeCost q k (Y z) (D z) ξ))
      (modeCost_measurable q k hy hm).ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  simp only [modeCost, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_of_nonneg_right (h ξ) bot_le

theorem shifted_cost_integrable (hq : (d:ℝ) < q - 3 / (k:ℝ)) :
    (∫⁻ ξ : PhaseE d, ENNReal.ofReal (decay (q-3/(k:ℝ)) ξ ^ 2)) ≠ ⊤ :=
  ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp
    (decay_sq hq).hasFiniteIntegral).ne

theorem choose_mode_power (hq : (d:ℝ) < q) :
    ∃ k : ℕ, 3 ≤ k ∧ (d:ℝ) < q - 3 / (k:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/(q-(d:ℝ)))
  refine ⟨k+3, by omega, ?_⟩
  have hk' : 3 / (q-(d:ℝ)) < ((k+3:ℕ) : ℝ) := hk.trans_le
    (by exact_mod_cast Nat.le_add_right k 3)
  have hh := (div_lt_iff₀ (sub_pos.mpr hq)).mp hk'
  exact lt_sub_comm.mp ((div_lt_iff₀' (by positivity)).mpr hh)

#print axioms integratedCost_bound
#print axioms shifted_cost_integrable
end KineticRiesz.Pro.Fluct
