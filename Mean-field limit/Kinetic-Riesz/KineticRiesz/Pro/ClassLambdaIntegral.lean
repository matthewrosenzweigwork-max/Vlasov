module

public import KineticRiesz.Pro.ClassLambdaRow

/-! Transfer of the grid-row bound to surviving paths using the sublaw
from the stopped comparison. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Class
open KineticRiesz.LaneF KineticRiesz.Impl.LaneA.ThClass KineticRiesz.Impl.LaneF
variable {d q n : ℕ} {hq : 2 * q ≤ d} {a b A r : ℝ}

/-- A path integral measured by outer probability. -/
theorem time_bad_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {S : Set X} (hS : MeasurableSet S) {T u : ℝ} (hT : 0 ≤ T) (hu : 0 < u)
    {g : ℝ → X → ℝ} (hm : Measurable (fun p : X × ℝ => g p.2 p.1))
    (hnn : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ g t x)
    {B : ℝ≥0∞} (h : ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ x in S, ENNReal.ofReal (g t x) ∂ν ≤ B) :
    ν {x | x ∈ S ∧ u < ∫ t in (0 : ℝ)..T, g t x} ≤
      ENNReal.ofReal T * B / ENNReal.ofReal u := by
  let F := fun x => ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (g t x)
  have hFm : Measurable F := hm.ennreal_ofReal.lintegral_prod_right
  have hs : {x | x ∈ S ∧ u < ∫ t in (0 : ℝ)..T, g t x} ⊆ {x | ENNReal.ofReal u ≤ F x} ∩ S := by
    rintro x ⟨hx, hu'⟩
    refine ⟨?_, hx⟩
    rw [intervalIntegral.integral_of_le hT] at hu'
    have hi : IntegrableOn (fun t => g t x) (Ioc (0 : ℝ) T) := by
      by_contra hno
      rw [integral_undef hno] at hu'
      exact hu.not_gt hu'
    have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] fun t => g t x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hnn x hx t ⟨ht.1.le, ht.2⟩
    change ENNReal.ofReal u ≤ ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (g t x)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hpos]
    exact ENNReal.ofReal_le_ofReal hu'.le
  refine (measure_mono hs).trans ?_
  rw [← Measure.restrict_apply (measurableSet_le measurable_const hFm)]
  refine (meas_ge_le_lintegral_div hFm.aemeasurable (ENNReal.ofReal_pos.mpr hu).ne'
    ENNReal.ofReal_ne_top).trans ?_
  refine ENNReal.div_le_div_right ?_ _
  unfold F
  rw [lintegral_lintegral_swap hm.ennreal_ofReal.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ : ℝ => B)
    (fun t ht => h t ⟨ht.1.le, ht.2⟩)).trans ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

lemma lambda_value_nn (hq : 2 * q ≤ d) (a : ℝ) (hn : 0 < n) (Z : Fin n → Phase d) :
    0 ≤ lambdaValue hq a Z := by
  unfold lambdaValue
  refine add_nonneg zero_le_one ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove (⟨0, hn⟩ : Fin n) ?_
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (gridDist_nonneg _ _ _ _) _)

lemma lambda_measurable (hq : 2 * q ≤ d) (a : ℝ) (hn : 0 < n) :
    Measurable (lambdaValue (n := n) hq a) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g (i : Fin n) := fun Z : Fin n → Phase d =>
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, gridDist q hq (Z i).1 (Z j).1 ^ (-a - 1)
  have hg (i) : Measurable (g i) := by
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact ((continuous_gridDist q hq).measurable.comp
      (show Measurable (fun Z : Fin n → Phase d => ((Z i).1, (Z j).1)) by fun_prop)).pow_const _
  exact measurable_const.add (.iSup hg)

end KineticRiesz.Pro.Class
