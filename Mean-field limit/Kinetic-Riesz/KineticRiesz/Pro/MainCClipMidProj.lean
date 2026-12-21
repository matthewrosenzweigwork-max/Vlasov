module
public import KineticRiesz.Pro.MainCClipMidRows

/-! Sum the three row terms over ordered pairs touching a prescribed label.
An unused coordinate suffices even for the two orders of the prescribed pair. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneB.LemStats KineticRiesz.Impl.LaneM.Grad
open KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ]
    {U V : Phase d → Phase d → ℝ} {A B D : ℝ≥0∞}

theorem midProjectionTerm_meas (hU : Measurable (Function.uncurry U)) (i j : Fin N) :
    Measurable (fun Z => midProjectionTerm N μ U Z i j) := by
  have hm : Measurable fun Z : Config d N => U (Z i) (Z j) :=
    hU.comp (show Measurable (fun Z : Config d N => (Z i,Z j)) by fun_prop)
  have hR : Measurable fun x => ∫ y, U x y ∂μ := hU.stronglyMeasurable.integral_prod_right.measurable
  have hL : Measurable fun x => ∫ y, U y x ∂μ := hU.stronglyMeasurable.integral_prod_left.measurable
  unfold midProjectionTerm recenter
  exact measurable_const.mul ((((hm.sub (hL.comp (measurable_pi_apply j))).sub
    (hR.comp (measurable_pi_apply i))).add measurable_const).sub hm)

def midProjCost (A B D : ℝ≥0∞) := (D + B*A) + (D + B*A) + B*A

theorem projection_contact_sum (hN : 3 ≤ N) (hU : Measurable (Function.uncurry U))
    (hV : Measurable (Function.uncurry V)) (p : Tag N) (hp : p.1 ≠ p.2)
    (hA : ∫⁻ t, ‖Function.uncurry U t‖ₑ ∂μ.prod μ ≤ A)
    (hB : ∫⁻ t, ‖Function.uncurry V t‖ₑ ∂μ.prod μ ≤ B)
    (hD : ∀ q : Tag N, q.1 ≠ q.2 → ¬ Disjoint (pairSet p) (pairSet q) →
      q ≠ p → q ≠ p.swap → ∫⁻ Z, tagW V p Z * ‖U (Z q.1) (Z q.2)‖ₑ
      ∂Measure.pi (fun _ => μ) ≤ D) :
    let P := orderedField (midProjectionTerm N μ U)
    (N:ℝ≥0∞) * (∫⁻ Z, tagW V p Z * ‖P Finset.univ Z - P (afterTag p) Z‖ₑ
      ∂Measure.pi (fun _ => μ)) ≤ 12*(N:ℝ≥0∞)*midProjCost A B D := by
  intro P
  have hN' : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hni : 0 ≤ ((N:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  let a := ENNReal.ofReal (((N:ℝ)-1)⁻¹)
  have ha : (N:ℝ≥0∞)*a ≤ 2 := by
    unfold a
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_ofNat 2]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < (N:ℝ)-1)]
    linarith
  have hc (i j : Fin N) : ∫⁻ Z, tagW V p Z * ‖midProjectionTerm N μ U Z i j‖ₑ
      ∂Measure.pi (fun _ => μ) ≤ a * midProjCost A B D := by
    refine le_trans ?_ (mul_le_mul_right (projection_contact hN hU hV p hp hA hB hD i j) a)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Z => ?_
    rw [midProjectionTerm,enorm_mul,Real.enorm_of_nonneg hni,mul_left_comm]
  have h := weighted_difference (Measure.pi (fun _ => μ)) p (tagW_meas hV p)
    (midProjectionTerm N μ U) (midProjectionTerm_meas hU)
    (fun q _ _ _ => hc q.1 q.2) (fun q _ _ => hc q.1 q.2)
  refine (mul_le_mul_right h (N:ℝ≥0∞)).trans ?_
  have hn1 : 1 ≤ (N:ℝ≥0∞) := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    _ = (4*N+2)*((N:ℝ≥0∞)*a)*midProjCost A B D := by ring
    _ ≤ (4*N+2*(N:ℝ≥0∞))*2*midProjCost A B D := by
      gcongr
      exact le_mul_of_one_le_right zero_le hn1
    _ = _ := by ring

#print axioms projection_contact_sum
end KineticRiesz.Pro.MainC
