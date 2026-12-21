module
public import KineticRiesz.Pro.MainCDeleteCount
public import KineticRiesz.Pro.MainCDeleteRaw

/-! Reduction of clipping at one scale to a deletion estimate for each tag. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneB.LemStats
variable {d N : ℕ}
def tagW (b : Phase d → Phase d → ℝ) (p : Tag N) (Z : Config d N) :=
  ‖b (Z p.1) (Z p.2)‖ₑ

lemma tagW_meas {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b)) (p : Tag N) :
    Measurable (tagW b p) :=
  hb.enorm.comp (show Measurable (fun Z : Config d N => (Z p.1, Z p.2)) from (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))

lemma tagW_del (b : Phase d → Phase d → ℝ) (p : Tag N) (x y : Config d N) :
    tagW b p (zdMap (pairSet p) x y) = tagW b p x := by
  rw [tagW,zdMap_of_mem (mem_pairSet.mpr (Or.inl rfl)),
    zdMap_of_mem (mem_pairSet.mpr (Or.inr rfl))]
  rfl

theorem clip_ustat (hN : 2 ≤ N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {S : Config d N → ℝ} (hS : Measurable S) {L : ℝ} {B : ℝ≥0∞}
    (hB : ∀ p : Tag N, p.1 ≠ p.2 →
      ∫⁻ Z, tagW b p Z * (if L < |S Z| then 1 else 0) ∂Measure.pi (fun _ => μ) ≤ B) :
    ∫⁻ Z, clipCostAt L (S Z) (ustat b Z) ∂Measure.pi (fun _ => μ) ≤ (N : ℝ≥0∞)*B := by
  let D := fun Z => if L < |S Z| then (1:ℝ≥0∞) else 0
  have hm : Measurable D := Measurable.ite (measurableSet_lt measurable_const hS.abs)
    measurable_const measurable_const
  let I := (Finset.univ : Finset (Tag N)).filter (fun p => p.1 ≠ p.2)
  have hcard : I.card = N * (N - 1) := by
    have hoff : I = Finset.offDiag Finset.univ := by ext p; simp [I,Finset.mem_offDiag]
    rw [hoff,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,Nat.mul_sub_one]
  have hnr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let a := ((N:ℝ)-1)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr (sub_pos.mpr hnr)).le
  have hcoeff : ‖a‖ₑ * I.card = (N : ℝ≥0∞) := by
    rw [Real.enorm_of_nonneg ha, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_natCast, hcard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    unfold a
    congr 1
    field_simp
  calc
    _ ≤ ∫⁻ Z, ‖a‖ₑ * ∑ p ∈ I, tagW b p Z * D Z ∂Measure.pi (fun _ => μ) := by
      refine lintegral_mono fun Z => ?_
      rw [clipCostAt_eq,ustat,enorm_mul,← Finset.sum_mul,mul_assoc]
      exact mul_le_mul_right (mul_le_mul_left (enorm_sum_le _ _) _) _
    _ ≤ ‖a‖ₑ * ∑ _p ∈ I, B := by
      rw [lintegral_const_mul' _ _ (by finiteness),lintegral_finsetSum _ (fun p _ => show Measurable (fun Z => tagW b p Z * D Z) from (tagW_meas hb p).mul hm)]
      exact mul_le_mul_right (Finset.sum_le_sum fun p hp => hB p (Finset.mem_filter.mp hp).2) _
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,hcoeff]

theorem mass_tag (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    (p : Tag N) (hp : p.1 ≠ p.2) :
    ∫⁻ Z, tagW b p Z ∂Measure.pi (fun _ => μ) =
      ∫⁻ t, ‖Function.uncurry b t‖ₑ ∂μ.prod μ :=
  (measurePreserving_pair μ hp).lintegral_comp hb.enorm

theorem clip_ustat_delete (hN : 2 ≤ N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hb : Measurable (Function.uncurry b))
    {S : Finset (Fin N) → Config d N → ℝ} (hS : ∀ A, Measurable (S A))
    {L : ℝ} (hL : 0 < L) {C B D : ℝ≥0∞}
    (hC : ∫⁻ t, ‖Function.uncurry b t‖ₑ ∂μ.prod μ ≤ C)
    (hB : ∀ p : Tag N, p.1 ≠ p.2 → ∀ x, eLpNorm (fun y =>
        S (afterTag p) (zdMap (pairSet p) x y)) 2 (Measure.pi fun _ => μ) ≤ B)
    (hD : ∀ p : Tag N, p.1 ≠ p.2 →
      ∫⁻ Z, tagW b p Z * ‖S Finset.univ Z - S (afterTag p) Z‖ₑ ∂Measure.pi (fun _ => μ) ≤ D) :
    ∫⁻ Z, clipCostAt L (S Finset.univ Z) (ustat b Z) ∂Measure.pi (fun _ => μ) ≤
      (N : ℝ≥0∞) * (C * (ENNReal.ofReal (2/L)^2 * B^2) + ENNReal.ofReal (2/L)*D) := by
  refine clip_ustat hN μ hb (hS _) (fun p hp => ?_)
  refine (weighted_delete μ (pairSet p) (tagW b p) _ _ (tagW_meas hb p)
    (hS _) (tagW_del _ _) hL (hB p hp)).trans ?_
  rw [mass_tag μ hb p hp]
  exact add_le_add (mul_le_mul_left hC _) (mul_le_mul_right (hD p hp) _)

end KineticRiesz.Pro.MainC
