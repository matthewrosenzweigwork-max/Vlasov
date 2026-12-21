module
public import KineticRiesz.Pro.MainCCenter

/-! Absolute summation for a U-statistic, with exact cardinality and normalization. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneB.LemStats

theorem ustat_l1 {d N : ℕ} (hN : 2 ≤ N) (μ : Measure (Phase d)) [IsProbabilityMeasure μ]
    {b : Phase d → Phase d → ℝ} (hm : Measurable (Function.uncurry b)) :
    ∫⁻ Z, ‖ustat (N := N) b Z‖ₑ ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ≥0∞) * ∫⁻ p, ‖Function.uncurry b p‖ₑ ∂(μ.prod μ) := by
  let P := Measure.pi fun _ : Fin N => μ
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2)
  have hnr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := sub_pos.mpr hnr
  have hcard : S.card = N * (N - 1) := by
    have hoff : S = Finset.offDiag Finset.univ := by
      ext p; simp [S, Finset.mem_offDiag]
    rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
  let a : ℝ := ((N : ℝ) - 1)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr hN0).le
  have hcoeff : ‖a‖ₑ * S.card = (N : ℝ≥0∞) := by
    rw [Real.enorm_of_nonneg ha, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_natCast, hcard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    unfold a
    congr 1
    field_simp
  let g := fun (p : Fin N × Fin N) (Z : Config d N) => ‖b (Z p.1) (Z p.2)‖ₑ
  have hg (p : Fin N × Fin N) : Measurable (g p) := by
    have hpair : Measurable (fun Z : Config d N => (Z p.1,Z p.2)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact hm.enorm.comp hpair
  have he (p) (hp : p ∈ S) : ∫⁻ Z, g p Z ∂P = ∫⁻ z, ‖Function.uncurry b z‖ₑ ∂(μ.prod μ) := by
    have hmp := measurePreserving_pair μ (Finset.mem_filter.mp hp).2
    rw [← hmp.map_eq, lintegral_map hm.enorm hmp.measurable]
    rfl
  calc ∫⁻ Z, ‖ustat (N := N) b Z‖ₑ ∂P
      ≤ ∫⁻ Z, ‖a‖ₑ * ∑ p ∈ S, g p Z ∂P := by
        refine lintegral_mono fun Z => ?_
        rw [ustat, enorm_mul]
        exact mul_le_mul_right (enorm_sum_le _ _) _
    _ = ‖a‖ₑ * ∑ p ∈ S, ∫⁻ Z, g p Z ∂P := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum _ (fun p _ => hg p)]
    _ = _ := by
        rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcoeff]

#print axioms ustat_l1
end KineticRiesz.Pro.MainC
