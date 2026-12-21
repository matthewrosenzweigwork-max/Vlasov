module
public import KineticRiesz.Ext.KRTag.Velocity

/-! Compare the frozen sum in starDist with the norm of the product
space. Empty evaluation lists and repeated observations are both allowed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct
variable {d m : ℕ} {T : ℝ}

theorem vel_enorm_bounds (V : VelSpace d T m) :
    ‖V‖ₑ ≤ ‖V.1‖ₑ + ∑ ν, ‖V.2 ν‖ₑ ∧
    ‖V.1‖ₑ + ∑ ν, ‖V.2 ν‖ₑ ≤ (m+1:ℝ≥0∞) * ‖V‖ₑ := by
  have h₁ : ‖V.1‖ₑ ≤ ‖V‖ₑ := enorm_le_iff_norm_le.mpr (by
    rw [Prod.norm_def]; exact le_max_left _ _)
  have h₂ : ∀ ν, ‖V.2 ν‖ₑ ≤ ‖V‖ₑ := fun ν => enorm_le_iff_norm_le.mpr (by
    rw [Prod.norm_def]; exact (norm_le_pi_norm V.2 ν).trans (le_max_right _ _))
  constructor
  · have hr : ‖V.2‖ ≤ ∑ ν, ‖V.2 ν‖ := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      intro i
      exact Finset.single_le_sum (f := fun ν => ‖V.2 ν‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have hm : ‖V.2‖ₑ ≤ ∑ ν, ‖V.2 ν‖ₑ := by
      simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),ofReal_norm]
        using ENNReal.ofReal_le_ofReal hr
    rw [← ofReal_norm,Prod.norm_def,ENNReal.ofReal_max,ofReal_norm,ofReal_norm]
    exact max_le le_self_add (hm.trans le_add_self)
  · calc
      _ ≤ ‖V‖ₑ + ∑ _ν : Fin m, ‖V‖ₑ := add_le_add h₁ (Finset.sum_le_sum fun ν _ => h₂ ν)
      _ = _ := by simp [add_mul,add_comm]

theorem starDist_bounds (tν : Fin m → ℝ) (Y : ℝ → Pos d) (V W : VelSpace d T m)
    (hY : (V.1 : ℝ → Pos d) =ᵐ[volume.restrict (Icc 0 T)] Y)
    (ho : ∀ ν, Y (tν ν) = V.2 ν) :
    ‖V-W‖ₑ ≤ starDist tν Y W ∧ starDist tν Y W ≤ (m+1:ℝ≥0∞) * ‖V-W‖ₑ := by
  have h : starDist tν Y W = ‖(V-W).1‖ₑ + ∑ ν, ‖(V-W).2 ν‖ₑ := by
    unfold starDist
    simp_rw [ho]
    congr 1
    change _ = ‖V.1-W.1‖ₑ
    rw [Lp.enorm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub V.1 W.1, hY] with t ht hv
    rw [ht,Pi.sub_apply,hv]
  rw [h]
  exact vel_enorm_bounds (V-W)

#print axioms starDist_bounds
end KineticRiesz.Pro.Tagged
