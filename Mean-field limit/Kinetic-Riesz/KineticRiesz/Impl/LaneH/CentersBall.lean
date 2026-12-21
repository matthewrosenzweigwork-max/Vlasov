module

public import KineticRiesz.Frozen.LaneH.ParamLaw
public import KineticRiesz.Frozen.LaneH.RestrictDensity

/-!
# Centers of `paramLaw` lie in the restriction ball (diameter premise of G4a, l.7739-7742)
-/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH

open MeasureTheory

theorem densLaw_restrictDensity_ae_norm_le {d : ℕ} (r : ℝ) (c : Pos d → ℝ) :
    ∀ᵐ x ∂(LaneG.densLaw (LaneH.restrictDensity r c)), ‖x‖ ≤ r := by
  rw [ae_iff]
  unfold LaneG.densLaw
  have hs : MeasurableSet {x : Pos d | ¬ ‖x‖ ≤ r} :=
    (isClosed_le continuous_norm continuous_const).isOpen_compl.measurableSet
  rw [withDensity_apply' _ {x : Pos d | ¬ ‖x‖ ≤ r}]
  rw [setLIntegral_congr_fun hs (g := fun _ => 0) (fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx
    simp [LaneH.restrictDensity, hx])]
  simp

theorem pi_ae_center_norm_le {d L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (j : Fin L) :
    ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L =>
      (LaneG.densLaw (LaneH.restrictDensity r c)).prod (LaneG.densLaw p))), ‖(ϖ j).1‖ ≤ r := by
  have h1 := densLaw_restrictDensity_ae_norm_le r c
  rw [ae_iff] at h1 ⊢
  have hset : {ϖ : Fin L → Pos d × Pos d | ¬ ‖(ϖ j).1‖ ≤ r} =
      Function.eval j ⁻¹' ({x : Pos d | ¬ ‖x‖ ≤ r} ×ˢ Set.univ) := by
    ext ϖ; simp
  rw [hset]
  have : SigmaFinite (LaneG.densLaw p) := by unfold LaneG.densLaw; infer_instance
  have : SigmaFinite (LaneG.densLaw (LaneH.restrictDensity r c)) := by
    unfold LaneG.densLaw; infer_instance
  refine Measure.pi_eval_preimage_null _ ?_
  rw [Measure.prod_prod, h1, zero_mul]

/-- under `paramLaw` with restricted center density, almost surely every center lies in the closed
`r`-ball -/
theorem paramLaw_ae_centers_mem_ball {d L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(LaneH.paramLaw L (LaneH.restrictDensity r c) p B C₀ R₀), ∀ j, ‖(ϖ j).1‖ ≤ r := by
  unfold LaneH.paramLaw
  have hpi : ∀ᵐ ϖ ∂(Measure.pi (fun _ : Fin L =>
      (LaneG.densLaw (LaneH.restrictDensity r c)).prod (LaneG.densLaw p))), ∀ j, ‖(ϖ j).1‖ ≤ r :=
    ae_all_iff.2 fun j => pi_ae_center_norm_le r c p j
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le hpi

/-- consequence used by G4a: all pairwise center distances are at most `2r` -/
theorem paramLaw_ae_center_dist_le {d L : ℕ} (r : ℝ) (c p : Pos d → ℝ) (B C₀ R₀ : ℝ) :
    ∀ᵐ ϖ ∂(LaneH.paramLaw L (LaneH.restrictDensity r c) p B C₀ R₀),
      ∀ i j, ‖(ϖ j).1 - (ϖ i).1‖ ≤ 2 * r := by
  filter_upwards [paramLaw_ae_centers_mem_ball r c p B C₀ R₀] with ϖ h i j
  calc ‖(ϖ j).1 - (ϖ i).1‖ ≤ ‖(ϖ j).1‖ + ‖(ϖ i).1‖ := norm_sub_le _ _
    _ ≤ 2 * r := by linarith [h i, h j]

end KineticRiesz.Impl.LaneH
