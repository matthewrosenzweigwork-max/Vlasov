module

public import KineticRiesz.Impl.LaneH.G4b.FrameExtField
public import KineticRiesz.Frozen.Shared.IsProbDensity

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C3c (the component family hypotheses of
`extField_small_allk` in the moving frames; l.7737-7741)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C4. The staged `KernelField.extField_small_allk` (and its
`π`-a.e. lift `CenterMeas.extField_small_allk_ae`) takes a family `fam` with `C¹` spatial densities, supports in the
moving-frame balls `closedBall (ℓ⁻¹ c_k + u p_k) R`, and mass `≤ M`. Here `fam k = scaleX ℓ⁻¹ (comp k (uℓ))`, the
`ℓ⁻¹`-dilated components of `FrameExt.frameExt_eq_extField`.
* `spatialDensity_scaleX_inv`, `contDiff_spatialDensity_scaleX_inv`, `integral_norm_spatialDensity_scaleX_inv`
  (mass one for a probability density), `tsupport_spatialDensity_scaleX_inv_subset`.
* `comp_support_of_frame`: support of the frame component in `closedBall 0 R` (positions) gives the physical support
  condition.
* `frameFam_hyps`: the three family hypotheses at `M = 1`, for all components at once (exit over ALL components,
  condition C2 of C's REVIEW_PRD42). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology Metric KineticRiesz
open KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

theorem spatialDensity_scaleX_inv {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : Phase d → ℝ) (x : Pos d) :
    spatialDensity (scaleX ℓ⁻¹ ψ) x = ℓ ^ d * spatialDensity ψ (ℓ • x) := by
  rw [spatialDensity_scaleX, inv_inv, inv_rpow_neg_eq hℓ, Real.rpow_natCast]

theorem contDiff_spatialDensity_scaleX_inv {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Phase d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k ψ z‖ ≤ C) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialDensity (scaleX ℓ⁻¹ ψ)) := by
  have h := (decayAll_spatialDensity (ι := Unit) (fun _ => hψ) (decay_unit hdec) (d + 2)).1 ()
  have e : spatialDensity (scaleX ℓ⁻¹ ψ) = fun x => ℓ ^ d * spatialDensity ψ (ℓ • x) :=
    funext (spatialDensity_scaleX_inv hℓ ψ)
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Pos d => spatialDensity ψ (ℓ • x)) :=
    h.comp (contDiff_id.const_smul ℓ)
  rw [e]
  exact contDiff_const.mul hc

theorem integral_spatialDensity_eq_one {ψ : Phase d → ℝ} (hψ : IsProbDensity ψ) :
    ∫ x, spatialDensity ψ x = 1 := by
  simp only [spatialDensity]
  rw [← hψ.2.2, show (volume : Measure (Phase d)) = (volume : Measure (Pos d)).prod volume from rfl,
    integral_prod _ hψ.2.1]

theorem integral_norm_spatialDensity_scaleX_inv {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Phase d → ℝ}
    (hψ : IsProbDensity ψ) : ∫ x, ‖spatialDensity (scaleX ℓ⁻¹ ψ) x‖ = 1 := by
  have hnn : ∀ x, 0 ≤ spatialDensity ψ x := fun x => integral_nonneg fun v => hψ.1 _
  have e : (fun x => ‖spatialDensity (scaleX ℓ⁻¹ ψ) x‖) =
      fun x => ℓ ^ d * spatialDensity ψ (ℓ • x) := by
    funext x
    rw [spatialDensity_scaleX_inv hℓ, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hℓ.le _) (hnn _))]
  have hpos : 0 < ℓ ^ d := pow_pos hℓ d
  rw [e, integral_const_mul, Measure.integral_comp_smul (μ := (volume : Measure (Pos d)))
    (spatialDensity ψ) ℓ, finrank_euclideanSpace_fin, integral_spatialDensity_eq_one hψ, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.2 hpos), mul_inv_cancel₀ hpos.ne']

theorem tsupport_spatialDensity_scaleX_inv_subset {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Phase d → ℝ} {w : Pos d}
    {R : ℝ} (h : ∀ z, ψ z ≠ 0 → ‖ℓ⁻¹ • z.1 - w‖ ≤ R) :
    tsupport (spatialDensity (scaleX ℓ⁻¹ ψ)) ⊆ closedBall w R := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [Function.mem_support, spatialDensity_scaleX_inv hℓ] at hx
  have h2 : spatialDensity ψ (ℓ • x) ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨v, hv⟩ : ∃ v, ψ (ℓ • x, v) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h2
    simp [spatialDensity, hcon]
  have := h _ hv
  rw [mem_closedBall, dist_eq_norm]
  simpa [inv_smul_smul₀ hℓ.ne'] using this

/-- positions of the frame component in `closedBall 0 R` give the physical support condition -/
theorem comp_support_of_frame {ℓ : ℝ} (hℓ : 0 < ℓ) {c p : Pos d} {φ : ℝ → Phase d → ℝ} {u R : ℝ}
    (h : ∀ z, frameScale ℓ c p φ u z ≠ 0 → ‖z.1‖ ≤ R) :
    ∀ z, φ (u * ℓ) z ≠ 0 → ‖ℓ⁻¹ • z.1 - (ℓ⁻¹ • c + u • p)‖ ≤ R := by
  intro z hz
  refine h (ℓ⁻¹ • z.1 - (ℓ⁻¹ • c + u • p), z.2 - p) ?_
  rw [frameScale_eq_shift hℓ]
  simp only [scaleX, inv_inv, sub_add_cancel, smul_inv_smul₀ hℓ.ne']
  exact mul_ne_zero (Real.rpow_pos_of_pos (inv_pos.2 hℓ) _).ne' hz

/-- C3c: the family hypotheses of `extField_small_allk` (at `M = 1`) for the dilated components, given that every
frame component is supported in positions `‖y‖ ≤ R`. -/
theorem frameFam_hyps {L : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (ϖ : Fin L → Pos d × Pos d)
    {comp : Fin L → ℝ → Phase d → ℝ} {u R : ℝ}
    (hpd : ∀ k, IsProbDensity (comp k (u * ℓ)))
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (comp k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (comp k (u * ℓ)) z‖ ≤ C)
    (hsupp : ∀ k z, frameScale ℓ (ϖ k).1 (ϖ k).2 (comp k) u z ≠ 0 → ‖z.1‖ ≤ R) :
    (∀ k, ContDiff ℝ 1 (spatialDensity (scaleX ℓ⁻¹ (comp k (u * ℓ))))) ∧
    (∀ k, tsupport (spatialDensity (scaleX ℓ⁻¹ (comp k (u * ℓ)))) ⊆
      closedBall (ℓ⁻¹ • (ϖ k).1 + u • (ϖ k).2) R) ∧
    (∀ k, ∫ z, ‖spatialDensity (scaleX ℓ⁻¹ (comp k (u * ℓ))) z‖ ≤ 1) :=
  ⟨fun k => (contDiff_spatialDensity_scaleX_inv hℓ (hφ k) (hdec k)).of_le (by exact_mod_cast le_top),
    fun k => tsupport_spatialDensity_scaleX_inv_subset hℓ (comp_support_of_frame hℓ (hsupp k)),
    fun k => (integral_norm_spatialDensity_scaleX_inv hℓ (hpd k)).le⟩

end KineticRiesz.Impl.LaneH.G4b
