module

public import KineticRiesz.Impl.LaneH.G4b.FrameComp
public import KineticRiesz.Impl.LaneH.ScaleField

/-! # Lane H checked helper: lem:gavg node G4b-4 sub-node C3a (the frame external field is the field of the
other components; l.7735-7741)
Author: worker-H (Claude Opus 5.5), 2026-12-15. Consumer: C3b (`FrameExt`), then G4b-4 (`idealMajorant_of_local_stab`,
interface 6a8a5e97), which feeds the frame external field to `hstab` (`rem_stability_cutoff`).
* `integrable_force_of_decay`: the force integrand of a smooth rapidly decreasing density is integrable (D's pattern,
  `LaneD.LocalLimit.rieszFieldSmooth_smul_sub`, provenance).
* `rieszFieldSmooth_const_mul_sum`: linearity of the field over finite sums of smooth rapidly decreasing densities.
* `rieszFieldSmooth_phaseShift`: the field of `z ↦ g(z.1 + w, z.2 + p)` at `y` is the field of `g` at `y + w`.
* `rieszFieldSmooth_scaleX_inv`: `F[scaleX ℓ⁻¹ ψ](y) = ℓ^{s+1} F[ψ](ℓ y)` (staged `rieszFieldSmooth_scaleX`).
* `frameScale_eq_shift`: `frameScale ℓ c p φ u z = scaleX ℓ⁻¹ (φ (uℓ)) (z.1 + (ℓ⁻¹c + up), z.2 + p)`.
* `frameField_split`: with weight `1/L` and `L ℓ^s = 1`, the total field in the frame of component `j`, minus the
  field of the frame component, is `extField` of the scaled components at `y + ℓ⁻¹ c + u p` (coefficient one,
  as in the staged `field_scaledComponent_coeff_one`, here for arbitrary smooth rapidly decreasing components). -/

set_option autoImplicit false

public section

namespace KineticRiesz.Impl.LaneH.G4b

open Set MeasureTheory Filter Topology KineticRiesz
open KineticRiesz.Impl.LaneD.FieldConv KineticRiesz.Impl.LaneD.FieldPackage
  KineticRiesz.Impl.LaneD.SpatialDecay

variable {d : ℕ}

theorem decay_unit {φ : Phase d → ℝ}
    (h : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) :
    ∀ k L : ℕ, ∃ C : ℝ, ∀ (_ : Unit) z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C :=
  fun k L => by obtain ⟨C, hC⟩ := h k L; exact ⟨C, fun _ => hC⟩

/-- the force integrand of a smooth rapidly decreasing density is integrable -/
theorem integrable_force_of_decay {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) (x : Pos d) :
    Integrable (fun y => rieszPotential s y • gradient (spatialDensity φ) (x - y)) := by
  have hd := one_le_d hs
  obtain ⟨β, c', hβ, hc', hg⟩ := abs_rieszPotential_le_kernel hs
  have hN : (d : ℝ) + 1 < ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hG := decayAll_gradient_spatialDensity (ι := Unit) (fun _ => hφ) (decay_unit hdec) (d + 2)
  obtain ⟨C, hC⟩ := hG.2 0
  have hb : ∀ w, ‖gradient (spatialDensity φ) w‖ ≤ C * (1 + ‖w‖) ^ (-((d + 2 : ℕ) : ℝ)) :=
    fun w => by simpa only [norm_iteratedFDeriv_zero] using hC () w
  exact integrable_conv_integrand hd (measurable_rieszPotential s) hβ hc' hg hN
    (hG.1 ()).continuous hb x

theorem differentiable_spatialDensity_of_decay {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hdec : ∀ k L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ k φ z‖ ≤ C) :
    Differentiable ℝ (spatialDensity φ) :=
  ((decayAll_spatialDensity (ι := Unit) (fun _ => hφ) (decay_unit hdec) (d + 2)).1 ()).differentiable
    (by simp)

/-- linearity of the field over finite sums of smooth rapidly decreasing densities -/
theorem rieszFieldSmooth_const_mul_sum {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d))
    {ι : Type} [Fintype ι] {φ : ι → Phase d → ℝ}
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k))
    (hdec : ∀ k, ∀ m L : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ L * ‖iteratedFDeriv ℝ m (φ k) z‖ ≤ C) (c : ℝ)
    (x : Pos d) :
    rieszFieldSmooth s (fun z => c * ∑ k, φ k z) x = c • ∑ k, rieszFieldSmooth s (φ k) x := by
  have hP : ∀ k, PhaseDecay ((d + 2 : ℕ) : ℝ) (fun _ : Unit => φ k) := fun k =>
    phaseDecay_of_decay (fun _ => hφ k) (decay_unit (hdec k)) (d + 2)
  have hρ : spatialDensity (fun z => c * ∑ k, φ k z) =
      fun x => c * ∑ k, spatialDensity (φ k) x := by
    funext x
    simp only [spatialDensity]
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => integrable_section (hP k) () x)]
  have hdiff : ∀ k, Differentiable ℝ (spatialDensity (φ k)) := fun k =>
    differentiable_spatialDensity_of_decay (hφ k) (hdec k)
  have hgr : gradient (spatialDensity (fun z => c * ∑ k, φ k z)) =
      fun y => c • ∑ k, gradient (spatialDensity (φ k)) y := by
    rw [hρ]
    funext y
    have hsum : HasFDerivAt (fun x => ∑ k, spatialDensity (φ k) x)
        (∑ k, fderiv ℝ (spatialDensity (φ k)) y) y :=
      HasFDerivAt.fun_sum (fun k _ => (hdiff k y).hasFDerivAt)
    have hcm := hsum.const_mul c
    show (InnerProductSpace.toDual ℝ (Pos d)).symm
        (fderiv ℝ (fun x => c * ∑ k, spatialDensity (φ k) x) y) =
      c • ∑ k, (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (spatialDensity (φ k)) y)
    rw [hcm.fderiv, map_smul, map_sum]
  have hint : ∀ k, Integrable (fun y => rieszPotential s y • gradient (spatialDensity (φ k)) (x - y)) :=
    fun k => integrable_force_of_decay hs (hφ k) (hdec k) x
  unfold rieszFieldSmooth
  rw [hgr]
  have hpt : (fun y => rieszPotential s y • (c • ∑ k, gradient (spatialDensity (φ k)) (x - y))) =
      fun y => c • ∑ k, rieszPotential s y • gradient (spatialDensity (φ k)) (x - y) := by
    funext y
    rw [smul_comm, Finset.smul_sum]
  simp only [hpt]
  rw [integral_smul, integral_finsetSum _ (fun k _ => hint k), Finset.sum_neg_distrib, smul_neg]

/-- the field of a phase-space translate -/
theorem rieszFieldSmooth_phaseShift (s : ℝ) (g : Phase d → ℝ) (w p y : Pos d) :
    rieszFieldSmooth s (fun z : Phase d => g (z.1 + w, z.2 + p)) y = rieszFieldSmooth s g (y + w) := by
  have hρ : spatialDensity (fun z : Phase d => g (z.1 + w, z.2 + p)) =
      fun x => spatialDensity g (x + w) := by
    funext x
    simp only [spatialDensity]
    exact integral_add_right_eq_self (fun v => g (x + w, v)) p
  have hgr : gradient (fun x => spatialDensity g (x + w)) = fun x => gradient (spatialDensity g) (x + w) := by
    funext x
    show (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (fun x => spatialDensity g (x + w)) x) =
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (spatialDensity g) (x + w))
    rw [fderiv_comp_add_right]
  unfold rieszFieldSmooth
  rw [hρ, hgr]
  simp only [sub_add_eq_add_sub]

theorem inv_rpow_neg_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) : ℓ⁻¹ ^ (-r) = ℓ ^ r := by
  rw [Real.inv_rpow hℓ.le, Real.rpow_neg hℓ.le, inv_inv]

/-- dilation by `ℓ⁻¹`: `F[scaleX ℓ⁻¹ ψ](y) = ℓ^{s+1} F[ψ](ℓ y)` -/
theorem rieszFieldSmooth_scaleX_inv {s : ℝ} (hs : s ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Phase d → ℝ}
    (hρ : Differentiable ℝ (spatialDensity ψ)) (y : Pos d) :
    rieszFieldSmooth s (scaleX ℓ⁻¹ ψ) y = ℓ ^ (s + 1) • rieszFieldSmooth s ψ (ℓ • y) := by
  rw [rieszFieldSmooth_scaleX hs (inv_pos.2 hℓ) hρ, inv_inv, inv_rpow_neg_eq hℓ]

/-- the frame component is a phase translate of the `ℓ⁻¹`-dilated physical component -/
theorem frameScale_eq_shift {ℓ : ℝ} (hℓ : 0 < ℓ) (c p : Pos d) (φ : ℝ → Phase d → ℝ) (u : ℝ) :
    frameScale ℓ c p φ u =
      fun z : Phase d => scaleX ℓ⁻¹ (φ (u * ℓ)) (z.1 + (ℓ⁻¹ • c + u • p), z.2 + p) := by
  funext z
  simp only [frameScale, scaleX, inv_inv, add_assoc]
  rw [inv_rpow_neg_eq hℓ, Real.rpow_natCast]

/-- C3a: the total field in the frame of component `j` minus the field of the frame component is the field of the
other (dilated) components (`extField`), at the frame-centre-shifted point. -/
theorem frameField_split {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {φ : Fin L → Phase d → ℝ}
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (φ k) z‖ ≤ C)
    (j : Fin L) (w p y : Pos d) :
    ℓ • rieszFieldSmooth s (fun z => (1 / (L : ℝ)) * ∑ k, φ k z) (ℓ • (y + w)) -
        rieszFieldSmooth s (fun z : Phase d => scaleX ℓ⁻¹ (φ j) (z.1 + w, z.2 + p)) y =
      extField s (fun k => scaleX ℓ⁻¹ (φ k)) j (y + w) := by
  have hρ : ∀ k, Differentiable ℝ (spatialDensity (φ k)) := fun k =>
    differentiable_spatialDensity_of_decay (hφ k) (hdec k)
  have hLinv : 1 / (L : ℝ) = ℓ ^ s := by
    have hL0 : (L : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hLℓ; exact zero_ne_one hLℓ
    field_simp
    linarith [hLℓ]
  have hcoef : ∀ X : Pos d, ℓ • ((1 / (L : ℝ)) • X) = ℓ ^ (s + 1) • X := by
    intro X
    rw [smul_smul, hLinv, Real.rpow_add_one hℓ.ne', mul_comm]
  rw [rieszFieldSmooth_const_mul_sum hs hφ hdec, rieszFieldSmooth_phaseShift, hcoef,
    Finset.smul_sum]
  have hk : ∀ k, ℓ ^ (s + 1) • rieszFieldSmooth s (φ k) (ℓ • (y + w)) =
      rieszFieldSmooth s (scaleX ℓ⁻¹ (φ k)) (y + w) := fun k =>
    (rieszFieldSmooth_scaleX_inv hs0 hℓ (hρ k) (y + w)).symm
  simp only [hk]
  unfold extField
  rw [Finset.filter_ne', ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]

/-- C3a in `frameScale` form (`w = ℓ⁻¹ c + u p`). -/
theorem frameScale_field_split {s : ℝ} (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) (hs0 : s ≠ 0) {L : ℕ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hLℓ : (L : ℝ) * ℓ ^ s = 1) {φ : Fin L → ℝ → Phase d → ℝ} (u : ℝ)
    (hφ : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k (u * ℓ)))
    (hdec : ∀ k, ∀ m N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖iteratedFDeriv ℝ m (φ k (u * ℓ)) z‖ ≤ C)
    (j : Fin L) (c p y : Pos d) :
    ℓ • rieszFieldSmooth s (fun z => (1 / (L : ℝ)) * ∑ k, φ k (u * ℓ) z) (ℓ • (y + ℓ⁻¹ • c + u • p)) -
        rieszFieldSmooth s (frameScale ℓ c p (φ j) u) y =
      extField s (fun k => scaleX ℓ⁻¹ (φ k (u * ℓ))) j (y + (ℓ⁻¹ • c + u • p)) := by
  rw [frameScale_eq_shift hℓ, add_assoc]
  exact frameField_split hs hs0 hℓ hLℓ hφ hdec j _ p y

end KineticRiesz.Impl.LaneH.G4b
