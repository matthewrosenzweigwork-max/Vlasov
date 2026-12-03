import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.IterationStep

/-!
# Lipschitz phase-space densities with bounded support

supporting estimate `g_local_existence` (infrastructure). The `C⁰` limit of the iterates (4.35) is only
`z`-Lipschitz, not `C¹`, so the density/field lemmas of `SolutionRegularity.lean` are re-proved
here under the weaker standing hypotheses `IsLipBounded u T R M Λ` (support in `‖x‖, ‖v‖ ≤ R`,
`|u| ≤ M`, `z`-Lipschitz constant `Λ`, all on `[0, T]`). Only the elementary kernel bounds of
`Kernel.lean` are used.

`IsC1Bounded.continuousOn_density`: the density of a `C¹` bounded-support `u` is jointly
continuous on `[0, T] × ℝ³`. `IsC1Bounded.fieldC1_of_fieldC1Lip` converts the forwarded
field-`C¹` shape for Lipschitz densities (UPDATE 3, consumed as the explicit hypothesis `hF1`)
into the UPDATE-2 shape consumed by `iterationStep_invariant_of_fieldC1`; it is a conditional
helper and does not close any node.
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal

/-- Standing hypotheses for a Lipschitz density on `[0, T]`. -/
structure IsLipBounded (u : ℝ → Phase → ℝ) (T R M Λ : ℝ) : Prop where
  support : ∀ t ∈ Icc 0 T, ∀ x v, u t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R
  bound : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M
  lip_nonneg : 0 ≤ Λ
  lip : ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Λ * ‖z - z'‖

theorem IsC1Bounded.isLipBounded {u : ℝ → Phase → ℝ} {T R M Λ : ℝ} (h : IsC1Bounded u T R)
    (hM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ t ∈ Icc 0 T, ∀ z z', |u t z - u t z'| ≤ Λ * ‖z - z'‖) : IsLipBounded u T R M Λ :=
  ⟨h.support, hM, hΛ0, hΛ⟩

namespace IsLipBounded

variable {u : ℝ → Phase → ℝ} {T R M Λ : ℝ} (h : IsLipBounded u T R M Λ)
include h

theorem lipschitzWith_slice {t : ℝ} (ht : t ∈ Icc 0 T) : LipschitzWith (Real.toNNReal Λ) (u t) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ h.lip_nonneg]
    exact h.lip t ht z z'

theorem continuous_slice {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (u t) :=
  (h.lipschitzWith_slice ht).continuous

theorem integrable_slice {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    Integrable fun v => u t (phase y v) := by
  have hc : Continuous fun v => u t (phase y v) :=
    (h.continuous_slice ht).comp (phaseL.continuous.comp (continuous_const.prodMk continuous_id))
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun v hv => ?_)
  by_contra hne
  exact hv (mem_closedBall_zero_iff.2 (h.support t ht y v hne).2)

theorem density_support {t : ℝ} (ht : t ∈ Icc 0 T) {y : Space}
    (hy : spatialDensity u t y ≠ 0) : ‖y‖ ≤ R := by
  by_contra hlt
  apply hy
  unfold spatialDensity
  have : (fun v => u t (phase y v)) = fun _ => 0 := by
    funext v
    by_contra hne
    exact hlt (h.support t ht y v hne).1
  rw [this, integral_zero]

theorem density_bound {t : ℝ} (ht : t ∈ Icc 0 T) (y : Space) :
    |spatialDensity u t y| ≤ M * cBallVol R :=
  abs_integral_le_of_support (fun _ => h.bound t ht _) (fun v hv => (h.support t ht y v hv).2)

theorem density_lipschitz {t : ℝ} (ht : t ∈ Icc 0 T) (y y' : Space) :
    |spatialDensity u t y - spatialDensity u t y'| ≤ Λ * cBallVol R * ‖y - y'‖ := by
  unfold spatialDensity
  rw [← integral_sub (h.integrable_slice ht y) (h.integrable_slice ht y')]
  have := abs_integral_le_of_support (g := fun v => u t (phase y v) - u t (phase y' v))
    (η := Λ * ‖y - y'‖) (R := R) (fun v => by
      have := h.lip t ht (phase y v) (phase y' v)
      rwa [phase_sub, sub_self, norm_phase_zero] at this)
    (fun v hv => by
      by_contra hlt
      apply hv
      have h1 : u t (phase y v) = 0 := by
        by_contra hne; exact hlt (h.support t ht y v hne).2
      have h2 : u t (phase y' v) = 0 := by
        by_contra hne; exact hlt (h.support t ht y' v hne).2
      rw [h1, h2, sub_zero])
  calc _ ≤ Λ * ‖y - y'‖ * cBallVol R := this
    _ = Λ * cBallVol R * ‖y - y'‖ := by ring

theorem continuous_density {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous (spatialDensity u t) := by
  have hL : LipschitzWith (Real.toNNReal (Λ * cBallVol R)) (spatialDensity u t) :=
    LipschitzWith.of_dist_le_mul fun y y' => by
      rw [Real.dist_eq, dist_eq_norm,
        Real.coe_toNNReal _ (mul_nonneg h.lip_nonneg (cBallVol_nonneg R))]
      exact h.density_lipschitz ht y y'
  exact hL.continuous

theorem field_integrable {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    Integrable fun y => spatialDensity u t y • coulombForce (x - y) :=
  (field_bound (h.continuous_density ht).aestronglyMeasurable (M := M * cBallVol R)
    (R := R + 1) (h.density_bound ht)
    (fun y hy => by linarith [h.density_support ht hy]) x).1

theorem norm_field_le {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    ‖coulombField u t x‖ ≤ M * cBallVol R * kernelConst (R + 1) :=
  (field_bound (h.continuous_density ht).aestronglyMeasurable (M := M * cBallVol R)
    (R := R + 1) (h.density_bound ht)
    (fun y hy => by linarith [h.density_support ht hy]) x).2

theorem field_lipschitz' {t : ℝ} (ht : t ∈ Icc 0 T) (x x' : Space) :
    ‖coulombField u t x - coulombField u t x'‖ ≤ iterFieldLip Λ R * ‖x - x'‖ := by
  have := field_lipschitz (R := R + 1) (M := M * cBallVol R) (Λ := Λ * cBallVol R)
    (h.continuous_density ht).aestronglyMeasurable
    (h.density_bound ht) (fun y hy => by linarith [h.density_support ht hy])
    (mul_nonneg h.lip_nonneg (cBallVol_nonneg R)) (h.density_lipschitz ht) x x'
  unfold coulombField
  calc _ ≤ _ := this
    _ = iterFieldLip Λ R * ‖x - x'‖ := by unfold iterFieldLip; ring

end IsLipBounded

/-- Difference of the densities of two Lipschitz densities (possibly at different times). -/
theorem density_diff_le {u₁ u₂ : ℝ → Phase → ℝ} {T R M₁ Λ₁ M₂ Λ₂ : ℝ}
    (h₁ : IsLipBounded u₁ T R M₁ Λ₁) (h₂ : IsLipBounded u₂ T R M₂ Λ₂) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) {η : ℝ} (hη : ∀ z, |u₁ t₁ z - u₂ t₂ z| ≤ η)
    (y : Space) : |spatialDensity u₁ t₁ y - spatialDensity u₂ t₂ y| ≤ η * cBallVol R := by
  unfold spatialDensity
  rw [← integral_sub (h₁.integrable_slice ht₁ y) (h₂.integrable_slice ht₂ y)]
  refine abs_integral_le_of_support (fun v => hη _) (fun v hv => ?_)
  by_contra hlt
  apply hv
  have e1 : u₁ t₁ (phase y v) = 0 := by
    by_contra hne; exact hlt (h₁.support t₁ ht₁ y v hne).2
  have e2 : u₂ t₂ (phase y v) = 0 := by
    by_contra hne; exact hlt (h₂.support t₂ ht₂ y v hne).2
  rw [e1, e2, sub_zero]

/-- Difference of the fields of two Lipschitz densities (possibly at different times). -/
theorem field_diff_le' {u₁ u₂ : ℝ → Phase → ℝ} {T R M₁ Λ₁ M₂ Λ₂ : ℝ}
    (h₁ : IsLipBounded u₁ T R M₁ Λ₁) (h₂ : IsLipBounded u₂ T R M₂ Λ₂) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) {η : ℝ} (hη : ∀ z, |u₁ t₁ z - u₂ t₂ z| ≤ η)
    (x : Space) :
    ‖coulombField u₁ t₁ x - coulombField u₂ t₂ x‖ ≤ η * cBallVol R * kernelConst (R + 1) := by
  unfold coulombField
  rw [field_sub (h₁.field_integrable ht₁ x) (h₂.field_integrable ht₂ x)]
  exact (field_bound
    ((h₁.continuous_density ht₁).sub (h₂.continuous_density ht₂)).aestronglyMeasurable
    (density_diff_le h₁ h₂ ht₁ ht₂ hη) (fun y hy => by
      by_contra hlt
      apply hy
      have e1 : spatialDensity u₁ t₁ y = 0 := by
        by_contra hne; linarith [h₁.density_support ht₁ hne]
      have e2 : spatialDensity u₂ t₂ y = 0 := by
        by_contra hne; linarith [h₂.density_support ht₂ hne]
      show spatialDensity u₁ t₁ y - spatialDensity u₂ t₂ y = 0
      rw [e1, e2, sub_zero]) x).2

/-- Joint continuity of the density from `y`-Lipschitz bounds and `t`-continuity. -/
theorem continuousOn_density_of_lip {u : ℝ → Phase → ℝ} {T R M Λ : ℝ}
    (h : IsLipBounded u T R M Λ)
    (hcont : ∀ y, ContinuousOn (fun t => spatialDensity u t y) (Icc 0 T)) :
    ContinuousOn (uncurry (spatialDensity u)) (Icc 0 T ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry (spatialDensity u))
    (Real.toNNReal (Λ * cBallVol R)) (fun t ht => ?_) (fun y _ => hcont y)
  refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (mul_nonneg h.lip_nonneg (cBallVol_nonneg R))]
  exact h.density_lipschitz ht y y'

/-- The density of a `C¹` bounded-support `u` is jointly continuous on `[0, T] × ℝ³`. -/
theorem IsC1Bounded.continuousOn_density {u : ℝ → Phase → ℝ} {T R : ℝ} (h : IsC1Bounded u T R) :
    ContinuousOn (uncurry (spatialDensity u)) (Icc 0 T ×ˢ univ) := by
  obtain ⟨M, -, hM⟩ := h.exists_bound
  obtain ⟨Λ, hΛ0, hΛ⟩ := h.exists_lipschitz
  have hL := h.isLipBounded hM hΛ0 hΛ
  refine continuousOn_density_of_lip hL fun y => ?_
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h.uniform_time (ε / (2 * (cBallVol R + 1)))
    (div_pos hε (by have := cBallVol_nonneg R; positivity))
  refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
  rw [Real.dist_eq]
  have := density_diff_le hL hL ht' ht (η := ε / (2 * (cBallVol R + 1)))
    (fun z => (hδ' t' ht' t ht (by rwa [← Real.dist_eq]) z).le) y
  have hB := cBallVol_nonneg R
  calc _ ≤ ε / (2 * (cBallVol R + 1)) * cBallVol R := this
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Conditional helper.** The forwarded field-`C¹` shape for Lipschitz densities with bounded
support (`hF1`, UPDATE 3 of `ConsumedEstimates.md`, verbatim) yields the UPDATE-2 shape for a
`C¹` bounded-support `u`. Does not discharge `hF1`. -/
theorem IsC1Bounded.fieldC1_of_fieldC1Lip {u : ℝ → Phase → ℝ} {T R : ℝ} (h : IsC1Bounded u T R)
    (hT : 0 ≤ T)
    (hF1 : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ)) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x) ∧
      ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ) := by
  obtain ⟨M, -, hM⟩ := h.exists_bound
  obtain ⟨Λ, hΛ0, hΛ⟩ := h.exists_lipschitz
  have hL := h.isLipBounded hM hΛ0 hΛ
  exact hF1 (spatialDensity u) T R (M * cBallVol R) (Λ * cBallVol R) hT h.continuousOn_density
    (fun t ht y hy => hL.density_support ht hy) (fun t ht y => hL.density_bound ht y)
    (fun t ht y y' => hL.density_lipschitz ht y y')

end TerminalFieldCoulomb.Glassey
