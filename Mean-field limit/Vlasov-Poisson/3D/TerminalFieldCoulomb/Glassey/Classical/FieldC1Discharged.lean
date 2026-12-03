import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.GlobalAssembly
import TerminalFieldCoulomb.Glassey.Analytic.FieldLipschitz
import TerminalFieldCoulomb.Glassey.Analytic.FieldC1

/-!
# Discharging the field-`C¹` input `hF1`

The analytic lane's `Analytic.exists_fderiv_field_family` (reviewed) has exactly the UPDATE-3
shape consumed as `hF1` by every `_of_fieldC1Lip` helper of the classical lane. This file
restates those results without `hF1` (new names; the conditional versions are kept unchanged).
It also bridges the two (field-identical) `IsC1Bounded` structures.

* `IsC1Bounded.toAnalytic`, `Analytic.IsC1Bounded.toClassical`: the bridge.
* `IsC1Bounded.fieldC1`: the UPDATE-2 shape, unconditionally.
* `local_existence`, `local_existence_frozenForm`, `exists_isFieldSol_local`,
  `exists_fieldSol_of_apriori`, `exists_global_of_apriori`,
  `glassey_thm_4_1_1_plasma_of_apriori` (still conditional on the a priori bounds `hap`).
-/

namespace TerminalFieldCoulomb.Glassey

open Set Filter Topology Metric MeasureTheory Function

/-- Bridge: classical-lane `IsC1Bounded` to the analytic lane's copy. -/
theorem IsC1Bounded.toAnalytic {u : ℝ → Phase → ℝ} {T R : ℝ} (h : IsC1Bounded u T R) :
    Analytic.IsC1Bounded u T R :=
  ⟨h.1, h.2⟩

/-- Bridge: the analytic lane's `IsC1Bounded` to the classical-lane copy. -/
theorem _root_.TerminalFieldCoulomb.Glassey.Analytic.IsC1Bounded.toClassical
    {u : ℝ → Phase → ℝ} {T R : ℝ} (h : Analytic.IsC1Bounded u T R) : IsC1Bounded u T R :=
  ⟨h.1, h.2⟩

/-- `hF1` (UPDATE-3 shape), discharged by the analytic lane. -/
theorem fieldC1Lip : ∀ (ρ : ℝ → Space → ℝ) (T R M Λ : ℝ), 0 ≤ T →
      ContinuousOn (uncurry ρ) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, ∀ y, ρ t y ≠ 0 → ‖y‖ ≤ R) → (∀ t ∈ Icc 0 T, ∀ y, |ρ t y| ≤ M) →
      (∀ t ∈ Icc 0 T, ∀ y y', |ρ t y - ρ t y'| ≤ Λ * ‖y - y'‖) →
      ∃ DE : ℝ → Space → Space →L[ℝ] Space,
        (∀ t ∈ Icc 0 T, ∀ x,
          HasFDerivAt (fun x' => ∫ y, ρ t y • coulombForce (x' - y)) (DE t x) x) ∧
        ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ) :=
  fun ρ T R M Λ hT hc hs hM hΛ => Analytic.exists_fderiv_field_family ρ T R M Λ hT hc hs hM hΛ

/-- The UPDATE-2 field-`C¹` shape for a `C¹` bounded-support density (unconditional). -/
theorem IsC1Bounded.fieldC1 {u : ℝ → Phase → ℝ} {T R : ℝ} (h : IsC1Bounded u T R)
    (hT : 0 ≤ T) :
    ∃ DE : ℝ → Space → Space →L[ℝ] Space,
      (∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (coulombField u t) (DE t x) x) ∧
      ContinuousOn (uncurry DE) (Icc 0 T ×ˢ univ) :=
  h.fieldC1_of_fieldC1Lip hT fieldC1Lip

/-- Local existence (unconditional version of `local_existence_of_fieldC1Lip`). -/
theorem local_existence (c : ℝ) {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ (E : ℝ → Space → Space) (DE : ℝ → Space → Space →L[ℝ] Space)
        (hE : IsC1SpaceField E DE),
        (∀ t ∈ Icc 0 T, ∀ x,
          E t x = c • coulombField (fun s z => f₀ (hE.isC1Field.lip.flow s z 0)) t x) ∧
        IsLipBounded (fun s z => f₀ (hE.isC1Field.lip.flow s z 0)) T (2 * R₀ + 1) M₀ (2 * L₀) :=
  local_existence_of_fieldC1Lip c fieldC1Lip hR₀ hM₀ hL₀

/-- Local existence in frozen form (unconditional version of
`local_existence_frozenForm_of_fieldC1Lip`). -/
theorem local_existence_frozenForm (c : ℝ) {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀)
    (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ F : ℝ → Phase → ℝ,
        ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) ∧
        F 0 = f₀ ∧
        (∀ t ∈ Icc 0 T, ∀ x, Integrable fun v => F t (phase x v)) ∧
        (∀ t ∈ Icc 0 T, ∀ x, Integrable fun y => spatialDensity F t y • coulombForce (x - y)) ∧
        (∀ t ∈ Icc 0 T, ∀ x v,
          fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) (Ici 0 ×ˢ univ) (t, phase x v)
            (1, phase v (c • coulombField F t x)) = 0) ∧
        IsLipBounded F T (2 * R₀ + 1) M₀ (2 * L₀) :=
  local_existence_frozenForm_of_fieldC1Lip c fieldC1Lip hR₀ hM₀ hL₀

/-- Local field-form existence (unconditional version of
`exists_isFieldSol_local_of_fieldC1Lip`). -/
theorem exists_isFieldSol_local (c : ℝ) {R₀ M₀ L₀ : ℝ} (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀)
    (hL₀ : 0 ≤ L₀) :
    ∃ T > 0, ∀ f₀ : Phase → ℝ, IsDatum f₀ R₀ M₀ L₀ →
      ∃ E, IsFieldSol c f₀ T E ∧ IsLipBounded (transportSol f₀ E) T (2 * R₀ + 1) M₀ (2 * L₀) :=
  exists_isFieldSol_local_of_fieldC1Lip c fieldC1Lip hR₀ hM₀ hL₀

/-- Continuation criterion (unconditional in `hF1`; still takes the a priori bounds `hap`). -/
theorem exists_fieldSol_of_apriori (c : ℝ) {f₀ : Phase → ℝ} {R₀ M₀ L₀ N R L : ℝ}
    (hd : IsDatum f₀ R₀ M₀ L₀) (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hap : ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol c f₀ T E → ∀ t ∈ Icc 0 T,
      (∀ x v, transportSol f₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
      ∀ z z', |transportSol f₀ E t z - transportSol f₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ E, IsFieldSol c f₀ N E ∧ IsLipBounded (transportSol f₀ E) N R M₀ L :=
  exists_fieldSol_of_apriori_of_fieldC1Lip c fieldC1Lip hd hR₀ hM₀ hL₀ hR hL hN hap

/-- Global existence (unconditional in `hF1`; still takes the per-horizon a priori bounds). -/
theorem exists_global_of_apriori (c : ℝ) {f₀ : Phase → ℝ} {R₀ M₀ L₀ : ℝ}
    (hd : IsDatum f₀ R₀ M₀ L₀) (hR₀ : 0 ≤ R₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀)
    (hap : ∀ N : ℝ, 0 ≤ N → ∃ R L : ℝ, 0 ≤ R ∧ 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol c f₀ T E → ∀ t ∈ Icc 0 T,
        (∀ x v, transportSol f₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
        ∀ z z', |transportSol f₀ E t z - transportSol f₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ, IsC1VlasovPoissonSolution c f₀ F ∧ HasLocallyBoundedSupport F :=
  exists_global_of_apriori_of_fieldC1Lip c fieldC1Lip hd hR₀ hM₀ hL₀ hap

/-- **Conditional helper for the frozen E1 statement**: the frozen conclusion of
`glassey_thm_4_1_1_plasma` verbatim, conditional ONLY on the per-horizon a priori bounds `hap`
(`hF1` discharged by the analytic lane). Does NOT prove the frozen theorem. -/
theorem glassey_thm_4_1_1_plasma_of_apriori
    (F₀ : Phase → ℝ) (h0 : ∀ z, 0 ≤ F₀ z) (h1 : ContDiff ℝ 1 F₀) (hc : HasCompactSupport F₀)
    (hap : ∀ N : ℝ, 0 ≤ N → ∃ R L : ℝ, 0 ≤ R ∧ 0 ≤ L ∧
      ∀ T ∈ Icc 0 N, ∀ E, IsFieldSol (1 / (4 * Real.pi)) F₀ T E → ∀ t ∈ Icc 0 T,
        (∀ x v, transportSol F₀ E t (phase x v) ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R) ∧
        ∀ z z', |transportSol F₀ E t z - transportSol F₀ E t z'| ≤ L * ‖z - z'‖) :
    ∃ F : ℝ → Phase → ℝ,
      (IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ F ∧ HasLocallyBoundedSupport F) ∧
      ∀ G : ℝ → Phase → ℝ,
        IsC1VlasovPoissonSolution (1 / (4 * Real.pi)) F₀ G → HasLocallyBoundedSupport G →
          ∀ t, 0 ≤ t → G t = F t :=
  glassey_thm_4_1_1_plasma_of_apriori_of_fieldC1Lip fieldC1Lip F₀ h0 h1 hc hap

end TerminalFieldCoulomb.Glassey
