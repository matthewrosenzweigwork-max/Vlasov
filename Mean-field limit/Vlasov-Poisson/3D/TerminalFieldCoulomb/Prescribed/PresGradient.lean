import Mathlib
import TerminalFieldCoulomb.Prescribed.PresBackwardC2
import TerminalFieldCoulomb.Prescribed.PresC2

/-!
# Differentiability of the transition function for a `C¹` field (the corresponding source passage)

`hasFDerivAt_presTransition`: for a field `E` that is `C¹` in space with `‖DE‖ ≤ B` (the prescribed
field `clampField 1 f T` itself, not only its mollifications) and a bounded `C¹` test `φ` with
bounded derivative, `z ↦ P_{s,t} φ (z)` is differentiable in the phase variable at every point.
(`pres_backward_C2` is the `C²` version for mollified fields.) The proof is the first half of
`pres_backward_C2`: pathwise differentiation of the flow (`IsC1Field.jac`, Grönwall bound
`IsC1Field.norm_jac_le`) and differentiation under the expectation.
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

universe u

theorem hasFDerivAt_presTransition {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Bm : ℝ≥0 → Ω → Space) (hBm : IsBrownian3 P Bm) (ν : ℝ)
    {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space} (hE : IsC1SpaceField E DE)
    {B : ℝ} (hB : 0 ≤ B) (hDE : ∀ r x, ‖DE r x‖ ≤ B) {φ : Phase → ℝ} (hφ : ContDiff ℝ 1 φ)
    {A₀ A₁ : ℝ} (hφ0 : ∀ z, |φ z| ≤ A₀) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) {s t : ℝ} (hst : s ≤ t)
    (z : Phase) :
    ∃ Du : Phase →L[ℝ] ℝ, HasFDerivAt (presTransition P Bm ν E s t φ) Du z := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (hφ1 0)
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hDF : ∀ r z, ‖charDeriv DE r z‖ ≤ 1 + B := norm_charDeriv_le hB hDE
  set H : Ω → Phase → ℝ := fun ω z => φ (presFlow E (gp ω) s z t) with hH
  have hJ : ∀ ω z', ∃ J : Phase →L[ℝ] Phase, HasFDerivAt (fun z => presFlow E (gp ω) s z t) J z' ∧
      ‖J‖ ≤ Real.exp ((1 + B) * (t - s)) := fun ω z' => by
    set hC := isC1Field_shiftField hE (gp ω).continuous s
    refine ⟨hC.jac s z' t, ?_, IsC1Field.norm_jac_le hC (by linarith) hDF hst z'⟩
    have e : (fun z => presFlow E (gp ω) s z t) =
        fun z => hC.lip.flow s z t + phase 0 ((gp ω) t - (gp ω) s) :=
      funext fun z => presFlow_eq hE.toIsLipSpaceField (gp ω).continuous s z t
    rw [e]
    exact (hC.hasFDerivAt_flow s z' t).add_const _
  choose J hJd hJb using hJ
  set G : Ω → Phase → Phase →L[ℝ] ℝ := fun ω z => (fderiv ℝ φ (presFlow E (gp ω) s z t)).comp
    (J ω z) with hG
  have hHd : ∀ ω z, HasFDerivAt (H ω) (G ω z) z := fun ω z =>
    (hφd _).hasFDerivAt.comp z (hJd ω z)
  have hGb : ∀ ω z, ‖G ω z‖ ≤ A₁ * Real.exp ((1 + B) * (t - s)) := fun ω z =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hφ1 _) (hJb ω z) (norm_nonneg (J ω z)) hA₁)
  have hHm : ∀ z, Measurable fun ω => H ω z := fun z =>
    (hφ.continuous.comp (continuous_presFlow_path hE.toIsLipSpaceField s t z)).measurable.comp hgp
  have hGm : ∀ z, Measurable fun ω => G ω z := fun z => by
    have := measurable_fderiv_of_param hHm (fun ω z => (hHd ω z).differentiableAt) z
    have e : (fun ω => G ω z) = fun ω => fderiv ℝ (H ω) z :=
      funext fun ω => (hHd ω z).fderiv.symm
    rw [e]; exact this
  have hu : presTransition P Bm ν E s t φ = fun z => ∫ ω, H ω z ∂P := by
    funext z
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hH, hω]
  refine ⟨∫ ω, G ω z ∂P, ?_⟩
  rw [hu]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
    (bound := fun _ => A₁ * Real.exp ((1 + B) * (t - s))) univ_mem
    (Eventually.of_forall fun z => (hHm z).aestronglyMeasurable)
    (Integrable.of_bound (hHm z).aestronglyMeasurable A₀ (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hφ0 _))
    (hGm z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hGb ω z)
    (integrable_const _) (Eventually.of_forall fun ω z _ => hHd ω z)

end TerminalFieldCoulomb.Prescribed
