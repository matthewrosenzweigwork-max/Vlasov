import Mathlib
import TerminalFieldCoulomb.Prescribed.PresBackwardC2
import TerminalFieldCoulomb.Prescribed.PresFlowJoint

/-!
# `pres_backward_equation`, part (i): joint continuity of the phase derivatives (the corresponding source passage)

For a field `E` that is `C²` in space with `‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂` (the mollified field `E_j`
at fixed `j`, see `spaceMollify_isC2`) and a test `φ ∈ C²` with `|φ| ≤ A₀`, `‖Dφ‖ ≤ A₁`,
`‖D²φ‖ ≤ A₂`, the transition function `u(s, z) = P_{s,t} φ (z)` has phase derivatives `Du`,
`D²u` such that `u`, `Du`, `D²u` are jointly continuous in `(s, z)` on `[t - T, t] × ℝ⁶`, with
the bounds of the reviewed `pres_backward_C2` (constants depending only on
`B, B₂, T, A₁, A₂`; uniform in the Brownian motion and `ν`). In particular `u(s, ·)` is `C²`.

Route: the pathwise first and second derivatives `J`, `K` of the flow are jointly continuous
(`presFlow_joint`, via `continuous_jac` of the augmented system), so the derivative integrands
`Dφ(Ψ) J` and `Dφ(Ψ) K + D²φ(Ψ)(J ·, J ·)` are jointly continuous for every path, bounded by
constants; dominated convergence (`continuousOn_of_dominated`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

universe u

set_option maxHeartbeats 1000000 in
/-- **`pres_backward_equation`, part (i)**: `u = P_{s,t} φ` is `C²` in the phase variable with
`u`, `Du`, `D²u` jointly continuous in `(s, z)` for `t - T ≤ s ≤ t`, and bounded. -/
theorem pres_backward_cont {B B₂ T A₀ A₁ A₂ : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}, IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) →
      ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) → ∀ t : ℝ,
      ∃ (Du : ℝ → Phase → Phase →L[ℝ] ℝ) (D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)),
        Continuous (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t φ p.2) ∧
        ContinuousOn (uncurry Du) (Icc (t - T) t ×ˢ univ) ∧
        ContinuousOn (uncurry D2u) (Icc (t - T) t ×ˢ univ) ∧
        ∀ s ∈ Icc (t - T) t, ∀ z,
          HasFDerivAt (presTransition P Bm ν E s t φ) (Du s z) z ∧
          HasFDerivAt (Du s) (D2u s z) z ∧
          |presTransition P Bm ν E s t φ z| ≤ A₀ ∧ ‖Du s z‖ ≤ C₁ ∧ ‖D2u s z‖ ≤ C₂ := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hflow⟩ := presFlow_joint (B := B) (B₂ := B₂) (T := T) hB
  refine ⟨max A₁ 0 * K₁, max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂, ?_⟩
  intro Ω _ P _ Bm hBm ν E DE D2E hE hD2 hD2c hDE hD2E φ hφ hφ0 hφ1 hφ2 t
  have hA₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ max A₁ 0 := fun z => (hφ1 z).trans (le_max_left _ _)
  have hA₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ max A₂ 0 := fun z =>
    (hφ2 z).trans (le_max_left _ _)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1c : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ1d : Differentiable ℝ (fderiv ℝ φ) := hφ1c.differentiable (by norm_num)
  have hφ1cc : Continuous (fderiv ℝ φ) := hφ1c.continuous
  have hφ2cc : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ1c.continuous_fderiv (by norm_num)
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hpath := fun ω => hflow hE hD2 hD2c hDE hD2E (gp ω).continuous t
  choose J K hJc hKc hJK using hpath
  set S := Icc (t - T) t ×ˢ (univ : Set Phase)
  set Ψ : Ω → ℝ → Phase → Phase := fun ω s z => presFlow E (gp ω) s z t with hΨ
  have hΨc : ∀ ω, Continuous fun p : ℝ × Phase => Ψ ω p.1 p.2 := fun ω =>
    continuous_presFlow_joint hE.toIsLipSpaceField (gp ω).continuous t
  set H : Ω → ℝ → Phase → ℝ := fun ω s z => φ (Ψ ω s z) with hH
  set G : Ω → ℝ → Phase → Phase →L[ℝ] ℝ := fun ω s z =>
    (fderiv ℝ φ (Ψ ω s z)).comp (J ω s z) with hG
  set G2 : Ω → ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ) := fun ω s z =>
    (ContinuousLinearMap.compL ℝ Phase Phase ℝ (fderiv ℝ φ (Ψ ω s z))).comp (K ω s z) +
      ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).flip (J ω s z)).comp
        ((fderiv ℝ (fderiv ℝ φ) (Ψ ω s z)).comp (J ω s z)) with hG2
  have hmem : ∀ s ∈ Icc (t - T) t, s ≤ t ∧ t - s ≤ T := fun s hs => ⟨hs.2, by linarith [hs.1]⟩
  have hHd : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, HasFDerivAt (H ω s) (G ω s z) z := by
    intro ω s hs z
    exact (hφd _).hasFDerivAt.comp z (hJK ω s (hmem s hs).1 (hmem s hs).2 z).1
  have hGd : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, HasFDerivAt (G ω s) (G2 ω s z) z := by
    intro ω s hs z
    have h1 : HasFDerivAt (fun z => fderiv ℝ φ (Ψ ω s z))
        ((fderiv ℝ (fderiv ℝ φ) (Ψ ω s z)).comp (J ω s z)) z :=
      (hφ1d _).hasFDerivAt.comp z (hJK ω s (hmem s hs).1 (hmem s hs).2 z).1
    exact h1.clm_comp (hJK ω s (hmem s hs).1 (hmem s hs).2 z).2.2.1
  have hGb : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, ‖G ω s z‖ ≤ max A₁ 0 * K₁ := fun ω s hs z =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hA₁ _) (hJK ω s (hmem s hs).1 (hmem s hs).2 z).2.1 (norm_nonneg _)
        (le_max_right _ _))
  have hG2b : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z,
      ‖G2 ω s z‖ ≤ max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂ := fun ω s hs z =>
    norm_secondDeriv_le (hA₁ _) (hA₂ _) (hJK ω s (hmem s hs).1 (hmem s hs).2 z).2.1
      (hJK ω s (hmem s hs).1 (hmem s hs).2 z).2.2.2
  -- continuity of the integrands in `(s, z)`
  have hGc : ∀ ω, Continuous fun p : ℝ × Phase => G ω p.1 p.2 := fun ω =>
    (hφ1cc.comp (hΨc ω)).clm_comp (hJc ω)
  have hG2c : ∀ ω, Continuous fun p : ℝ × Phase => G2 ω p.1 p.2 := by
    intro ω
    have ha := hφ1cc.comp (hΨc ω)
    have hA := hφ2cc.comp (hΨc ω)
    exact (((ContinuousLinearMap.compL ℝ Phase Phase ℝ).continuous.comp ha).clm_comp
      (hKc ω)).add ((((ContinuousLinearMap.compL ℝ Phase Phase ℝ).flip).continuous.comp
        (hJc ω)).clm_comp (hA.clm_comp (hJc ω)))
  -- measurability in `ω`
  have hHm : ∀ s z, Measurable fun ω => H ω s z := fun s z =>
    (hφ.continuous.comp (continuous_presFlow_path hE.toIsLipSpaceField s t z)).measurable.comp hgp
  have hGm : ∀ s ∈ Icc (t - T) t, ∀ z, Measurable fun ω => G ω s z := by
    intro s hs z
    have := measurable_fderiv_of_param (hHm s) (fun ω z => (hHd ω s hs z).differentiableAt) z
    have e : (fun ω => G ω s z) = fun ω => fderiv ℝ (H ω s) z :=
      funext fun ω => (hHd ω s hs z).fderiv.symm
    rw [e]; exact this
  have hG2m : ∀ s ∈ Icc (t - T) t, ∀ z, Measurable fun ω => G2 ω s z := by
    intro s hs z
    have := measurable_fderiv_of_param (fun z => hGm s hs z)
      (fun ω z => (hGd ω s hs z).differentiableAt) z
    have e : (fun ω => G2 ω s z) = fun ω => fderiv ℝ (G ω s) z :=
      funext fun ω => (hGd ω s hs z).fderiv.symm
    rw [e]; exact this
  -- the transition function as an integral over the continuous modification
  have hu : ∀ s, presTransition P Bm ν E s t φ = fun z => ∫ ω, H ω s z ∂P := by
    intro s; funext z
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hH, hΨ, hω]
  refine ⟨fun s z => ∫ ω, G ω s z ∂P, fun s z => ∫ ω, G2 ω s z ∂P, ?_, ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t φ p.2) =
        fun p => ∫ ω, H ω p.1 p.2 ∂P := funext fun p => by rw [hu]
    rw [e]
    refine continuous_of_dominated (bound := fun _ => A₀)
      (fun p => (hHm p.1 p.2).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφ0 _)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    exact hφ.continuous.comp (hΨc ω)
  · refine continuousOn_of_dominated (bound := fun _ => max A₁ 0 * K₁)
      (fun p hp => (hGm p.1 hp.1 p.2).aestronglyMeasurable)
      (fun p hp => Eventually.of_forall fun ω => hGb ω p.1 hp.1 p.2)
      (integrable_const _) (Eventually.of_forall fun ω => (hGc ω).continuousOn)
  · refine continuousOn_of_dominated (bound := fun _ => max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂)
      (fun p hp => (hG2m p.1 hp.1 p.2).aestronglyMeasurable)
      (fun p hp => Eventually.of_forall fun ω => hG2b ω p.1 hp.1 p.2)
      (integrable_const _) (Eventually.of_forall fun ω => (hG2c ω).continuousOn)
  intro s hs z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => max A₁ 0 * K₁) univ_mem
      (Eventually.of_forall fun z => (hHm s z).aestronglyMeasurable)
      (Integrable.of_bound (hHm s z).aestronglyMeasurable A₀ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hφ0 _))
      (hGm s hs z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hGb ω s hs z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hHd ω s hs z)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => max A₂ 0 * K₁ * K₁ + max A₁ 0 * K₂) univ_mem
      (Eventually.of_forall fun z => (hGm s hs z).aestronglyMeasurable)
      (Integrable.of_bound (hGm s hs z).aestronglyMeasurable _
        (Eventually.of_forall fun ω => hGb ω s hs z))
      (hG2m s hs z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hG2b ω s hs z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hGd ω s hs z)
  · rw [hu]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |H ω s z| ∂P ≤ ∫ _ω, A₀ ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω => hφ0 _)
      _ = A₀ := by simp
  · refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => hGb ω s hs z)).trans ?_
    simp
  · refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun ω => hG2b ω s hs z)).trans ?_
    simp

end TerminalFieldCoulomb.Prescribed
