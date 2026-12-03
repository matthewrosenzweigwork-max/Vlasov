import Mathlib
import TerminalFieldCoulomb.Prescribed.PresBackwardCont
import TerminalFieldCoulomb.Prescribed.PresFlowC3

/-!
# `pres_backward_equation`, `C³` regularity of `u = P_{s,t} φ` (A57 item 3; the corresponding source passage, the corresponding source passage)

For a space field `E` that is `C³` in space (`‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂`, `‖D³E‖ ≤ B₃`, e.g. a spatial
mollification, see `spaceMollify_C3`) and a test `φ ∈ C³` with `|φ| ≤ A₀`, `‖D^kφ‖ ≤ A_k`
(e.g. the registered smooth test, `norm_iteratedFDeriv_testH_le`), the transition function
`u(s, ·) = P_{s,t} φ` has phase derivatives of orders one to three, with `u, Du, D²u, D³u` jointly
continuous in `(s, z)` on `[t - T, t] × ℝ⁶` and bounded uniformly in `s` and in the Brownian motion
(`pres_backward_C3`; differentiation under the expectation as in `pres_backward_C2`, pathwise
derivatives from `presFlow_joint_C3`).  `contDiff_three_of_hasFDerivAt` turns the output into
`ContDiff ℝ 3 (u s)`.  The third derivative of `φ ∘ Ψ` is `(Dthetasym ∘ Y') `, where
`thetaSym (Dφ(Ψ), D²φ(Ψ), J, K) = Dφ(Ψ) K + D²φ(Ψ)(J ·, J ·)` is a `C¹` symbol whose derivative is
bounded by compactness.
-/


set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal ENNReal
open TerminalFieldCoulomb.Glassey

universe u

/-- Domain of the third-derivative symbol `thetaSym`. -/
abbrev ThetaDom : Type :=
  (Phase →L[ℝ] ℝ) × (Phase →L[ℝ] (Phase →L[ℝ] ℝ)) × (Phase →L[ℝ] Phase) ×
    (Phase →L[ℝ] (Phase →L[ℝ] Phase))

set_option maxSynthPendingDepth 4 in
theorem properSpace_thetaDom : ProperSpace ThetaDom :=
  haveI : ProperSpace (Phase →L[ℝ] ℝ) := inferInstance
  haveI : ProperSpace (Phase →L[ℝ] (Phase →L[ℝ] ℝ)) := inferInstance
  haveI : ProperSpace (Phase →L[ℝ] Phase) := inferInstance
  haveI : ProperSpace (Phase →L[ℝ] (Phase →L[ℝ] Phase)) := inferInstance
  inferInstance

/-- `(a, b, J, K) ↦ a ∘ K + (J-flip) (b ∘ J)`: the second derivative of `φ ∘ Ψ` in terms of those
of `Ψ`. -/
noncomputable def thetaSym : ThetaDom → (Phase →L[ℝ] (Phase →L[ℝ] ℝ)) :=
  fun y => (ContinuousLinearMap.compL ℝ Phase Phase ℝ y.1).comp y.2.2.2 +
    ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).flip y.2.2.1).comp (y.2.1.comp y.2.2.1)

set_option maxSynthPendingDepth 4 in
theorem contDiff_thetaSym : ContDiff ℝ 1 thetaSym := by
  have t1 : ContDiff ℝ 1 fun y : ThetaDom =>
      (ContinuousLinearMap.compL ℝ Phase Phase ℝ y.1).comp y.2.2.2 :=
    ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).contDiff.comp contDiff_fst).clm_comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have t2 : ContDiff ℝ 1 fun y : ThetaDom =>
      ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).flip y.2.2.1).comp (y.2.1.comp y.2.2.1) :=
    ((ContinuousLinearMap.compL ℝ Phase Phase ℝ).flip.contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).clm_comp
      ((contDiff_fst.comp contDiff_snd).clm_comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  exact t1.add t2

/-- The inner map `(Ψ, J, K) ↦ (Dφ(Ψ), D²φ(Ψ), J, K)`. -/
noncomputable def thetaPhi (φ : Phase → ℝ) (Ψ : Phase) (J : Phase →L[ℝ] Phase)
    (K : Phase →L[ℝ] (Phase →L[ℝ] Phase)) : ThetaDom :=
  (fderiv ℝ φ Ψ, fderiv ℝ (fderiv ℝ φ) Ψ, J, K)

/-- Its derivative along the path: `(D²φ(Ψ) J, D³φ(Ψ) J, K, L)`. -/
noncomputable def thetaPhiDeriv (φ : Phase → ℝ) (Ψ : Phase) (J : Phase →L[ℝ] Phase)
    (K : Phase →L[ℝ] (Phase →L[ℝ] Phase))
    (L : Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] Phase))) : Phase →L[ℝ] ThetaDom :=
  ((fderiv ℝ (fderiv ℝ φ) Ψ).comp J).prod
    (((fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) Ψ).comp J).prod (K.prod L))

set_option maxSynthPendingDepth 4 in
theorem hasFDerivAt_thetaPath {φ : Phase → ℝ} (hφ : ContDiff ℝ 3 φ) {Ψf : Phase → Phase}
    {Jf : Phase → Phase →L[ℝ] Phase} {Kf : Phase → Phase →L[ℝ] (Phase →L[ℝ] Phase)}
    {J : Phase →L[ℝ] Phase} {K : Phase →L[ℝ] (Phase →L[ℝ] Phase)}
    {L : Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] Phase))} {z : Phase}
    (hΨ : HasFDerivAt Ψf J z) (hJ : HasFDerivAt Jf K z) (hK : HasFDerivAt Kf L z) :
    HasFDerivAt (fun z => thetaSym (thetaPhi φ (Ψf z) (Jf z) (Kf z)))
      ((fderiv ℝ thetaSym (thetaPhi φ (Ψf z) (Jf z) (Kf z))).comp (thetaPhiDeriv φ (Ψf z) J K L))
      z := by
  have hφ1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hφ1.fderiv_right (by norm_num)
  have h1 : HasFDerivAt (fun z => fderiv ℝ φ (Ψf z))
      ((fderiv ℝ (fderiv ℝ φ) (Ψf z)).comp J) z :=
    ((hφ1.differentiable (by norm_num)) (Ψf z)).hasFDerivAt.comp z hΨ
  have h2 : HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ φ) (Ψf z))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (Ψf z)).comp J) z :=
    ((hφ2.differentiable one_ne_zero) (Ψf z)).hasFDerivAt.comp z hΨ
  have hΦ : HasFDerivAt (fun z => thetaPhi φ (Ψf z) (Jf z) (Kf z))
      (thetaPhiDeriv φ (Ψf z) J K L) z := h1.prodMk (h2.prodMk (hJ.prodMk hK))
  exact (((contDiff_thetaSym.differentiable one_ne_zero) _).hasFDerivAt).comp z hΦ

set_option maxSynthPendingDepth 4 in
theorem contDiff_three_of_hasFDerivAt {u : Phase → ℝ} {Du : Phase → Phase →L[ℝ] ℝ}
    {D2u : Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ)}
    {D3u : Phase → Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] ℝ))}
    (h1 : ∀ z, HasFDerivAt u (Du z) z) (h2 : ∀ z, HasFDerivAt Du (D2u z) z)
    (h3 : ∀ z, HasFDerivAt D2u (D3u z) z) (hc : Continuous D3u) : ContDiff ℝ 3 u := by
  refine (contDiff_succ_iff_hasFDerivAt (n := 2)).2 ⟨Du, ?_, h1⟩
  refine (contDiff_succ_iff_hasFDerivAt (n := 1)).2 ⟨D2u, ?_, h2⟩
  exact (contDiff_succ_iff_hasFDerivAt (n := 0)).2 ⟨D3u, contDiff_zero.2 hc, h3⟩

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **`pres_backward_equation`, `C³` regularity** (the corresponding source passage, the corresponding source passage): for a field `E` that is `C³` in space
(`‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂`, `‖D³E‖ ≤ B₃`) and a test `φ ∈ C³` with `|φ| ≤ A₀`, `‖Dφ‖ ≤ A₁`,
`‖D²φ‖ ≤ A₂`, `‖D³φ‖ ≤ A₃`, the transition function `u(s, ·) = P_{s,t} φ` has phase derivatives
of orders one to three; `u`, `Du`, `D²u`, `D³u` are jointly continuous in `(s, z)` on
`[t - T, t] × ℝ⁶` and bounded with constants depending only on `B, B₂, B₃, T, A₁, A₂, A₃` (uniform
in the Brownian motion and `ν`). -/
theorem pres_backward_C3 {B B₂ B₃ T A₀ A₁ A₂ A₃ : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ C₃ : ℝ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Bm : ℝ≥0 → Ω → Space), IsBrownian3 P Bm → ∀ ν : ℝ,
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        {D3E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space))},
        IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, HasFDerivAt (D2E r) (D3E r x) x) → Continuous (uncurry D3E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) → (∀ r x, ‖D3E r x‖ ≤ B₃) →
      ∀ φ : Phase → ℝ, ContDiff ℝ 3 φ → (∀ z, |φ z| ≤ A₀) → (∀ z, ‖fderiv ℝ φ z‖ ≤ A₁) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂) →
        (∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z‖ ≤ A₃) → ∀ t : ℝ,
      ∃ (Du : ℝ → Phase → Phase →L[ℝ] ℝ) (D2u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ))
        (D3u : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] ℝ))),
        Continuous (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t φ p.2) ∧
        ContinuousOn (uncurry Du) (Icc (t - T) t ×ˢ univ) ∧
        ContinuousOn (uncurry D2u) (Icc (t - T) t ×ˢ univ) ∧
        ContinuousOn (uncurry D3u) (Icc (t - T) t ×ˢ univ) ∧
        ∀ s ∈ Icc (t - T) t, ∀ z,
          HasFDerivAt (presTransition P Bm ν E s t φ) (Du s z) z ∧
          HasFDerivAt (Du s) (D2u s z) z ∧ HasFDerivAt (D2u s) (D3u s z) z ∧
          |presTransition P Bm ν E s t φ z| ≤ A₀ ∧ ‖Du s z‖ ≤ C₁ ∧ ‖D2u s z‖ ≤ C₂ ∧
          ‖D3u s z‖ ≤ C₃ := by
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hflow⟩ :=
    presFlow_joint_C3 (B := B) (B₂ := B₂) (B₃ := B₃) (T := T) hB
  set A₁' := max A₁ 0 with hA₁'
  set A₂' := max A₂ 0 with hA₂'
  set A₃' := max A₃ 0 with hA₃'
  set Rb : ℝ := max (max A₁' A₂') (max K₁ K₂) with hRb
  have hDΘ : Continuous (fderiv ℝ thetaSym) := contDiff_thetaSym.continuous_fderiv one_ne_zero
  have := properSpace_thetaDom
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ThetaDom) Rb).exists_bound_of_continuousOn
    hDΘ.continuousOn
  set M' := max M 0 with hM'
  set Cb : ℝ := max (max (A₂' * K₁) (A₃' * K₁)) (max K₂ K₃) with hCb
  refine ⟨A₁' * K₁, A₂' * K₁ * K₁ + A₁' * K₂, M' * Cb, ?_⟩
  intro Ω _ P _ Bm hBm ν E DE D2E D3E hE hD2 hD2c hD3 hD3c hDE hD2E hD3E φ hφ hφ0 hφ1 hφ2 hφ3 t
  have hA₁ : ∀ z, ‖fderiv ℝ φ z‖ ≤ A₁' := fun z => (hφ1 z).trans (le_max_left _ _)
  have hA₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ A₂' := fun z => (hφ2 z).trans (le_max_left _ _)
  have hA₃ : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) z‖ ≤ A₃' := fun z =>
    (hφ3 z).trans (le_max_left _ _)
  have hA₁0 : 0 ≤ A₁' := le_max_right _ _
  have hA₂0 : 0 ≤ A₂' := le_max_right _ _
  have hA₃0 : 0 ≤ A₃' := le_max_right _ _
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1c : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφ1d : Differentiable ℝ (fderiv ℝ φ) := hφ1c.differentiable (by norm_num)
  have hφ2c : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := hφ1c.fderiv_right (by norm_num)
  have hφ1cc : Continuous (fderiv ℝ φ) := hφ1c.continuous
  have hφ2cc : Continuous (fderiv ℝ (fderiv ℝ φ)) := hφ2c.continuous
  have hφ3cc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ φ))) :=
    hφ2c.continuous_fderiv one_ne_zero
  obtain ⟨gp, hgp, hgpe⟩ := exists_measurable_path (P := P) hBm.1 hBm.ae_continuous ν
  have hpath := fun ω => hflow hE hD2 hD2c hD3 hD3c hDE hD2E hD3E (gp ω).continuous t
  choose J K L hJc hKc hLc hJKL using hpath
  set S := Icc (t - T) t ×ˢ (univ : Set Phase)
  set Ψ : Ω → ℝ → Phase → Phase := fun ω s z => presFlow E (gp ω) s z t with hΨ
  have hΨc : ∀ ω, Continuous fun p : ℝ × Phase => Ψ ω p.1 p.2 := fun ω =>
    continuous_presFlow_joint hE.toIsLipSpaceField (gp ω).continuous t
  set H : Ω → ℝ → Phase → ℝ := fun ω s z => φ (Ψ ω s z) with hH
  set G : Ω → ℝ → Phase → Phase →L[ℝ] ℝ := fun ω s z =>
    (fderiv ℝ φ (Ψ ω s z)).comp (J ω s z) with hG
  set G2 : Ω → ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] ℝ) := fun ω s z =>
    thetaSym (thetaPhi φ (Ψ ω s z) (J ω s z) (K ω s z)) with hG2
  set G3 : Ω → ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] ℝ)) := fun ω s z =>
    (fderiv ℝ thetaSym (thetaPhi φ (Ψ ω s z) (J ω s z) (K ω s z))).comp
      (thetaPhiDeriv φ (Ψ ω s z) (J ω s z) (K ω s z) (L ω s z)) with hG3
  have hmem : ∀ s ∈ Icc (t - T) t, s ≤ t ∧ t - s ≤ T := fun s hs => ⟨hs.2, by linarith [hs.1]⟩
  have hHd : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, HasFDerivAt (H ω s) (G ω s z) z := by
    intro ω s hs z
    exact (hφd _).hasFDerivAt.comp z (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).1
  have hGd : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, HasFDerivAt (G ω s) (G2 ω s z) z := by
    intro ω s hs z
    have h1 : HasFDerivAt (fun z => fderiv ℝ φ (Ψ ω s z))
        ((fderiv ℝ (fderiv ℝ φ) (Ψ ω s z)).comp (J ω s z)) z :=
      (hφ1d _).hasFDerivAt.comp z (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).1
    exact h1.clm_comp (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).2.2.1
  have hG2d : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, HasFDerivAt (G2 ω s) (G3 ω s z) z := by
    intro ω s hs z
    obtain ⟨hf1, -, hf2, -, hf3, -⟩ := hJKL ω s (hmem s hs).1 (hmem s hs).2 z
    exact hasFDerivAt_thetaPath hφ hf1 hf2 hf3
  have hGb : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, ‖G ω s z‖ ≤ A₁' * K₁ := fun ω s hs z =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hA₁ _) (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).2.1 (norm_nonneg _) hA₁0)
  have hG2b : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z,
      ‖G2 ω s z‖ ≤ A₂' * K₁ * K₁ + A₁' * K₂ := fun ω s hs z =>
    norm_secondDeriv_le (hA₁ _) (hA₂ _) (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).2.1
      (hJKL ω s (hmem s hs).1 (hmem s hs).2 z).2.2.2.1
  have hG3b : ∀ ω, ∀ s ∈ Icc (t - T) t, ∀ z, ‖G3 ω s z‖ ≤ M' * Cb := by
    intro ω s hs z
    obtain ⟨-, hnJ, -, hnK, -, hnL⟩ := hJKL ω s (hmem s hs).1 (hmem s hs).2 z
    have hΦ : thetaPhi φ (Ψ ω s z) (J ω s z) (K ω s z) ∈ closedBall (0 : ThetaDom) Rb := by
      rw [mem_closedBall_zero_iff]
      refine norm_prod_le_iff.2 ⟨(hA₁ _).trans ?_, norm_prod_le_iff.2 ⟨(hA₂ _).trans ?_,
        norm_prod_le_iff.2 ⟨hnJ.trans ?_, hnK.trans ?_⟩⟩⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hΦ' : ‖thetaPhiDeriv φ (Ψ ω s z) (J ω s z) (K ω s z) (L ω s z)‖ ≤ Cb := by
      refine norm_prod_clm_le ?_ (norm_prod_clm_le ?_ (norm_prod_clm_le (hnK.trans ?_)
        (hnL.trans ?_)))
      · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hA₂ _) hnJ (norm_nonneg _) hA₂0)).trans ?_
        exact (le_max_left _ _).trans (le_max_left _ _)
      · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hA₃ _) hnJ (norm_nonneg _) hA₃0)).trans ?_
        exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hCb0 : 0 ≤ Cb := (mul_nonneg hA₂0 hK₁).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact mul_le_mul ((hM _ hΦ).trans (le_max_left _ _)) hΦ' (norm_nonneg _) (le_max_right _ _)
  -- continuity of the integrands in `(s, z)`
  have hGc : ∀ ω, Continuous fun p : ℝ × Phase => G ω p.1 p.2 := fun ω =>
    (hφ1cc.comp (hΨc ω)).clm_comp (hJc ω)
  have hYvc : ∀ ω, Continuous fun p : ℝ × Phase =>
      thetaPhi φ (Ψ ω p.1 p.2) (J ω p.1 p.2) (K ω p.1 p.2) := fun ω =>
    (hφ1cc.comp (hΨc ω)).prodMk ((hφ2cc.comp (hΨc ω)).prodMk ((hJc ω).prodMk (hKc ω)))
  have hG2c : ∀ ω, Continuous fun p : ℝ × Phase => G2 ω p.1 p.2 := fun ω =>
    contDiff_thetaSym.continuous.comp (hYvc ω)
  have hG3c : ∀ ω, Continuous fun p : ℝ × Phase => G3 ω p.1 p.2 := by
    intro ω
    have hYd : Continuous fun p : ℝ × Phase =>
        thetaPhiDeriv φ (Ψ ω p.1 p.2) (J ω p.1 p.2) (K ω p.1 p.2) (L ω p.1 p.2) := by
      refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (((hφ2cc.comp (hΨc ω)).clm_comp (hJc ω)).prodMk
          ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
            (((hφ3cc.comp (hΨc ω)).clm_comp (hJc ω)).prodMk
              ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hKc ω).prodMk (hLc ω))))))
    exact (hDΘ.comp (hYvc ω)).clm_comp hYd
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
  have hG3m : ∀ s ∈ Icc (t - T) t, ∀ z, Measurable fun ω => G3 ω s z := by
    intro s hs z
    have := measurable_fderiv_of_param (fun z => hG2m s hs z)
      (fun ω z => (hG2d ω s hs z).differentiableAt) z
    have e : (fun ω => G3 ω s z) = fun ω => fderiv ℝ (G2 ω s) z :=
      funext fun ω => (hG2d ω s hs z).fderiv.symm
    rw [e]; exact this
  -- the transition function as an integral over the continuous modification
  have hu : ∀ s, presTransition P Bm ν E s t φ = fun z => ∫ ω, H ω s z ∂P := by
    intro s; funext z
    refine integral_congr_ae ?_
    filter_upwards [hgpe] with ω hω
    simp only [hH, hΨ, hω]
  refine ⟨fun s z => ∫ ω, G ω s z ∂P, fun s z => ∫ ω, G2 ω s z ∂P,
    fun s z => ∫ ω, G3 ω s z ∂P, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × Phase => presTransition P Bm ν E p.1 t φ p.2) =
        fun p => ∫ ω, H ω p.1 p.2 ∂P := funext fun p => by rw [hu]
    rw [e]
    refine continuous_of_dominated (bound := fun _ => A₀)
      (fun p => (hHm p.1 p.2).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφ0 _)
      (integrable_const _) (Eventually.of_forall fun ω => ?_)
    exact hφ.continuous.comp (hΨc ω)
  · refine continuousOn_of_dominated (bound := fun _ => A₁' * K₁)
      (fun p hp => (hGm p.1 hp.1 p.2).aestronglyMeasurable)
      (fun p hp => Eventually.of_forall fun ω => hGb ω p.1 hp.1 p.2)
      (integrable_const _) (Eventually.of_forall fun ω => (hGc ω).continuousOn)
  · refine continuousOn_of_dominated (bound := fun _ => A₂' * K₁ * K₁ + A₁' * K₂)
      (fun p hp => (hG2m p.1 hp.1 p.2).aestronglyMeasurable)
      (fun p hp => Eventually.of_forall fun ω => hG2b ω p.1 hp.1 p.2)
      (integrable_const _) (Eventually.of_forall fun ω => (hG2c ω).continuousOn)
  · refine continuousOn_of_dominated (bound := fun _ => M' * Cb)
      (fun p hp => (hG3m p.1 hp.1 p.2).aestronglyMeasurable)
      (fun p hp => Eventually.of_forall fun ω => hG3b ω p.1 hp.1 p.2)
      (integrable_const _) (Eventually.of_forall fun ω => (hG3c ω).continuousOn)
  intro s hs z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => A₁' * K₁) univ_mem
      (Eventually.of_forall fun z => (hHm s z).aestronglyMeasurable)
      (Integrable.of_bound (hHm s z).aestronglyMeasurable A₀ (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hφ0 _))
      (hGm s hs z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hGb ω s hs z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hHd ω s hs z)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => A₂' * K₁ * K₁ + A₁' * K₂) univ_mem
      (Eventually.of_forall fun z => (hGm s hs z).aestronglyMeasurable)
      (Integrable.of_bound (hGm s hs z).aestronglyMeasurable _
        (Eventually.of_forall fun ω => hGb ω s hs z))
      (hG2m s hs z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hG2b ω s hs z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hGd ω s hs z)
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
      (bound := fun _ => M' * Cb) univ_mem
      (Eventually.of_forall fun z => (hG2m s hs z).aestronglyMeasurable)
      (Integrable.of_bound (hG2m s hs z).aestronglyMeasurable _
        (Eventually.of_forall fun ω => hG2b ω s hs z))
      (hG3m s hs z).aestronglyMeasurable (Eventually.of_forall fun ω z _ => hG3b ω s hs z)
      (integrable_const _) (Eventually.of_forall fun ω z _ => hG2d ω s hs z)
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
  · refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun ω => hG3b ω s hs z)).trans ?_
    simp

end TerminalFieldCoulomb.Prescribed
