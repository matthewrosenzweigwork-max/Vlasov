import Mathlib
import TerminalFieldCoulomb.Prescribed.PresFlowJoint

/-!
# Third variation of the prescribed flow (A57 item 2; manuscript the corresponding source passage, the corresponding source passage)

For a space field `E` that is `C³` in space (`DE, D²E, D³E` with `D³E` jointly continuous) and
`‖DE‖ ≤ B`, `‖D²E‖ ≤ B₂`, `‖D³E‖ ≤ B₃`, the flow map `z ↦ presFlow E w s z t` has derivatives of
orders one to three in the initial point, jointly continuous in `(s, z)`, with bounds `C₁, C₂, C₃`
depending only on `B, B₂, B₃, T` and uniform in the continuous noise path `w`
(`presFlow_joint_C3`).

Route: the Jacobian `J` of the flow is the `Jacobian`-component of the flow of the cut-off
augmented field `g = (f, Df ∘ θ)` (reviewed `isC1Field_augField`); `D²flow` is read off from
`Dg_flow`, and `D³flow` from the second derivative of the `g`-flow, given by the reviewed
`exists_jac_deriv_continuous` applied to `g` (field `Dg = augDeriv`, whose derivative `augDeriv2`
is built from `D²f, D³f, θ, θ', θ''` by the `C¹` symbol `augPsi` and bounded by compactness)
(`exists_jac_deriv2_continuous`).
-/

set_option linter.unusedSectionVars false

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem contDiff_two_cutoff {R : ℝ} (hR : 0 < R) : ContDiff ℝ 2 (cutoff (E := E) R hR) :=
  (cutBump R hR).contDiff.smul contDiff_id

set_option maxSynthPendingDepth 4 in
theorem exists_bound_fderiv_fderiv_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ J, ‖fderiv ℝ (fderiv ℝ (cutoff (E := E) R hR)) J‖ ≤ C := by
  have hcs : HasCompactSupport (cutoff (E := E) R hR) :=
    (cutBump R hR).hasCompactSupport.smul_right
  have h1 : ContDiff ℝ 1 (fderiv ℝ (cutoff (E := E) R hR)) :=
    (contDiff_two_cutoff hR).fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (h1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    ((hcs.fderiv ℝ).fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun J => (hC J).trans (le_max_left _ _)⟩

/-- The "symbol" of the derivative of the cut-off augmented field. -/
noncomputable def augPsi (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) × ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) →
      (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)) :=
  fun y => (y.1.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))).prod
    ((ContinuousLinearMap.compL ℝ E E E y.1).comp
        (y.2.2.2.comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) +
      ((ContinuousLinearMap.compL ℝ E E E).flip y.2.2.1).comp
        (y.2.1.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))))

set_option maxSynthPendingDepth 4 in
theorem contDiff_augPsi : ContDiff ℝ 1 (augPsi E) := by
  have h1 : ContDiff ℝ 1 fun y : (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) ×
      ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) =>
      y.1.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)) :=
    contDiff_fst.clm_comp contDiff_const
  have h2 : ContDiff ℝ 1 fun y : (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) ×
      ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) =>
      (ContinuousLinearMap.compL ℝ E E E y.1).comp
        (y.2.2.2.comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) :=
    ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp contDiff_fst).clm_comp
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).clm_comp contDiff_const)
  have h3 : ContDiff ℝ 1 fun y : (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) ×
      ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) =>
      ((ContinuousLinearMap.compL ℝ E E E).flip y.2.2.1).comp
        (y.2.1.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) :=
    (((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).clm_comp
      ((contDiff_fst.comp contDiff_snd).clm_comp contDiff_const)
  exact (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp (h1.prodMk (h2.add h3))



variable {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)} {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)}
  {D3f : ℝ → E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))}

/-- The inner map `p ↦ (Df p₁, D²f p₁, θ p₂, θ' p₂)`. -/
noncomputable def augPhi (Df : ℝ → E → (E →L[ℝ] E)) (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E))
    (θ : (E →L[ℝ] E) → (E →L[ℝ] E)) (t : ℝ) (p : E × (E →L[ℝ] E)) :
    (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) × ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
  (Df t p.1, D2f t p.1, θ p.2, fderiv ℝ θ p.2)

/-- The derivative of `augPhi` in `p`. -/
noncomputable def augPhiDeriv (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E))
    (D3f : ℝ → E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))) (θ : (E →L[ℝ] E) → (E →L[ℝ] E))
    (t : ℝ) (p : E × (E →L[ℝ] E)) : (E × (E →L[ℝ] E)) →L[ℝ]
      ((E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) × (E →L[ℝ] E) × ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))) :=
  ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))).prod
    (((D3f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))).prod
      (((fderiv ℝ θ p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))).prod
        ((fderiv ℝ (fderiv ℝ θ) p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)))))

/-- The second derivative of the cut-off augmented field. -/
noncomputable def augDeriv2 (Df : ℝ → E → (E →L[ℝ] E)) (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E))
    (D3f : ℝ → E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))) (θ : (E →L[ℝ] E) → (E →L[ℝ] E))
    (t : ℝ) (p : E × (E →L[ℝ] E)) :
    (E × (E →L[ℝ] E)) →L[ℝ] ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E))) :=
  (fderiv ℝ (augPsi E) (augPhi Df D2f θ t p)).comp (augPhiDeriv D2f D3f θ t p)

theorem augDeriv_eq_augPsi (Df : ℝ → E → (E →L[ℝ] E)) (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E))
    (θ : (E →L[ℝ] E) → (E →L[ℝ] E)) :
    augDeriv Df D2f θ = fun t p => augPsi E (augPhi Df D2f θ t p) := rfl

set_option maxSynthPendingDepth 4 in
theorem hasFDerivAt_augDeriv (hD2 : ∀ t x, HasFDerivAt (Df t) (D2f t x) x)
    (hD3 : ∀ t x, HasFDerivAt (D2f t) (D3f t x) x) {θ : (E →L[ℝ] E) → (E →L[ℝ] E)}
    (hθ : ContDiff ℝ 2 θ) (t : ℝ) (p : E × (E →L[ℝ] E)) :
    HasFDerivAt (augDeriv Df D2f θ t) (augDeriv2 Df D2f D3f θ t p) p := by
  have hθ1 : ContDiff ℝ 1 (fderiv ℝ θ) := hθ.fderiv_right (by norm_num)
  have h1 : HasFDerivAt (fun p : E × (E →L[ℝ] E) => Df t p.1)
      ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) p :=
    (hD2 t p.1).comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : E × (E →L[ℝ] E) => D2f t p.1)
      ((D3f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) p :=
    (hD3 t p.1).comp p hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : E × (E →L[ℝ] E) => θ p.2)
      ((fderiv ℝ θ p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) p :=
    ((hθ.differentiable (by norm_num)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h4 : HasFDerivAt (fun p : E × (E →L[ℝ] E) => fderiv ℝ θ p.2)
      ((fderiv ℝ (fderiv ℝ θ) p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) p :=
    ((hθ1.differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have hΦ : HasFDerivAt (augPhi Df D2f θ t) (augPhiDeriv D2f D3f θ t p) p :=
    h1.prodMk (h2.prodMk (h3.prodMk h4))
  rw [augDeriv_eq_augPsi]
  exact (((contDiff_augPsi (E := E)).differentiable one_ne_zero) _).hasFDerivAt.comp p hΦ

set_option maxSynthPendingDepth 4 in
theorem continuous_augDeriv2 (hDfc : Continuous (uncurry Df)) (hD2c : Continuous (uncurry D2f))
    (hD3c : Continuous (uncurry D3f)) {θ : (E →L[ℝ] E) → (E →L[ℝ] E)} (hθ : ContDiff ℝ 2 θ) :
    Continuous (uncurry (augDeriv2 Df D2f D3f θ)) := by
  have hθ1 : ContDiff ℝ 1 (fderiv ℝ θ) := hθ.fderiv_right (by norm_num)
  have hθ0 : Continuous θ := hθ.continuous
  have hθ'c : Continuous (fderiv ℝ θ) := hθ1.continuous
  have hθ''c : Continuous (fderiv ℝ (fderiv ℝ θ)) := hθ1.continuous_fderiv one_ne_zero
  have c1 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => Df q.1 q.2.1 :=
    hDfc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have c2 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => D2f q.1 q.2.1 :=
    hD2c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have c3 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => D3f q.1 q.2.1 :=
    hD3c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have s1 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => θ q.2.2 :=
    hθ0.comp (continuous_snd.comp continuous_snd)
  have s2 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => fderiv ℝ θ q.2.2 :=
    hθ'c.comp (continuous_snd.comp continuous_snd)
  have s3 : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => fderiv ℝ (fderiv ℝ θ) q.2.2 :=
    hθ''c.comp (continuous_snd.comp continuous_snd)
  have hΦc : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => augPhi Df D2f θ q.1 q.2 :=
    c1.prodMk (c2.prodMk (s1.prodMk s2))
  have hΦ'c : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => augPhiDeriv D2f D3f θ q.1 q.2 := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((c2.clm_comp continuous_const).prodMk
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((c3.clm_comp continuous_const).prodMk
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((s2.clm_comp continuous_const).prodMk
          (s3.clm_comp continuous_const))))))
  have hDΨ : Continuous (fderiv ℝ (augPsi E)) :=
    (contDiff_augPsi (E := E)).continuous_fderiv one_ne_zero
  exact (hDΨ.comp hΦc).clm_comp hΦ'c


theorem norm_prod_clm_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X →L[ℝ] Y} {g : X →L[ℝ] Z} {c : ℝ} (hf : ‖f‖ ≤ c) (hg : ‖g‖ ≤ c) : ‖f.prod g‖ ≤ c := by
  rw [ContinuousLinearMap.opNorm_prod]; exact norm_prod_le_iff.2 ⟨hf, hg⟩

theorem norm_comp_fst_le' {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Z) {c : ℝ} (h : ‖A‖ ≤ c) : ‖A.comp (ContinuousLinearMap.fst ℝ X Y)‖ ≤ c :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans h)

theorem norm_comp_snd_le' {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Y →L[ℝ] Z) {c : ℝ} (h : ‖A‖ ≤ c) : ‖A.comp (ContinuousLinearMap.snd ℝ X Y)‖ ≤ c :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)).trans h)

set_option maxSynthPendingDepth 4 in
/-- `A ↦ π₂ ∘ A ∘ ι₁` from the augmented Jacobian to the Jacobian-derivative component. -/
noncomputable def jacRestrict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E))) →L[ℝ] (E →L[ℝ] (E →L[ℝ] E)) :=
  (ContinuousLinearMap.compL ℝ E (E × (E →L[ℝ] E)) (E →L[ℝ] E)
      (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))).comp
    ((ContinuousLinearMap.compL ℝ E (E × (E →L[ℝ] E)) (E × (E →L[ℝ] E))).flip
      (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)))

set_option maxSynthPendingDepth 4 in
theorem jacRestrict_apply (A : (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E))) :
    jacRestrict E A = (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).comp
      (A.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E))) := rfl

set_option maxSynthPendingDepth 4 in
theorem norm_jacRestrict_le : ‖jacRestrict E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [jacRestrict_apply, one_mul]
    calc _ ≤ 1 * (‖A‖ * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.norm_snd_le _ _ _)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)))
            (norm_nonneg _) zero_le_one)
      _ = ‖A‖ := by ring

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Third variation of a flow**: derivatives `K = D²Φ` and `L = D³Φ` (jointly continuous, uniformly
bounded) of the flow of a field with `Df, D²f, D³f` bounded and continuous. -/
theorem exists_jac_deriv2_continuous {B₁ B₂ B₃ T : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)}
      {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)} {D3f : ℝ → E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))}
      (hf : IsC1Field f Df),
      (∀ t x, HasFDerivAt (Df t) (D2f t x) x) → Continuous (uncurry D2f) →
      (∀ t x, HasFDerivAt (D2f t) (D3f t x) x) → Continuous (uncurry D3f) →
      (∀ t x, ‖Df t x‖ ≤ B₁) → (∀ t x, ‖D2f t x‖ ≤ B₂) → (∀ t x, ‖D3f t x‖ ≤ B₃) →
      ∃ (K : ℝ → E → ℝ → E →L[ℝ] (E →L[ℝ] E))
        (L : ℝ → E → ℝ → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] E))),
        Continuous (fun p : ℝ × E × ℝ => K p.1 p.2.1 p.2.2) ∧
        Continuous (fun p : ℝ × E × ℝ => L p.1 p.2.1 p.2.2) ∧
        ∀ t₀ t : ℝ, t₀ ≤ t → t - t₀ ≤ T → ∀ x₀ : E,
          HasFDerivAt (fun x => hf.jac t₀ x t) (K t₀ x₀ t) x₀ ∧ ‖K t₀ x₀ t‖ ≤ C₂ ∧
          HasFDerivAt (fun x => K t₀ x t) (L t₀ x₀ t) x₀ ∧ ‖L t₀ x₀ t‖ ≤ C₃ := by
  set R := Real.exp (B₁ * T) with hRdef
  have hR : 0 < R := Real.exp_pos _
  obtain ⟨Cθ, hCθ, hDθ⟩ := exists_bound_fderiv_cutoff (E := E) hR
  obtain ⟨Cθ2, hCθ2, hDθ2⟩ := exists_bound_fderiv_fderiv_cutoff (E := E) hR
  set B₂' := max B₂ 0 with hB₂'
  set B₃' := max B₃ 0 with hB₃'
  set Ka := B₁ + (B₁ * Cθ + (R + 1) * B₂') with hKadef
  have hKa : 0 ≤ Ka := by positivity
  set Rb : ℝ := max (max B₁ B₂') (max (R + 1) Cθ) with hRb
  have hDΨ : Continuous (fderiv ℝ (augPsi E)) :=
    (contDiff_augPsi (E := E)).continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) ×
    (E →L[ℝ] E) × ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))) Rb).exists_bound_of_continuousOn
    hDΨ.continuousOn
  set M' := max M 0 with hM'
  set Cb : ℝ := max (max B₂' B₃') (max Cθ Cθ2) with hCb
  have hCb0 : 0 ≤ Cb := hCθ.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Cg, hCg0, hg2⟩ := exists_jac_deriv_continuous (E := E × (E →L[ℝ] E)) (B₁ := Ka)
    (B₂ := M' * Cb) (T := T) hKa
  refine ⟨Real.exp (Ka * T), Cg, (Real.exp_pos _).le, hCg0, ?_⟩
  intro f Df D2f D3f hf hD2 hD2c hD3 hD3c hDf hD2f hD3f
  have hD2f' : ∀ t x, ‖D2f t x‖ ≤ B₂' := fun t x => (hD2f t x).trans (le_max_left _ _)
  have hD3f' : ∀ t x, ‖D3f t x‖ ≤ B₃' := fun t x => (hD3f t x).trans (le_max_left _ _)
  set θ := cutoff (E := E) R hR with hθdef
  have hθ2 : ContDiff ℝ 2 θ := contDiff_two_cutoff hR
  have hg := isC1Field_augField hf hD2 hD2c (contDiff_cutoff hR) hB₁ hDf hD2f'
    (norm_cutoff_le hR) hDθ hCθ (by positivity : (0 : ℝ) ≤ R + 1)
  have hDg : ∀ t p, ‖augDeriv Df D2f θ t p‖ ≤ Ka := fun t p =>
    norm_augDeriv_le hB₁ hDf hD2f' (norm_cutoff_le hR) hDθ hCθ (by positivity) t p
  have hD2g := hasFDerivAt_augDeriv (D3f := D3f) hD2 hD3 hθ2
  have hD2gc := continuous_augDeriv2 hf.continuous_deriv hD2c hD3c hθ2
  have hD2gb : ∀ t p, ‖augDeriv2 Df D2f D3f θ t p‖ ≤ M' * Cb := by
    intro t p
    have hΦ : augPhi Df D2f θ t p ∈ closedBall (0 : (E →L[ℝ] E) × (E →L[ℝ] (E →L[ℝ] E)) ×
        (E →L[ℝ] E) × ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))) Rb := by
      rw [mem_closedBall_zero_iff]
      refine norm_prod_le_iff.2 ⟨(hDf t p.1).trans ?_, norm_prod_le_iff.2 ⟨(hD2f' t p.1).trans ?_,
        norm_prod_le_iff.2 ⟨(norm_cutoff_le hR _).trans ?_, (hDθ _).trans ?_⟩⟩⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hΦ' : ‖augPhiDeriv D2f D3f θ t p‖ ≤ Cb := by
      refine norm_prod_clm_le (norm_comp_fst_le' _ ((hD2f' t p.1).trans ?_))
        (norm_prod_clm_le (norm_comp_fst_le' _ ((hD3f' t p.1).trans ?_))
          (norm_prod_clm_le (norm_comp_snd_le' _ ((hDθ _).trans ?_))
            (norm_comp_snd_le' _ ((hDθ2 _).trans ?_))))
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((hM _ hΦ).trans (le_max_left _ _)) hΦ' (norm_nonneg _) (le_max_right _ _)
  obtain ⟨Kg, hKgc, hKg⟩ := hg2 hg hD2g hD2gc hDg hD2gb
  have hagree : ∀ x : E, ∀ t₀ t : ℝ, t₀ ≤ t → t - t₀ ≤ T → ∀ r ∈ Icc t₀ t,
      (hf.lip.flow t₀ x r, hf.jac t₀ x r) = hg.lip.flow t₀ (x, ContinuousLinearMap.id ℝ E) r := by
    intro x t₀ t ht htT
    refine hg.lip.eq_flow_of_Icc (⟨le_rfl, ht⟩ : t₀ ∈ Icc t₀ t) (fun r hr => ?_) (by
      rw [hf.lip.flow_self, hf.jac_self])
    have hd := (hf.lip.hasDerivAt_flow t₀ x r).prodMk (hf.hasDerivAt_jac t₀ x r)
    refine (hd.hasDerivWithinAt).congr_deriv ?_
    have hJ : ‖hf.jac t₀ x r‖ ≤ R := by
      refine (IsC1Field.norm_jac_le hf hB₁ hDf hr.1 x).trans (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hr.2, htT]) hB₁
    show _ = (f r (hf.lip.flow t₀ x r), (Df r (hf.lip.flow t₀ x r)).comp (θ (hf.jac t₀ x r)))
    rw [show θ (hf.jac t₀ x r) = hf.jac t₀ x r from cutoff_eq hR hJ]
  set I := ContinuousLinearMap.id ℝ E with hI
  have hjacc : Continuous fun p : ℝ × E × ℝ => hg.jac p.1 (p.2.1, I) p.2.2 :=
    hg.continuous_jac.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const |>.prodMk
        (continuous_snd.comp continuous_snd)))
  refine ⟨fun t₀ x t => jacRestrict E (hg.jac t₀ (x, I) t),
    fun t₀ x t => (jacRestrict E).comp ((Kg t₀ (x, I) t).comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E))),
    (jacRestrict E).continuous.comp hjacc, ?_, ?_⟩
  · have hKc : Continuous fun p : ℝ × E × ℝ => Kg p.1 (p.2.1, I) p.2.2 :=
      hKgc.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const |>.prodMk
          (continuous_snd.comp continuous_snd)))
    exact continuous_const.clm_comp (hKc.clm_comp continuous_const)
  intro t₀ t ht htT x₀
  have hinl := hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ I
  have h1 := (hg.hasFDerivAt_flow t₀ (x₀, I) t).comp x₀ hinl
  have h2 := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp x₀ h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have := congrArg Prod.snd (hagree x t₀ t ht htT t ⟨ht, le_rfl⟩)
    simp only [comp_apply, ContinuousLinearMap.coe_snd'] at this ⊢
    exact this
  · have hJg := IsC1Field.norm_jac_le hg hKa hDg ht (x₀, I)
    show ‖jacRestrict E (hg.jac t₀ (x₀, I) t)‖ ≤ _
    rw [jacRestrict_apply]
    calc _ ≤ 1 * (‖hg.jac t₀ (x₀, I) t‖ * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.norm_snd_le _ _ _)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)))
            (norm_nonneg _) zero_le_one)
      _ ≤ Real.exp (Ka * T) := by
          rw [one_mul, mul_one]
          exact hJg.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hKa))
  · have h3 := (jacRestrict E).hasFDerivAt.comp x₀
      ((hKg t₀ t ht htT (x₀, I)).1.comp x₀ hinl)
    exact h3
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ 1 * (Cg * 1) := mul_le_mul norm_jacRestrict_le
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (hKg t₀ t ht htT (x₀, I)).2 (ContinuousLinearMap.norm_inl_le_one _ _ _)
            (norm_nonneg _) hCg0)) (norm_nonneg _) zero_le_one
      _ = Cg := by ring

end Generic

section Prescribed

set_option maxSynthPendingDepth 4 in
/-- `A ↦ liftVel ∘ A ∘ posL` on second-derivative tensors. -/
noncomputable def liftVel2 :
    (Space →L[ℝ] (Space →L[ℝ] Space)) →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] Phase)) :=
  (ContinuousLinearMap.compL ℝ Phase (Space →L[ℝ] Space) (Phase →L[ℝ] Phase) liftVel).comp
    ((ContinuousLinearMap.compL ℝ Phase Space (Space →L[ℝ] Space)).flip posL)

set_option maxSynthPendingDepth 4 in
theorem liftVel2_apply (A : Space →L[ℝ] (Space →L[ℝ] Space)) :
    liftVel2 A = liftVel.comp (A.comp posL) := rfl

set_option maxSynthPendingDepth 4 in
theorem norm_liftVel2_le : ‖liftVel2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [liftVel2_apply, one_mul]
    calc ‖liftVel.comp (A.comp posL)‖ ≤ ‖liftVel‖ * (‖A‖ * ‖posL‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖A‖ * 1) := by
          gcongr
          · exact norm_liftVel_le
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
              rw [one_mul]; exact norm_pos_le w
      _ = ‖A‖ := by ring

set_option maxSynthPendingDepth 4 in
/-- The third spatial derivative of the characteristic field. -/
noncomputable def charDeriv3 (D3E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space))) :
    ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] Phase)) :=
  fun r z => liftVel2.comp ((D3E r z.pos).comp posL)

variable {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
  {D3E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space))}

set_option maxSynthPendingDepth 4 in
theorem hasFDerivAt_charDeriv2 (hD3 : ∀ r x, HasFDerivAt (D2E r) (D3E r x) x) (r : ℝ)
    (z : Phase) : HasFDerivAt (charDeriv2 D2E r) (charDeriv3 D3E r z) z :=
  by
  have e : charDeriv2 D2E r = fun z => liftVel2 (D2E r z.pos) := rfl
  rw [e]
  exact liftVel2.hasFDerivAt.comp z ((hD3 r z.pos).comp z posL.hasFDerivAt)

set_option maxSynthPendingDepth 4 in
theorem norm_charDeriv3_le {B₃ : ℝ} (hD3E : ∀ r x, ‖D3E r x‖ ≤ B₃) (r : ℝ) (z : Phase) :
    ‖charDeriv3 D3E r z‖ ≤ B₃ := by
  have hB₃ : 0 ≤ B₃ := (norm_nonneg (D3E r z.pos)).trans (hD3E r z.pos)
  calc ‖charDeriv3 D3E r z‖ ≤ ‖liftVel2‖ * (‖D3E r z.pos‖ * ‖posL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (B₃ * 1) := by
        gcongr
        · exact norm_liftVel2_le
        · exact hD3E _ _
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
            rw [one_mul]; exact norm_pos_le w
    _ = B₃ := by ring

set_option maxSynthPendingDepth 4 in
theorem continuous_charDeriv3 (hD3c : Continuous (uncurry D3E)) :
    Continuous (uncurry (charDeriv3 D3E)) := by
  show Continuous fun q : ℝ × Phase => liftVel2.comp ((D3E q.1 q.2.pos).comp posL)
  have h : Continuous fun q : ℝ × Phase => D3E q.1 q.2.pos :=
    hD3c.comp (continuous_fst.prodMk (continuous_pos.comp continuous_snd))
  exact continuous_const.clm_comp (h.clm_comp continuous_const)

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1600000 in
/-- **Joint `C³` regularity of the prescribed flow** (pathwise; uniform in the noise path):
derivatives of order one to three in the initial point, jointly continuous in `(s, z)`, bounded by
constants depending only on `B, B₂, B₃, T`. -/
theorem presFlow_joint_C3 {B B₂ B₃ T : ℝ} (hB : 0 ≤ B) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {E : ℝ → Space → Space} {DE : ℝ → Space → Space →L[ℝ] Space}
        {D2E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] Space)}
        {D3E : ℝ → Space → Space →L[ℝ] (Space →L[ℝ] (Space →L[ℝ] Space))},
        IsC1SpaceField E DE →
        (∀ r x, HasFDerivAt (DE r) (D2E r x) x) → Continuous (uncurry D2E) →
        (∀ r x, HasFDerivAt (D2E r) (D3E r x) x) → Continuous (uncurry D3E) →
        (∀ r x, ‖DE r x‖ ≤ B) → (∀ r x, ‖D2E r x‖ ≤ B₂) → (∀ r x, ‖D3E r x‖ ≤ B₃) →
        ∀ {w : ℝ → Space}, Continuous w → ∀ t : ℝ,
        ∃ (J : ℝ → Phase → Phase →L[ℝ] Phase) (K : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] Phase))
          (L : ℝ → Phase → Phase →L[ℝ] (Phase →L[ℝ] (Phase →L[ℝ] Phase))),
          Continuous (uncurry J) ∧ Continuous (uncurry K) ∧ Continuous (uncurry L) ∧
          ∀ s : ℝ, s ≤ t → t - s ≤ T → ∀ z,
            HasFDerivAt (fun z => presFlow E w s z t) (J s z) z ∧ ‖J s z‖ ≤ C₁ ∧
            HasFDerivAt (J s) (K s z) z ∧ ‖K s z‖ ≤ C₂ ∧
            HasFDerivAt (K s) (L s z) z ∧ ‖L s z‖ ≤ C₃ := by
  obtain ⟨C₂, C₃, hC₂, hC₃, h3⟩ := exists_jac_deriv2_continuous (E := Phase) (B₁ := 1 + B)
    (B₂ := B₂) (B₃ := B₃) (T := T) (by linarith)
  refine ⟨Real.exp ((1 + B) * T), C₂, C₃, (Real.exp_pos _).le, hC₂, hC₃, ?_⟩
  intro E DE D2E D3E hE hD2 hD2c hD3 hD3c hDE hD2E hD3E w hw t
  set hC := isC1Field_shiftField hE hw 0
  have hDF : ∀ r z, ‖charDeriv DE r z‖ ≤ 1 + B := norm_charDeriv_le hB hDE
  obtain ⟨K₀, L₀, hK₀c, hL₀c, hKL⟩ := h3 hC (hasFDerivAt_charDeriv hD2)
    (continuous_charDeriv2 hD2c) (hasFDerivAt_charDeriv2 hD3) (continuous_charDeriv3 hD3c) hDF
    (norm_charDeriv2_le hD2E) (norm_charDeriv3_le hD3E)
  set c : ℝ → Phase := fun s => phase 0 (w s - w 0) with hc
  have hcc : Continuous c := phaseL.continuous.comp (continuous_const.prodMk
    (hw.sub continuous_const))
  have hsh : Continuous fun p : ℝ × Phase => (p.1, p.2 - c p.1, t) :=
    continuous_fst.prodMk ((continuous_snd.sub (hcc.comp continuous_fst)).prodMk continuous_const)
  refine ⟨fun s z => hC.jac s (z - c s) t, fun s z => K₀ s (z - c s) t,
    fun s z => L₀ s (z - c s) t, hC.continuous_jac.comp hsh, hK₀c.comp hsh, hL₀c.comp hsh, ?_⟩
  intro s hst htT z
  have hsub : ∀ z, HasFDerivAt (fun z : Phase => z - c s) (ContinuousLinearMap.id ℝ Phase) z :=
    fun z => (hasFDerivAt_id z).sub_const _
  obtain ⟨hK1, hK2, hL1, hL2⟩ := hKL s t hst htT (z - c s)
  refine ⟨?_, ?_, ?_, hK2, ?_, hL2⟩
  · have e : (fun z => presFlow E w s z t) = fun z => hC.lip.flow s (z - c s) t +
        phase 0 (w t - w 0) := funext fun z => presFlow_eq_ref hE.toIsLipSpaceField hw s z t
    rw [e]
    have := (hC.hasFDerivAt_flow s (z - c s) t).comp z (hsub z)
    rw [ContinuousLinearMap.comp_id] at this
    exact this.add_const _
  · exact (IsC1Field.norm_jac_le hC (by linarith) hDF hst _).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by linarith)))
  · have := hK1.comp z (hsub z)
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  · have := hL1.comp z (hsub z)
    rw [ContinuousLinearMap.comp_id] at this
    exact this

end Prescribed

end TerminalFieldCoulomb.Prescribed
