import Mathlib
import TerminalFieldCoulomb.Glassey.Classical.FlowDeriv

/-!
# Second-order differentiability of a flow in its initial point (for `pres_backward_equation`)

For a `C¹` field `f` whose spatial derivative `Df` is itself differentiable (`D²f` jointly
continuous), with `‖Df‖ ≤ B₁` and `‖D²f‖ ≤ B₂`, the Jacobian `x ↦ J(t; t₀, x)` of the flow is
differentiable in the initial point, with derivative bounded by a constant depending only on
`B₁`, `B₂` and a bound `T` for `t - t₀ ≥ 0` (`hasFDerivAt_jac_of_C2`).

Route. The pair `(flow, Jacobian)` solves the augmented system
`x' = f(t, x)`, `J' = Df(t, x) ∘ J`, which is not globally Lipschitz in `J`. On `[t₀, t]` the
Jacobian obeys `‖J‖ ≤ exp(B₁ (t - t₀))`, so we replace `J` by the smooth cutoff
`θ(J) = χ(J) • J` (`χ` a smooth bump equal to `1` on that ball). The cut-off augmented field
`(x, J) ↦ (f(t, x), Df(t, x) ∘ θ(J))` is a `C¹` field with bounded derivative, hence (reviewed
`IsC1Field.hasFDerivAt_flow`) its flow is differentiable in the initial point; it agrees with
`(flow, Jacobian)` on `[t₀, t]` by uniqueness (`eq_flow_of_Icc`).
-/

namespace TerminalFieldCoulomb.Prescribed

open Set Filter Topology Metric Function
open scoped NNReal
open TerminalFieldCoulomb.Glassey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


/-! ### Grönwall bound for the Jacobian -/

theorem IsC1Field.norm_jac_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {g : ℝ → X → X} {Dg : ℝ → X → X →L[ℝ] X} (hg : IsC1Field g Dg) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ t p, ‖Dg t p‖ ≤ K) {t₀ t : ℝ} (ht : t₀ ≤ t) (p : X) :
    ‖hg.jac t₀ p t‖ ≤ Real.exp (K * (t - t₀)) := by
  have := norm_le_gronwallBound_Icc (γ := hg.jac t₀ p)
    (γ' := fun r => (Dg r (hg.lip.flow t₀ p r)).comp (hg.jac t₀ p r)) (δ := 1) (K := K)
    (ε := 0) (⟨le_rfl, ht⟩ : t₀ ∈ Icc t₀ t) (fun r _ => (hg.hasDerivAt_jac t₀ p r).hasDerivWithinAt)
    (by rw [hg.jac_self]; exact ContinuousLinearMap.norm_id_le)
    (fun r _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK _ _) (norm_nonneg _)))
    t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, one_mul, abs_of_nonneg (by linarith)] at this

/-! ### The smooth cutoff -/

/-- A smooth bump on `E →L[ℝ] E` equal to `1` on `closedBall 0 R` and `0` outside `ball 0 (R + 1)`. -/
noncomputable def cutBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : (E →L[ℝ] E)) :=
  ⟨R, R + 1, hR, by linarith⟩

/-- The cutoff `θ(J) = χ(J) • J`. -/
noncomputable def cutoff (R : ℝ) (hR : 0 < R) (J : (E →L[ℝ] E)) : (E →L[ℝ] E) := cutBump (E := E) R hR J • J

theorem cutoff_eq {R : ℝ} (hR : 0 < R) {J : (E →L[ℝ] E)} (hJ : ‖J‖ ≤ R) : cutoff R hR J = J := by
  rw [cutoff, (cutBump R hR).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hJ),
    one_smul]

theorem contDiff_cutoff {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (cutoff (E := E) R hR) :=
  (cutBump R hR).contDiff.smul contDiff_id

theorem norm_cutoff_le {R : ℝ} (hR : 0 < R) (J : (E →L[ℝ] E)) : ‖cutoff R hR J‖ ≤ R + 1 := by
  rw [cutoff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutBump R hR).nonneg]
  by_cases hJ : ‖J‖ < R + 1
  · exact (mul_le_mul (cutBump R hR).le_one hJ.le (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  · have : cutBump (E := E) R hR J = 0 := by
      rw [← notMem_support, (cutBump R hR).support_eq]
      rw [mem_ball_zero_iff]; exact hJ
    rw [this, zero_mul]; linarith

theorem exists_bound_fderiv_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ J, ‖fderiv ℝ (cutoff (E := E) R hR) J‖ ≤ C := by
  have hcs : HasCompactSupport (cutoff (E := E) R hR) :=
    (cutBump R hR).hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := ((contDiff_cutoff hR).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcs.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun J => (hC J).trans (le_max_left _ _)⟩

/-! ### The cut-off augmented field -/

/-- `(x, J) ↦ (f(t, x), Df(t, x) ∘ θ(J))`. -/
noncomputable def augField (f : ℝ → E → E) (Df : ℝ → E → (E →L[ℝ] E)) (θ : (E →L[ℝ] E) → (E →L[ℝ] E)) :
    ℝ → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
  fun t p => (f t p.1, (Df t p.1).comp (θ p.2))

/-- Its derivative. -/
noncomputable def augDeriv (Df : ℝ → E → (E →L[ℝ] E)) (D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)) (θ : (E →L[ℝ] E) → (E →L[ℝ] E)) :
    ℝ → E × (E →L[ℝ] E) → (E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)) :=
  fun t p => ((Df t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))).prod
    ((ContinuousLinearMap.compL ℝ E E E (Df t p.1)).comp
        ((fderiv ℝ θ p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) +
      ((ContinuousLinearMap.compL ℝ E E E).flip (θ p.2)).comp
        ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))))

variable {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)} {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)}

theorem hasFDerivAt_augField (hf : IsC1Field f Df) (hD2 : ∀ t x, HasFDerivAt (Df t) (D2f t x) x)
    {θ : (E →L[ℝ] E) → (E →L[ℝ] E)} (hθ : ContDiff ℝ 1 θ) (t : ℝ) (p : E × (E →L[ℝ] E)) :
    HasFDerivAt (augField f Df θ t) (augDeriv Df D2f θ t p) p := by
  have h1 : HasFDerivAt (fun p : E × (E →L[ℝ] E) => f t p.1)
      ((Df t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) p :=
    (hf.hasFDerivAt t p.1).comp p hasFDerivAt_fst
  have hc : HasFDerivAt (fun p : E × (E →L[ℝ] E) => Df t p.1)
      ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) p :=
    (hD2 t p.1).comp p hasFDerivAt_fst
  have hd : HasFDerivAt (fun p : E × (E →L[ℝ] E) => θ p.2)
      ((fderiv ℝ θ p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) p :=
    ((hθ.differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  exact h1.prodMk (hc.clm_comp hd)

theorem norm_augDeriv_le {θ : (E →L[ℝ] E) → (E →L[ℝ] E)} {B₁ B₂ Cθ Rθ : ℝ} (hB₁ : 0 ≤ B₁)
    (hDf : ∀ t x, ‖Df t x‖ ≤ B₁) (hD2f : ∀ t x, ‖D2f t x‖ ≤ B₂)
    (hθ : ∀ J, ‖θ J‖ ≤ Rθ) (hDθ : ∀ J, ‖fderiv ℝ θ J‖ ≤ Cθ) (hCθ : 0 ≤ Cθ) (hRθ : 0 ≤ Rθ)
    (t : ℝ) (p : E × (E →L[ℝ] E)) :
    ‖augDeriv Df D2f θ t p‖ ≤ B₁ + (B₁ * Cθ + Rθ * B₂) := by
  have hfst : ‖ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hsnd : ‖ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_snd_le _ _ _
  have hB₂ : 0 ≤ B₂ := (norm_nonneg (D2f 0 0)).trans (hD2f 0 0)
  rw [augDeriv, ContinuousLinearMap.opNorm_prod]
  refine (norm_prod_le_iff.2 ⟨?_, ?_⟩).trans (le_refl _)
  · calc ‖(Df t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))‖ ≤ ‖Df t p.1‖ * 1 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))
      _ ≤ B₁ + (B₁ * Cθ + Rθ * B₂) := by
          have := hDf t p.1; nlinarith [mul_nonneg hB₁ hCθ, mul_nonneg hRθ hB₂]
  · refine (norm_add_le _ _).trans ?_
    have e1 : ‖(ContinuousLinearMap.compL ℝ E E E (Df t p.1)).comp
        ((fderiv ℝ θ p.2).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)))‖ ≤ B₁ * Cθ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _) hB₁
      · exact ((ContinuousLinearMap.compL ℝ E E E).le_opNorm _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le _ _ _ _)).trans
            (hDf t p.1))
      · calc ‖fderiv ℝ θ p.2‖ * ‖ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)‖ ≤ Cθ * 1 :=
            mul_le_mul (hDθ _) hsnd (norm_nonneg (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))) hCθ
          _ = Cθ := mul_one _
    have e2 : ‖((ContinuousLinearMap.compL ℝ E E E).flip (θ p.2)).comp
        ((D2f t p.1).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)))‖ ≤ Rθ * B₂ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _) hRθ
      · refine ((ContinuousLinearMap.compL ℝ E E E).flip.le_opNorm _).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hθ _)
        rw [ContinuousLinearMap.opNorm_flip]; exact ContinuousLinearMap.norm_compL_le _ _ _ _
      · calc ‖D2f t p.1‖ * ‖ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)‖ ≤ B₂ * 1 :=
            mul_le_mul (hD2f _ _) hfst (norm_nonneg (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E))) hB₂
          _ = B₂ := mul_one _
    have : 0 ≤ B₁ := hB₁
    linarith

theorem isC1Field_augField (hf : IsC1Field f Df) (hD2 : ∀ t x, HasFDerivAt (Df t) (D2f t x) x)
    (hD2c : Continuous (uncurry D2f)) {θ : (E →L[ℝ] E) → (E →L[ℝ] E)} (hθ : ContDiff ℝ 1 θ) {B₁ B₂ Cθ Rθ : ℝ}
    (hB₁ : 0 ≤ B₁) (hDf : ∀ t x, ‖Df t x‖ ≤ B₁) (hD2f : ∀ t x, ‖D2f t x‖ ≤ B₂)
    (hθb : ∀ J, ‖θ J‖ ≤ Rθ) (hDθ : ∀ J, ‖fderiv ℝ θ J‖ ≤ Cθ) (hCθ : 0 ≤ Cθ) (hRθ : 0 ≤ Rθ) :
    IsC1Field (augField f Df θ) (augDeriv Df D2f θ) := by
  have hDfc : Continuous (uncurry Df) := hf.continuous_deriv
  have hθc : Continuous θ := hθ.continuous
  have hDθc : Continuous (fderiv ℝ θ) := hθ.continuous_fderiv one_ne_zero
  refine ⟨⟨?_, fun T => ⟨(B₁ + (B₁ * Cθ + Rθ * B₂)).toNNReal, fun t _ => ?_⟩⟩,
    hasFDerivAt_augField hf hD2 hθ, ?_⟩
  · show Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => (f q.1 q.2.1, (Df q.1 q.2.1).comp (θ q.2.2))
    refine (hf.lip.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ?_
    exact (hDfc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_comp
      (hθc.comp (continuous_snd.comp continuous_snd))
  · refine lipschitzWith_of_nnnorm_fderiv_le (fun p => (hasFDerivAt_augField hf hD2 hθ t p).differentiableAt)
      fun p => ?_
    rw [(hasFDerivAt_augField hf hD2 hθ t p).fderiv, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal _ ((norm_nonneg (augDeriv Df D2f θ 0 0)).trans
        (norm_augDeriv_le hB₁ hDf hD2f hθb hDθ hCθ hRθ 0 0))]
    exact norm_augDeriv_le hB₁ hDf hD2f hθb hDθ hCθ hRθ t p
  · show Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => augDeriv Df D2f θ q.1 q.2
    simp only [augDeriv]
    have hA : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => Df q.1 q.2.1 :=
      hDfc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hB : Continuous fun q : ℝ × (E × (E →L[ℝ] E)) => D2f q.1 q.2.1 :=
      hD2c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((hA.clm_comp continuous_const).prodMk ?_)
    refine (((ContinuousLinearMap.compL ℝ E E E).continuous.comp hA).clm_comp
      ((hDθc.comp (continuous_snd.comp continuous_snd)).clm_comp continuous_const)).add ?_
    exact (((ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp
      (hθc.comp (continuous_snd.comp continuous_snd))).clm_comp (hB.clm_comp continuous_const))

/-! ### The second derivative of the flow -/

/-- **Differentiability of the Jacobian in the initial point**, with a bound depending only on
`B₁`, `B₂` and `T ≥ t - t₀ ≥ 0`. -/
theorem hasFDerivAt_jac_of_C2 {B₁ B₂ T : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → E → E} {Df : ℝ → E → (E →L[ℝ] E)} {D2f : ℝ → E → E →L[ℝ] (E →L[ℝ] E)}
      (hf : IsC1Field f Df), (∀ t x, HasFDerivAt (Df t) (D2f t x) x) →
      Continuous (uncurry D2f) → (∀ t x, ‖Df t x‖ ≤ B₁) → (∀ t x, ‖D2f t x‖ ≤ B₂) →
      ∀ t₀ t : ℝ, t₀ ≤ t → t - t₀ ≤ T → ∀ x₀ : E,
        ∃ K : E →L[ℝ] (E →L[ℝ] E), HasFDerivAt (fun x => hf.jac t₀ x t) K x₀ ∧ ‖K‖ ≤ C := by
  set R := Real.exp (B₁ * T) with hRdef
  have hR : 0 < R := Real.exp_pos _
  obtain ⟨Cθ, hCθ, hDθ⟩ := exists_bound_fderiv_cutoff (E := E) hR
  set Ka := B₁ + (B₁ * Cθ + (R + 1) * max B₂ 0)
  have hKa : 0 ≤ Ka := by positivity
  refine ⟨Real.exp (Ka * T), (Real.exp_pos _).le, ?_⟩
  intro f Df D2f hf hD2 hD2c hDf hD2f t₀ t ht htT x₀
  have hD2f' : ∀ t x, ‖D2f t x‖ ≤ max B₂ 0 := fun t x => (hD2f t x).trans (le_max_left _ _)
  set θ := cutoff (E := E) R hR
  have hg := isC1Field_augField hf hD2 hD2c (contDiff_cutoff hR) hB₁ hDf hD2f'
    (norm_cutoff_le hR) hDθ hCθ (by positivity : (0 : ℝ) ≤ R + 1)
  -- agreement with (flow, Jacobian) on `[t₀, t]`
  have hagree : ∀ x : E, ∀ r ∈ Icc t₀ t,
      (hf.lip.flow t₀ x r, hf.jac t₀ x r) = hg.lip.flow t₀ (x, ContinuousLinearMap.id ℝ E) r := by
    intro x
    refine hg.lip.eq_flow_of_Icc (⟨le_rfl, ht⟩ : t₀ ∈ Icc t₀ t) (fun r hr => ?_) (by
      rw [hf.lip.flow_self, hf.jac_self])
    have hd := (hf.lip.hasDerivAt_flow t₀ x r).prodMk (hf.hasDerivAt_jac t₀ x r)
    refine (hd.hasDerivWithinAt).congr_deriv ?_
    have hJ : ‖hf.jac t₀ x r‖ ≤ R := by
      refine (IsC1Field.norm_jac_le hf hB₁ hDf hr.1 x).trans (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hB₁
    show _ = (f r (hf.lip.flow t₀ x r), (Df r (hf.lip.flow t₀ x r)).comp (θ (hf.jac t₀ x r)))
    rw [show θ (hf.jac t₀ x r) = hf.jac t₀ x r from cutoff_eq hR hJ]
  set Jg := hg.jac t₀ (x₀, ContinuousLinearMap.id ℝ E) t
  refine ⟨(ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).comp (Jg.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E))), ?_, ?_⟩
  · have h1 := (hg.hasFDerivAt_flow t₀ (x₀, ContinuousLinearMap.id ℝ E) t).comp x₀
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ (ContinuousLinearMap.id ℝ E))
    have h2 := (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp x₀ h1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have := congrArg Prod.snd (hagree x t ⟨ht, le_rfl⟩)
    simp only [comp_apply, ContinuousLinearMap.coe_snd'] at this ⊢
    exact this
  · have hJg := IsC1Field.norm_jac_le hg hKa
      (norm_augDeriv_le hB₁ hDf hD2f' (norm_cutoff_le hR) hDθ hCθ (by positivity)) ht
      (x₀, ContinuousLinearMap.id ℝ E)
    calc ‖(ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).comp (Jg.comp (ContinuousLinearMap.inl ℝ E (E →L[ℝ] E)))‖
        ≤ 1 * (‖Jg‖ * 1) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.norm_snd_le _ _ _)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)))
            (norm_nonneg _) zero_le_one)
      _ ≤ Real.exp (Ka * T) := by
          rw [one_mul, mul_one]
          exact hJg.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hKa))

end TerminalFieldCoulomb.Prescribed
