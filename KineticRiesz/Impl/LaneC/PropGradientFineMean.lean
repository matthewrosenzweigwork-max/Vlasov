module

public import KineticRiesz.Impl.LaneC.PropGradientFineEnv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# prop:gradient G7d (author E, reviewer C): the unshifted vector term

Source l.2632-2639: `∫ f_u ℓ_u dv = ∫ ∇_v f_u dv = 0`, hence `‖ρ^0_{f_u ℓ_u[b]}‖₁ ≤ ∫ f_u |ℓ_u[b] - ℓ_u| ≤ C b^{3/2}` by
eq:scoretail. Lean form, paired with a field depending on the position only (`Ψ(y) = Ψ₀(y.1)`):
`∫ ⟪f_u ℓ_u, Ψ₀(x)⟫ = 0` (`fine_grad_mean_zero`: `f ℓ = ∇_v f` (`Glaeser.smul_velScore`), `⟪∇_v f, c⟫ = Df (0,c)`, Fubini,
and for a.e. `x` the integration by parts `∫ ∂_c f(x,·) = 0` with `f(x,·)`, `Df(x,·)` integrable), and
`|∫ ⟪f_u ℓ_u[b], Ψ₀(x)⟫| ≤ M C b^{3/2}` (`fine_vector_mean_le`, `scoretail` with `j = 1`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.PropGradientAux

open MeasureTheory Set Filter Topology Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneB.Vacuum
open scoped ENNReal NNReal InnerProductSpace

variable {d : ℕ}

/-- `∫ ∂_c g(x, ·) = 0` for `g` differentiable with `g(x,·)` and `Dg(x,·)(0,c)` integrable. -/
theorem integral_fderiv_partial_eq_zero {g : Phase d → ℝ} (hg : Differentiable ℝ g) (x c : Pos d)
    (h1 : Integrable (fun v => g (x, v))) (h2 : Integrable (fun v => fderiv ℝ g (x, v) (0, c))) :
    ∫ v, fderiv ℝ g (x, v) (0, c) = 0 := by
  have hpart : ∀ v, fderiv ℝ (fun v => g (x, v)) v c = fderiv ℝ g (x, v) (0, c) := fun v => by
    have hd : HasFDerivAt (fun v => g (x, v))
        ((fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) v :=
      (hg (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)
    rw [hd.fderiv]
    rfl
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun v => g (x, v)) (g := fun _ : Pos d => (1 : ℝ)) (v := c)
    (by simpa only [hpart, mul_one] using h2) (by simp)
    (by simpa only [mul_one] using h1)
    (fun v _ => (hg.comp ((differentiable_const x).prodMk differentiable_id)) v)
    (fun v _ => differentiableAt_const _)
  have h0 : ∫ v, g (x, v) * fderiv ℝ (fun _ : Pos d => (1 : ℝ)) v c = 0 := by simp
  rw [h0] at hibp
  simp only [mul_one, hpart] at hibp
  linarith


section Main

variable {K : Pos d → Pos d} {ψ : ℝ → ℝ} {s CK Ca : ℝ} {w f₀ a₀ : Phase d → ℝ} {T : ℝ≥0}
  {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
  {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

/-- `∫ ⟪f_u ℓ_u, Ψ₀(x)⟫ = 0` (`∫ ∇_v f_u dv = 0`), with integrability. -/
theorem fine_grad_mean_zero (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) (Ψ₀ : Pos d → Pos d) (M : ℝ) (hΨ : StronglyMeasurable Ψ₀)
    (hM : ∀ x, ‖Ψ₀ x‖ ≤ M) :
    Integrable (fun y : Phase d => ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ) ∧
      ∫ y : Phase d, ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ = 0 := by
  have hnn := hsol.nonneg u hu
  have hC1 := (hsol.regular u hu).1
  have hdiff : Differentiable ℝ (f u) := hC1.differentiable one_ne_zero
  obtain ⟨Cf0, hCf⟩ := hsol.weighted
  set Cf := max Cf0 0 with hCfdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have key : ∀ y : Phase d, ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ = fderiv ℝ (f u) y (0, Ψ₀ y.1) := by
    intro y
    rw [Glaeser.smul_velScore hnn y, gradient, InnerProductSpace.toDual_symm_apply]
    have hd : HasFDerivAt (fun v => f u (y.1, v))
        ((fderiv ℝ (f u) (y.1, y.2)).comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))) y.2 :=
      (hdiff (y.1, y.2)).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
    rw [hd.fderiv]
    rfl
  set F : Phase d → ℝ := fun y => fderiv ℝ (f u) y (0, Ψ₀ y.1) with hF
  have hFm : AEStronglyMeasurable F := by
    have hg : Continuous (Function.uncurry fun (L : Phase d →L[ℝ] ℝ) (z : Phase d) => L z) :=
      isBoundedBilinearMap_apply.continuous
    exact hg.comp_aestronglyMeasurable₂ (hC1.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (aestronglyMeasurable_const.prodMk (hΨ.comp_measurable measurable_fst).aestronglyMeasurable)
  have hFi : Integrable F := by
    refine (((integrable_shearWeight hw u).const_mul Cf).mul_const M).mono' hFm
      (Eventually.of_forall fun y => ?_)
    have h1 : ‖((0 : Pos d), Ψ₀ y.1)‖ ≤ M := by
      rw [Prod.norm_def, norm_zero]; exact max_le hM0 (hM _)
    calc ‖F y‖ ≤ ‖fderiv ℝ (f u) y‖ * ‖((0 : Pos d), Ψ₀ y.1)‖ := (fderiv ℝ (f u) y).le_opNorm _
      _ ≤ Cf * shearWeight w u y * M := by
          refine mul_le_mul (((hCf u hu).2.1 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (hw.1 _).le)) h1 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (hw.1 _).le)
  have hfi : Integrable (f u) :=
    ((integrable_shearWeight hw u).const_mul Cf).mono' hC1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
        exact ((hCf u hu).1 y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le))
  have heq : (fun y : Phase d => ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ) = F := funext key
  refine ⟨heq ▸ hFi, ?_⟩
  rw [heq]
  rw [Measure.volume_eq_prod] at hFi hfi ⊢
  rw [integral_prod F hFi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFi.prod_right_ae, hfi.prod_right_ae] with x h1 h2
  simp only [Pi.zero_apply]
  exact integral_fderiv_partial_eq_zero hdiff x (Ψ₀ x) h2 h1

/-- **G7d.** `|∫ ⟪f_u ℓ_u[b], Ψ₀(x)⟫| ≤ M C b^{3/2}` (source l.2632-2639, eq:scoretail with `j = 1`). -/
theorem fine_vector_mean_le (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) (hψ : IsScoreCutoff ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) T,
      ∀ (Ψ₀ : Pos d → Pos d) (M : ℝ), StronglyMeasurable Ψ₀ → (∀ x, ‖Ψ₀ x‖ ≤ M) →
      |∫ y : Phase d, ⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ₀ y.1⟫_ℝ| ≤
        M * (C * b ^ (3 / 2 : ℝ)) := by
  obtain ⟨C0, hC⟩ := scoretail hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  refine ⟨max C0 0, le_max_right _ _, fun b hb u hu Ψ₀ M hΨ hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hb0 : 0 < b := hb.1
  have hnn := hsol.nonneg u hu
  have hfc : Continuous (f u) := (hsol.regular u hu).1.continuous
  obtain ⟨hgi, hg0⟩ := fine_grad_mean_zero hw hsol hu Ψ₀ M hΨ hM
  have hRHS : 0 ≤ M * (max C0 0 * b ^ (3 / 2 : ℝ)) := by positivity
  by_cases hqi : Integrable (fun y : Phase d => ⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ₀ y.1⟫_ℝ)
  swap
  · rw [integral_undef hqi, abs_zero]; exact hRHS
  have hsplit : ∫ y : Phase d, ⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ₀ y.1⟫_ℝ =
      ∫ y : Phase d, (⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ₀ y.1⟫_ℝ -
        ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ) := by
    rw [integral_sub hqi hgi, hg0, sub_zero]
  rw [hsplit, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hRHS ?_)
  have htail := hC b hb u hu 1 (by simp)
  have hexp : b ^ ((5 / 2 : ℝ) - ((1 : ℕ) : ℝ)) = b ^ (3 / 2 : ℝ) := by norm_num
  rw [hexp] at htail
  calc ∫⁻ y, ENNReal.ofReal ‖⟪f u y • regScore ψ b (aAt a₀ Zf u) (f u) y, Ψ₀ y.1⟫_ℝ -
        ⟪f u y • velScore (f u) y, Ψ₀ y.1⟫_ℝ‖
      ≤ ∫⁻ y, ENNReal.ofReal M * (ENNReal.ofReal (f u y) *
          ENNReal.ofReal (‖velScore (f u) y - regScore ψ b (aAt a₀ Zf u) (f u) y‖ ^ 1)) :=
        lintegral_mono fun y => by
          rw [← ENNReal.ofReal_mul (hnn y), ← ENNReal.ofReal_mul hM0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← inner_sub_left, ← smul_sub, Real.norm_eq_abs, pow_one]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn y), norm_sub_rev]
          calc f u y * ‖velScore (f u) y - regScore ψ b (aAt a₀ Zf u) (f u) y‖ * ‖Ψ₀ y.1‖
              ≤ f u y * ‖velScore (f u) y - regScore ψ b (aAt a₀ Zf u) (f u) y‖ * M :=
                mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (hnn y) (norm_nonneg _))
            _ = _ := by ring
    _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (f u y) *
          ENNReal.ofReal (‖velScore (f u) y - regScore ψ b (aAt a₀ Zf u) (f u) y‖ ^ 1) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal
          (‖velScore (f u) y - regScore ψ b (aAt a₀ Zf u) (f u) y‖ ^ 1) ∂(densAt f u) := by
        rw [densAt, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          (show Measurable fun z => ENNReal.ofReal (f u z) from
            ENNReal.measurable_ofReal.comp hfc.measurable)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C0 * b ^ (3 / 2 : ℝ)) := mul_le_mul' le_rfl htail
    _ ≤ ENNReal.ofReal (M * (max C0 0 * b ^ (3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul hM0]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM0)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Main

end KineticRiesz.Impl.LaneC.PropGradientAux
