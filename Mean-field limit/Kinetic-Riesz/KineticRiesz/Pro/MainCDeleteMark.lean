module
public import KineticRiesz.Pro.MainCDeleteDiff
public import KineticRiesz.Pro.MainCDeleteC

/-! Marked endpoint pair. Both L¹ and the pointwise score-weight bound
are uniform in the vacuum regularization parameter. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.PropGradientAux
open KineticRiesz.Impl.LaneM.Grad KineticRiesz.Impl.LaneB.Vacuum

open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.Impl.LaneC.LemPairAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {a₀ : Phase d → ℝ} {ψ : ℝ → ℝ}
    {r₀ M δ α r b h t u s CK Ca e : ℝ} {T : ℝ≥0}
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}


def markedPair (K : Pos d → Pos d) (χ : Pos d → ℝ) (ψ : ℝ → ℝ) (r b : ℝ)
    (f : ℝ → Phase d → ℝ) (a₀ : Phase d → ℝ)
    (Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d) (t : ℝ) :=
  rawPair (Kr K χ r) (regScore ψ b (aAt a₀ Zf t) (f t))

def markScale (C CK s r : ℝ) := C * (CK * 2 ^ (1 + s) * r ^ (-(1 + s)))

theorem marked_pair_bounds (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hαs : 1+s ≤ alpha d e) :
    ∃ Cσ C : ℝ, 0 ≤ Cσ ∧ 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ b ∈ Ioc (0:ℝ) 1,
    ∀ t ∈ Icc (0:ℝ) T,
    let U := markedPair K χ ψ r b f a₀ Zf t
    Measurable (Function.uncurry U) ∧
    (∫⁻ p, ‖Function.uncurry U p‖ₑ ∂(densMeas (f t)).prod (densMeas (f t)) ≤
      ENNReal.ofReal (C * r^rho d e)) ∧
    (∀ x y : Phase d, ‖U x y‖ₑ ≤ ENNReal.ofReal (markScale Cσ CK s r) *
      (ENNReal.ofReal (regSigma b (aAt a₀ Zf t) x) *
        (Metric.closedBall (0 : Pos d) (2*r)).indicator (1 : Pos d → ℝ≥0∞) (x.1-y.1))) := by
  obtain ⟨B,hB,hKr⟩ := dyad_field_abs hd hs hK2 hKb hχ hw hsol hαs
  obtain ⟨C,hC⟩ := scorebounds hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  obtain ⟨W,hW,hm⟩ := shearWeight_mass_le hw
  refine ⟨|C|,|C| * W*B,by positivity,by positivity,?_⟩
  intro r hR b hb t ht U
  have hprob := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  let v := regScore ψ b (aAt a₀ Zf t) (f t)
  obtain ⟨⟨L,hL⟩,hsc,_,_,hsm,_⟩ := hC b hb t ht
  have hv : Measurable v := hL.continuous.measurable
  have hk := (Kr_continuous hχ hK2.continuousOn hR.1).measurable
  have hu : Measurable (Function.uncurry U) := rawPair_meas hk hv
  refine ⟨hu,?_,?_⟩
  · have hC1 : ∫⁻ x, ‖v x‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal (|C| * W) := by
      rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ENNReal.ofReal_mul (abs_nonneg _)]
      refine le_trans ?_ (mul_le_mul_right (hm t) _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      simp only [Pi.mul_apply]
      rw [← ofReal_norm,← ENNReal.ofReal_mul (hsol.nonneg t ht x),
          ← ENNReal.ofReal_mul (abs_nonneg _)]
      have h := hsm x
      rw [norm_smul,Real.norm_of_nonneg (hsol.nonneg t ht x)] at h
      exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right
        (le_abs_self _) (hw.1 _).le))
    rw [lintegral_prod _ hu.enorm.aemeasurable, mul_assoc (|C| * W),
      ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (mul_le_mul_left hC1 _)
    rw [← lintegral_mul_const _ hv.enorm]
    refine lintegral_mono fun x => ?_
    refine le_trans ?_ (mul_le_mul_right (hKr t ht r hR x.1) _)
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun y => ?_
    simp only [Function.uncurry_apply_pair,U,markedPair,rawPair]
    rw [Real.enorm_eq_ofReal_abs,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
  · intro x y
    let σ := regSigma b (aAt a₀ Zf t) x
    let V := CK * 2 ^ (1+s) * r^(-(1+s))
    have hv0 : 0 ≤ V := (norm_nonneg _).trans (Kr_norm_le_const hd hs hKb hχ hR.1 hR.2 (0 : Pos d))
    have hσ : 0 ≤ σ := inv_nonneg.mpr (add_nonneg (ha₀.2.1 _).1 hb.1.le)
    have hbound : |U x y| ≤ |C| * σ * (V *
        (Metric.closedBall (0 : Pos d) (2*r)).indicator 1 (x.1-y.1)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((hsc x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hσ))
          (KineticRiesz.Impl.LaneC.LemPairAux.Kr_norm_le hd hs hKb hχ hR.1 hR.2 _)
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) hσ))
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal hbound).trans (le_of_eq ?_)
    by_cases hy : x.1-y.1 ∈ Metric.closedBall (0 : Pos d) (2*r)
    · simp only [indicator_of_mem hy,Pi.one_apply,mul_one]
      change ENNReal.ofReal (|C| * σ * V) = ENNReal.ofReal (|C| * V) * ENNReal.ofReal σ
      rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg C) hv0)]
      change ENNReal.ofReal (|C| * σ * V) = ENNReal.ofReal (|C| * V * σ)
      congr 1; ring
    · simp only [indicator_of_notMem hy,mul_zero,ENNReal.ofReal_zero]

#print axioms marked_pair_bounds

end KineticRiesz.Pro.MainC
