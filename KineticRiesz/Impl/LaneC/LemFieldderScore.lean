module

public import KineticRiesz.Impl.LaneC.LemFieldderA1
public import KineticRiesz.Impl.LaneC.LemFieldderA1Diff
public import KineticRiesz.Impl.LaneC.LemFieldderMeanZeroD
public import KineticRiesz.Impl.LaneC.LemFieldderDecomp
public import KineticRiesz.Impl.LaneC.LemFieldderConj1

/-!
# lem:fieldder provider support: score factors and fibers (l.2253-2280)

`score_facts`: continuity/positivity of `a_t` and the shear-weighted and moment bounds of `(a_t + b)^{-l}`,
`l ≤ 2`, uniform in `t, b, l`. `fiber_of_good`: fiber bound of an indicator supported on the good event.
`ae_mean_zero_PikE`: the target derivative of `P^E` is `f_t`-centred at `P_t`-a.e. target.
Consumer: `fieldder_generic`, `fieldder_E`.
-/

set_option autoImplicit false

public section
noncomputable section

namespace KineticRiesz.Impl.LaneC.LemFieldderAux

open MeasureTheory Set Filter Metric KineticRiesz KineticRiesz.LaneC.Sec2 KineticRiesz.Exponents
open KineticRiesz.Impl.LaneC.ShiftsAux
open scoped ENNReal NNReal

variable {d : ℕ}


/-- Score factors (l.2142-2144): `(a_t + b)^{-l} f_t ≤ C_s ω_t` and `E (a_t+b)^{-l} ≤ 1 + C₂`,
uniformly in `t ∈ [0,T]`, `b ∈ (0,1]`, `l ≤ 2`; `a_t` is continuous and nonnegative. -/
theorem score_facts (hd : 2 ≤ d) {K : Pos d → Pos d} (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : KineticRiesz.Impl.LaneB.Vacuum.IsLengthWitness w f₀ a₀ Ca)
    {T : ℝ≥0} (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf) :
    ∃ Cs C₂ : ℝ, 0 ≤ Cs ∧ 0 ≤ C₂ ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Continuous (aAt a₀ Zf t) ∧ (∀ z, 0 ≤ aAt a₀ Zf t z) ∧
      ∀ b ∈ Ioc (0 : ℝ) 1, ∀ l : ℕ, l ≤ 2 →
        (∀ x, ENNReal.ofReal ((aAt a₀ Zf t x + b)⁻¹ ^ l) * ENNReal.ofReal (f t x) ≤
          ENNReal.ofReal Cs * ENNReal.ofReal (shearWeight w t x)) ∧
        ∫⁻ z, ENNReal.ofReal ((aAt a₀ Zf t z + b)⁻¹ ^ l) ∂(densAt f t) ≤ ENNReal.ofReal (1 + C₂) := by
  obtain ⟨Cw, hCw⟩ := hsol.weighted
  obtain ⟨Cg, Lg, hG⟩ := KineticRiesz.Impl.LaneB.Vacuum.glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨C₂, hC₂⟩ := KineticRiesz.Impl.LaneB.Vacuum.scorebounds_moment hd hK2 hs hKb hr hw hf₀
    ha₀ hT hsol hZ 2 (by norm_num)
  set Cs := max Cw 0 + max Cg 0 with hCsdef
  refine ⟨Cs, max C₂ 0, by positivity, le_max_right _ _, fun t ht => ?_⟩
  haveI := isProbabilityMeasure_densAt hf₀ hsol ht
  have ha0 : ∀ z, 0 ≤ aAt a₀ Zf t z := fun z => by unfold aAt; exact (ha₀.2.1 _).1
  have hsw0 : ∀ z, 0 ≤ shearWeight w t z := fun z => (hw.1 _).le
  have hCs : 0 ≤ Cs := by positivity
  refine ⟨(hG t ht).1.continuous, ha0, fun b hb l hl => ⟨fun x => ?_, ?_⟩⟩
  · have hx0 : 0 ≤ (aAt a₀ Zf t x + b)⁻¹ ^ l := pow_nonneg (inv_nonneg.2 (by linarith [ha0 x, hb.1])) _
    rw [← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul hCs]
    refine ENNReal.ofReal_le_ofReal ?_
    exact score_weight_le hb.1 ha0 (hG t ht).2.1.2.2.1 (hsol.nonneg t ht)
      (fun z => ((hG t ht).2.2.2.2.1 z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsw0 z)))
      (fun z => ((hCw t ht).1 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsw0 z)))
      hl x
  · refine score_moment_le hb.1 ha0 (le_max_right _ _) ?_ hl
    have h := hC₂ b hb t ht
    have hmx : max ((2 : ℝ) - 5 / 2) 0 = 0 := by norm_num
    rw [hmx, neg_zero, Real.rpow_zero, mul_one] at h
    refine le_trans (le_of_eq ?_) (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    refine lintegral_congr fun z => ?_
    simp only [KineticRiesz.Impl.LaneB.Vacuum.regSigma, Real.rpow_two]

/-- A fiber bound that holds on a `j`-blind good event passes to `I ≤ hit` vanishing off it. -/
theorem fiber_of_good {E : Type*} [MeasurableSpace E] {μ : Measure E} {N : ℕ} {j : Fin N}
    {I hitE : (Fin N → E) → ℝ≥0∞} {G : (Fin N → E) → Prop}
    (hIle : ∀ Z, I Z ≤ hitE Z) (hI0 : ∀ Z, ¬ G Z → I Z = 0)
    (hGinv : ∀ Z x, G (Function.update Z j x) ↔ G Z) (W : E → ℝ≥0∞) {bd : ℝ≥0∞}
    (h : ∀ Z, G Z → ∫⁻ x, hitE (Function.update Z j x) * W x ∂μ ≤ bd) (Z : Fin N → E) :
    ∫⁻ x, I (Function.update Z j x) * W x ∂μ ≤ bd := by
  by_cases hZ : G Z
  · exact (lintegral_mono fun x => mul_le_mul' (hIle _) le_rfl).trans (h Z hZ)
  · have : ∀ x, I (Function.update Z j x) * W x = 0 := fun x => by
      rw [hI0 _ (fun hg => hZ ((hGinv Z x).1 hg)), zero_mul]
    simp only [this, lintegral_zero, zero_le]

/-- Third range, mean zero at `P_t`-a.e. target (Q1 ruling: z_i is integrated). -/
theorem ae_mean_zero_PikE (hd : 2 ≤ d) {K : Pos d → Pos d} {χ : Pos d → ℝ}
    (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hr : EqRange d s) (hχ : IsRadialCutoff χ) {w f₀ : Phase d → ℝ} (hw : IsAdmissibleWeight w)
    {T : ℝ≥0} {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} (hf₀ : IsLengthAdmissible w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M) (N' δ H α : ℝ)
    {t u : ℝ} (hu0 : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) :
    ∀ᵐ z₀ ∂(densAt f t),
      ∫ z, f t z • fderiv ℝ (fun x => PikE K χ r₀ M N' δ H α f Zf t u (z₀.1, x) z) z₀.2 = 0 := by
  have h2 := PikE_ae_differentiableAt_fst hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N' δ H α hu0
    hut htT (N := 2) 0 1 (by decide) (volume : Measure (Phase d)) (Measure.AbsolutelyContinuous.refl _)
  have hmp := measurePreserving_finTwoArrow (volume : Measure (Phase d))
  have hprod : ∀ᵐ q ∂((volume : Measure (Phase d)).prod volume), DifferentiableAt ℝ
      (fun v : Pos d => PikE K χ r₀ M N' δ H α f Zf t u (q.1.1, v) q.2) q.1.2 := by
    rw [← hmp.map_eq, MeasurableEquiv.finTwoArrow.measurableEmbedding.ae_map_iff]
    exact h2
  have hvol := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [(densAt_ac f t).ae_le hvol] with z₀ hz₀
  exact PikE_fderiv_mean_zero hd hK2 hs hKb hr hχ hw hf₀ hsol hZ hr₀ hM N' δ H α hu0 hut htT z₀ hz₀

end KineticRiesz.Impl.LaneC.LemFieldderAux
