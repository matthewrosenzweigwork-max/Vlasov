module
public import KineticRiesz.Pro.MainCScoreRaw
public import KineticRiesz.Pro.MainCScoreKernel

set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneB.Vacuum
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ}

variable {a : ℝ → Phase d → ℝ} {ψ : ℝ → ℝ} {r b R h t : ℝ} {c : Bool}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}
    {T L LR : ℝ≥0}

variable {M LG : ℝ≥0}


open KineticRiesz.Exponents KineticRiesz.Impl.LaneD.PairParams
open KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneC.LemFieldderAux

open KineticRiesz.Impl.LaneC.ShiftsAux

open KineticRiesz.Impl.LaneB.LemStats

open KineticRiesz.Impl.LaneC.PropGradientAux KineticRiesz.Impl.LaneC.PairFlow
open Metric

variable {s CK e a' c₀ c₁ c₂ κ p ξ γ : ℝ}

theorem scoreR_norm_le {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (hk : Measurable K) [IsProbabilityMeasure (densMeas g)]
    {B : ℝ} (hB : ∀ y, ‖K y‖ ≤ B) {U : Phase d → Pos d} (hU : Measurable U)
    {A D x : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 < r)
    (hK : ∀ z : Pos d, ∫⁻ y, ‖K (z-y.1)‖ₑ ^ 2 ∂densMeas g ≤ ENNReal.ofReal (A * r^(-2*e)))
    (hσ : ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) ∂densMeas g ≤ ENNReal.ofReal (D * r^x)) :
    eLpNorm (Function.uncurry (scoreR K g U)) 2 ((densMeas g).prod (densMeas g)) ≤
      ENNReal.ofReal (2 * Real.sqrt (D*A) * r^(x/2 - e)) := by
  let V := fun p : Phase d × Phase d => inner ℝ (K (p.1.1-p.2.1)) (U p.1)
  have hm : Measurable V := (hk.comp ((measurable_fst.comp measurable_fst).sub
    (measurable_fst.comp measurable_snd))).inner (hU.comp measurable_fst)
  refine (scoreR_norm hg hn hk hB hU).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  refine mul_le_mul_right (ennreal_le_of_sq_le_sq ?_) _
  rw [← Impl.LemMom.lintegral_sq_eq_eLpNorm _ _ hm.aestronglyMeasurable,
    lintegral_prod _ (hm.enorm.pow_const 2).aemeasurable,
    ← ENNReal.ofReal_pow (by positivity), mul_pow,Real.sq_sqrt (by positivity)]
  have he : D * A * (r ^ (x / 2 - e)) ^ 2 = D * r ^ x * (A * r ^ (-2*e)) := by
    rw [mul_mul_mul_comm D (r^x), ← Real.rpow_add hr, ← Real.rpow_mul_natCast hr.le]
    congr 2 <;> push_cast <;> ring
  rw [he, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_left hσ _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  refine le_trans ?_ (mul_le_mul_right (hK z.1) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  simp only [V]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm,
    ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _)

theorem score_scale (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (_hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (_hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      eLpNorm (Function.uncurry (fluct (Kr K χ r) (f t))) 2
        ((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal (C * r^(-e)) := by
  obtain ⟨A,hA,hK⟩ := kr_avg_sq hd hK2 hs hKb hw hsol hχ hpow.hα
  obtain ⟨_,_,hB⟩ := kr_bounds hd hs hK2 hKb hχ
  obtain ⟨C, _, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M, hM0, hM⟩ := shearWeight_mass_le hw
  set D := 1 + C^2 * M
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2 * Real.sqrt (D*A) + 1, by positivity, ?_⟩
  intro r hR t ht
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hm := score_moment hg hgp hw (hG t ht).2.2.2.1 (hM t)
  have hu : ∫⁻ z, ENNReal.ofReal (‖velScore (f t) z‖ ^ 2) ∂densMeas (f t) ≤
      ENNReal.ofReal (D * r^(0:ℝ)) := by
    rw [Real.rpow_zero,mul_one,ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one,ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_trans (lintegral_mono fun z => le_add_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (score_le hg (hsol.nonneg t ht) z) _))) hm
  rw [fluct_eq_scoreR hg (hsol.nonneg t ht)]
  have h := scoreR_norm_le hg (hsol.nonneg t ht)
    (Kr_continuous hχ hK2.continuousOn hR.1).measurable (hB r hR.1 hR.2).1
    (score_meas hg) hA hD hR.1 (hK r hR t ht) hu
  rw [zero_div,zero_sub] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hR.1.le _)))

#print axioms score_scale
end KineticRiesz.Pro.MainC
