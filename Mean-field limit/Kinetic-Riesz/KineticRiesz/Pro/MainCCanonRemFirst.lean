module
public import KineticRiesz.Pro.MainCCanonRemHit

/-! Absorb the square of the inverse length into the shear weight. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d N : ℕ} {K : Pos d → Pos d} {w f₀ a₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d}
    {χ : Pos d → ℝ} {ψ : ℝ → ℝ} {r₀ M δ α r b h u₀ t ζ : ℝ}
    {T : ℝ≥0} {Zf : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}

open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneC.LemPairAux

open KineticRiesz.Exponents KineticRiesz.Impl.LaneE.Criterion KineticRiesz.Impl.LaneB.LemStats
open KineticRiesz.Impl.LaneC.ShiftsAux
open Metric KineticRiesz.Impl.LaneC.PropGradientAux
variable {R l e c₀ C : ℝ} {Cp : ℝ → ℝ}
    {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d}

theorem score_D_first (hd3 : d ≠ 2) (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Zf)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ)
    (hα : 1+s ≤ alpha d e) :
    ∃ D h₀ : ℝ, 0 ≤ D ∧ 0 < h₀ ∧ ∀ {N : ℕ} {c₀ r R b l h C : ℝ} {Cp : ℝ → ℝ}
      {Q : ℝ → Phase d × Phase d → ℝ → Phase d × Phase d},
      2 ≤ N → WindowBounds K χ ψ f (aAt a₀ Zf) T N e c₀ r R b l h C Cp Q →
      h ≤ h₀ → ∀ t ∈ Icc (0:ℝ) T, ∀ y,
      ∫⁻ x, ‖pairBScoreDeriv K χ ψ f (aAt a₀ Zf) r b h (max (t-h) 0) t (Q t) (x,y)‖ₑ
        ∂densMeas (f t) ≤ ENNReal.ofReal (D*r^(rho d e)*h) := by
  obtain ⟨D,h₀,hD,hh₀,hpt⟩ := score_D_hit hd3 hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ hα
  obtain ⟨B,hB,hg⟩ := dens_regSigma_pow_le hd hs hK2 hKb hr hw hf₀ hsol hZ ha₀ hT
  obtain ⟨U,hU,h1⟩ := single_hit hd hK2 hs hKb hr hw hsol hZ
  obtain ⟨_,hF,_,_⟩ := flowAt_regular hd hK2 hs hKb hr hw hsol hZ
  refine ⟨D * B * U * 2^d,h₀,by positivity,hh₀,?_⟩
  intro N c₀ r R b l h C Cp Q hN hQ hsmall t ht y
  let Y := fun u => (flowAt Zf u t y).1
  let I := fun (x : Phase d) (u : ℝ) => (closedBall (0:Pos d) (2*r)).indicator
      (1 : Pos d → ℝ≥0∞) ((flowAt Zf u t x).1 - Y u)
  let W := fun x => ENNReal.ofReal (shearWeight w t x)
  have hI : Measurable (Function.uncurry I) := by
    have hX : Continuous (fun q : Phase d × ℝ => (flowAt Zf q.2 t q.1).1) := (hF.comp (continuous_snd.prodMk ((continuous_const (y:=t)).prodMk
      continuous_fst))).fst
    have hY : Continuous Y := (hF.comp (continuous_id.prodMk (continuous_const (y:=(t,y))))).fst
    exact (measurable_one.indicator measurableSet_closedBall).comp
      (hX.sub (hY.comp continuous_snd)).measurable
  have hW : Measurable W := measurable_shearWeight hw t
  have hocc : (∫⁻ x, W x * ∫⁻ u in Icc (max (t-h) 0) t, I x u) ≤
      ENNReal.ofReal (U*(2*r)^d) * ENNReal.ofReal h := by
    have he (x) : W x * (∫⁻ u in Icc (max (t-h) 0) t, I x u) =
        ∫⁻ u in Icc (max (t-h) 0) t, W x * I x u :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    simp_rw [he]
    rw [lintegral_lintegral_swap ((hW.comp measurable_fst).mul hI).aemeasurable]
    have hm : volume (Icc (max (t-h) 0) t) ≤ ENNReal.ofReal h := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (t-h) 0])
    refine le_trans ?_ (mul_le_mul_right hm _)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
    have hu' := Icc_subset_Icc (le_max_right _ _) ht.2 hu
    have hs' := h1 u hu' t ht (Y u) (2*r) (mul_nonneg (by norm_num) hQ.hr.le)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hs'
    rw [KineticRiesz.Impl.LaneC.PropGradientAux.indicator_closedBall_sub (Y u),add_zero] <;> rfl
  have hrp := hQ.hr
  have hh := hQ.hh
  have hb := hQ.hl.trans_le hQ.hlb
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ ((mul_le_mul_right hocc (ENNReal.ofReal (D*r^(-alpha d e)*B))).trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hx := hpt hN hQ hsmall t ht x y
    have hw' : ENNReal.ofReal (f t x) * ENNReal.ofReal ((aAt a₀ Zf t x+b)⁻¹ ^ 2) ≤
        ENNReal.ofReal B * W x := by
      unfold W
      rw [← ENNReal.ofReal_mul (hsol.nonneg t ht x), ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (hg t ht b hb 2 le_rfl x)
    refine (mul_le_mul_right hx _).trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ D*r^(-alpha d e) by positivity)]
    simp only [mul_assoc]
    rw [mul_left_comm (ENNReal.ofReal (f t x)), ← mul_assoc (ENNReal.ofReal (f t x))]
    exact mul_le_mul_right ((mul_le_mul_left hw' _).trans_eq (mul_assoc _ _ _)) _
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [rho, sub_eq_add_neg,Real.rpow_add hrp, Real.rpow_natCast,mul_pow]
    ring

#print axioms score_D_first
end KineticRiesz.Pro.MainC
