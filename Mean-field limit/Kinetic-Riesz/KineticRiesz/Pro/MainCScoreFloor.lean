module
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

theorem score_mono {a g : Phase d → ℝ} (ha : ∀ z, 0 ≤ a z)
    (hψ : IsScoreCutoff ψ) {b₀ b : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (z : Phase d) :
    ‖regScore ψ b₀ a g z - regScore ψ b a g z‖ ≤
      ‖velScore g z - regScore ψ b a g z‖ := by
  have h0 := div_nonneg (ha z) hb₀.le
  have h1 := div_nonneg (ha z) (hb₀.le.trans hb)
  have h := hψ.2.1 h1 h0 (div_le_div_of_nonneg_left (ha z) hb₀ hb)
  have h2 := (ScoreBounds.psi_mem hψ h0).2
  have he : velScore g z - regScore ψ b a g z =
      (1 - ψ (a z / b)) • velScore g z := by rw [sub_smul,one_smul]; rfl
  rw [he,regScore,regScore,← sub_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h),Real.norm_of_nonneg (sub_nonneg.mpr (h.trans h2))]
  exact mul_le_mul_of_nonneg_right (sub_le_sub h2 le_rfl) (norm_nonneg _)

theorem score_floor (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    {a₀ : Phase d → ℝ} {Ca : ℝ} (ha₀ : IsLengthWitness w f₀ a₀ Ca)
    (_hT0 : 0 < (T:ℝ)) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ)
    {Z : Icc (0 : ℝ) T → Icc (0 : ℝ) T → Phase d → Phase d}
    (hZ : IsVlasovTwoTimeFlowOn K T (fun t : Icc (0 : ℝ) T => f t) Z)
    (hχ : IsRadialCutoff χ) (hψ : IsScoreCutoff ψ) (hpow : FirstPowers d s e a' c₀ c₁ c₂ κ p ξ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      ∀ b₀ ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) 1, b₀ ≤ b →
      let G := fun v => pairG K χ ψ r v 1 false (f t) (aAt a₀ Z t)
      ∫⁻ p, ‖G b₀ p.1 p.2 - G b p.1 p.2‖ₑ ∂(densMeas (f t)).prod (densMeas (f t)) ≤
        ENNReal.ofReal (C * r^(rho d e) * b^(3/2:ℝ)) := by
  obtain ⟨A,hA,hK⟩ := kr_avg hd hK2 hs hKb hw hsol hχ hpow.hα
  obtain ⟨D,hD⟩ := scoretail hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hψ
  refine ⟨A * max D 0, by positivity, ?_⟩
  intro r hR t ht b₀ hb₀ b hb hle G
  have hr₀ := hR.1
  have hb' := hb.1
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg (v) (hv : v ∈ Ioc (0:ℝ) 1) : Measurable (Function.uncurry (G v)) := by
    obtain ⟨B,L,h⟩ := pairG_bound_lip hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ hχ hψ
      hR.1 hv.1 hR.2 hv.2 (show (0:ℝ) < 1 from one_pos) false
    exact (h t ht).2.continuous.measurable
  let U := fun z => velScore (f t) z - regScore ψ b (aAt a₀ Z t) (f t) z
  have hu : ∫⁻ z, ENNReal.ofReal ‖U z‖ ∂densMeas (f t) ≤ ENNReal.ofReal (max D 0 * b^(3/2:ℝ)) := by
    have h := hD b hb t ht 1 (by simp)
    rw [show (5/2:ℝ) - ((1:ℕ):ℝ) = 3/2 by norm_num] at h
    simp only [pow_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)))
  have ha : ∀ z, 0 ≤ aAt a₀ Z t z := fun z => (ha₀.2.1 _).1
  have hmv : Measurable (fun p : Phase d × Phase d => G b₀ p.1 p.2 - G b p.1 p.2) :=
    (hg b₀ hb₀).sub (hg b hb)
  rw [lintegral_prod _ hmv.enorm.aemeasurable,
      mul_right_comm A, mul_assoc, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right hu _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  refine le_trans ?_ (mul_le_mul_left (hK r hR t ht z.1) _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  simp only [G,pairG,Bool.false_eq_true,ite_false,mul_one,← inner_sub_right]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (score_mono ha hψ hb₀.1 hle z) (norm_nonneg _)))

#print axioms score_floor
end KineticRiesz.Pro.MainC
