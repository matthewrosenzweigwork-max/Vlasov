module
public import KineticRiesz.Pro.MainCEndpoint
public import KineticRiesz.Impl.LaneC.PropGradientFineEnv
public import KineticRiesz.Impl.LaneC.LemFieldderScore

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

theorem kr_avg (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ) (hα : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖Kr K χ r (x-y.1)‖ₑ ∂densMeas (f t) ≤ ENNReal.ofReal (C * r^(rho d e)) := by
  obtain ⟨M,hM,h⟩ := lintegral_pos_shearWeight_le hd hw
  obtain ⟨A,hA,hL⟩ := lintegral_norm_Kr_le hd hs hKb hχ hα
  obtain ⟨W,hW⟩ := hsol.weighted
  refine ⟨max W 0 * (M.toReal * A), by positivity, ?_⟩
  intro r hR t ht x
  have hr0 := hR.1
  have hk := (Kr_continuous hχ hK2.continuousOn hr0).measurable
  let F : Pos d → ℝ≥0∞ := fun u => ‖Kr K χ r (x-u)‖ₑ
  have hF : Measurable F := (hk.comp (measurable_const.sub measurable_id)).enorm
  have hFr : ∫⁻ u, F u ≤ ENNReal.ofReal (A * r^(rho d e)) := by
    rw [show (∫⁻ u, F u) = ∫⁻ v, ‖Kr K χ r v‖ₑ from lintegral_sub_left_eq_self' hk.enorm x]
    simpa only [ofReal_norm,rho] using hL r hR
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    mul_assoc, mul_assoc, ENNReal.ofReal_mul (le_max_right _ _),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
  refine le_trans ?_ (mul_le_mul_right ((h t F hF).trans (mul_le_mul_right hFr _)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  simp only [Pi.mul_apply,F]
  rw [mul_comm (ENNReal.ofReal (f t z)), mul_left_comm, ← ENNReal.ofReal_mul (le_max_right W 0)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (((hW t ht).1 z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le))) _

theorem kr_avg_sq (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ) (hα : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos d,
      ∫⁻ y, ‖Kr K χ r (x-y.1)‖ₑ ^ 2 ∂densMeas (f t) ≤ ENNReal.ofReal (C * r^(-2*e)) := by
  obtain ⟨A,hA,hL⟩ := kr_avg hd hK2 hs hKb hw hsol hχ hα
  obtain ⟨_,_,hK⟩ := kr_bounds hd hs hK2 hKb hχ
  have hCK := kernelBounds_nonneg hd hKb
  refine ⟨CK * 2 ^ (1 + s) * A, by positivity, ?_⟩
  intro r hR t ht x
  have hr0 := hR.1
  have he : -2*e = -alpha d e + rho d e := by unfold rho alpha; ring
  rw [he,Real.rpow_add hr0,mul_mul_mul_comm,ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (hL r hR t ht x) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [sq, ← ofReal_norm]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (((hK r hr0 hR.2).1 _).trans ?_)) _
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0
    (hR.2.trans (by norm_num)) (neg_le_neg hα)) (by positivity)

#print axioms kr_avg_sq
end KineticRiesz.Pro.MainC
