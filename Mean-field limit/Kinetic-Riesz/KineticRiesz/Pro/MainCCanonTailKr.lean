module
public import KineticRiesz.Pro.MainCCanonTailSpeed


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

theorem kr_avg_speed (hd3 : 3 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ) (hs : 0 ≤ s)
    (hKb : KernelBounds s CK K) (hw : IsAdmissibleWeight w)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ) (hα : 1 + s ≤ alpha d e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T, ∀ x v : Pos d,
    ∀ δ : ℝ, 0 < δ →
      ∫⁻ y, ‖Kr K χ r (x-y.1)‖ₑ * (‖v-y.2‖ₑ ^ (-1:ℝ) * ENNReal.ofReal (χ (δ⁻¹ • (v-y.2)))^2) ∂densMeas (f t) ≤
        ENNReal.ofReal (C * r^(rho d e) * δ^(d-1)) := by
  have hd : 2 ≤ d := by omega
  obtain ⟨M,hM,h⟩ := lintegral_posvel_shearWeight_le hw
  obtain ⟨A,hA,hL⟩ := lintegral_norm_Kr_le hd hs hKb hχ hα
  obtain ⟨W,hW⟩ := hsol.weighted
  obtain ⟨D,hD,hvel⟩ := small_speed_int hd3 hχ
  refine ⟨max W 0 * (M.toReal * (A * D)), by positivity, ?_⟩
  intro r hR t ht x v δ hδ
  have hr0 := hR.1
  have hk := (Kr_continuous hχ hK2.continuousOn hr0).measurable
  let F : Pos d → ℝ≥0∞ := fun u => ‖Kr K χ r (x-u)‖ₑ
  let G : Pos d → ℝ≥0∞ := fun u => ‖v-u‖ₑ ^ (-1:ℝ) * ENNReal.ofReal (χ (δ⁻¹ • (v-u)))^2
  have hF : Measurable F := (hk.comp (measurable_const.sub measurable_id)).enorm
  have hG : Measurable G := ((measurable_const.sub measurable_id).enorm.pow_const _).mul ((hχ.1.continuous.measurable.comp
    (by fun_prop : Measurable fun u : Pos d => δ⁻¹ • (v-u))).ennreal_ofReal.pow_const _)
  have hFr : ∫⁻ u, F u ≤ ENNReal.ofReal (A * r^(rho d e)) := by
    rw [show (∫⁻ u, F u) = ∫⁻ w, ‖Kr K χ r w‖ₑ from lintegral_sub_left_eq_self' hk.enorm x]
    simpa only [ofReal_norm,rho] using hL r hR
  have hGr : ∫⁻ u, G u ≤ ENNReal.ofReal (D * δ^(d-1)) := hvel δ hδ v
  have hm := (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
  rw [densMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans ?_ (le_trans (mul_le_mul_right ((h t F G hF hG).trans
    (mul_le_mul_right (mul_le_mul' hFr hGr) _)) (ENNReal.ofReal (max W 0))) ?_)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    simp only [Pi.mul_apply,F,G]
    rw [mul_comm (ENNReal.ofReal (f t z)), mul_left_comm (ENNReal.ofReal (max W 0)), ← ENNReal.ofReal_mul (le_max_right W 0)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (((hW t ht).1 z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 _).le))) _
  · rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (le_max_right W 0)]
    exact le_of_eq (congrArg ENNReal.ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring))

#print axioms kr_avg_speed
end KineticRiesz.Pro.MainC
