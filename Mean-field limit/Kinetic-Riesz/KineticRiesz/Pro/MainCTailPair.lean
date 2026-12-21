module
public import KineticRiesz.Pro.MainCTailKernel

/-! Moment bounds after centering both variables. -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.Impl.LaneC.LemFieldderAux KineticRiesz.LaneC.Sec2
open KineticRiesz.Impl.LaneB.Vacuum KineticRiesz.Impl.LaneE.Criterion

variable {d : ℕ} {K : Pos d → Pos d} {w f₀ : Phase d → ℝ}
    {f : ℝ → Phase d → ℝ} {Φ : ℝ → Phase d → Phase d} {χ : Pos d → ℝ}

theorem measurable_force {g : Phase d → ℝ} (hg : Measurable g) (hK : Measurable K) :
    Measurable (vlasovForce K g) := by
  have h : Measurable (fun p : Pos d × Phase d => g p.2 • K (p.1 - p.2.1)) :=
    (hg.comp measurable_snd).smul (hK.comp (measurable_fst.sub (measurable_fst.comp measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem kernel_center {g : Phase d → ℝ} (hg : ContDiff ℝ 1 g)
    (hn : ∀ z, 0 ≤ g z) (hk : Measurable K) [IsProbabilityMeasure (densMeas g)]
    (x : Pos d) {B : ℝ≥0∞} (h : ∫⁻ y, ‖K (x-y.1)‖ₑ ∂densMeas g ≤ B) :
    ∫⁻ y, ‖K (x-y.1) - vlasovForce K g x‖ₑ ∂densMeas g ≤ B + B := by
  have hj : ‖vlasovForce K g x‖ₑ ≤ B := by
    have he : vlasovForce K g x = ∫ y, K (x-y.1) ∂densMeas g := by
      rw [densMeas, integral_withDensity_eq_integral_toReal_smul
        hg.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      unfold vlasovForce
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ENNReal.toReal_ofReal (hn z)])
    rw [he]
    exact (enorm_integral_le_lintegral_enorm _).trans h
  refine (lintegral_mono fun y => enorm_sub_le).trans ?_
  have hkm : Measurable (fun y : Phase d => ‖K (x - y.1)‖ₑ) :=
    (hk.comp (measurable_const.sub measurable_fst)).enorm
  rw [lintegral_add_left hkm, lintegral_const, measure_univ, mul_one]
  exact add_le_add h hj

theorem near_pair_moment (hd : 2 ≤ d) (hK2 : ContDiffOn ℝ 2 K {0}ᶜ)
    {s CK : ℝ} (hs : 0 ≤ s) (hKb : KernelBounds s CK K) (hr : EqRange d s)
    (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀) {T : ℝ≥0}
    (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (hsol : IsWeightedCharSol K w f₀ T f Φ) (hχ : IsRadialCutoff χ)
    {u : ℝ} (hu : 0 < u) (hud : 1 + s + u < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) (1/2), ∀ t ∈ Icc (0 : ℝ) T,
      Measurable (Function.uncurry (fluct (near K χ r) (f t))) ∧
      ∫⁻ z, ‖Function.uncurry (fluct (near K χ r) (f t)) z‖ₑ
        ∂((densMeas (f t)).prod (densMeas (f t))) ≤ ENNReal.ofReal (C * r^u) := by
  obtain ⟨B,hB,hL⟩ := near_moment hd hK2 hs hKb hr hw hsol hχ hu hud
  obtain ⟨Z, hZ, -⟩ := KineticRiesz.LaneE.twoTimeFlow_existsUnique hd hK2 hs hKb hr hw hsol
  obtain ⟨a₀, C₀, ha₀⟩ := (isLengthAdmissible_iff.mp hf₀).2.2.2
  obtain ⟨C, LL, hG⟩ := glaeser hd hK2 hs hKb hr hw hf₀ ha₀ hT hsol hZ
  obtain ⟨M, hM0, hM⟩ := shearWeight_mass_le hw
  refine ⟨(1 + C^2 * M) * (2 * B), by positivity, ?_⟩
  intro r hR t ht
  have hr0 := hR.1
  have hμ := isProbabilityMeasure_densMeas_sol hf₀ hsol ht
  have hg := (hsol.regular t ht).1
  have hgp := isProbDensity_of_continuous hg.continuous (hsol.nonneg t ht) hμ
  have hkm := measurable_near (measurable_of_continuousOn_compl_singleton 0 hK2.continuousOn) hχ r
  have hm := measurable_fluct hg hkm (measurable_force hg.continuous.measurable hkm)
  refine ⟨hm, ?_⟩
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  have hA := score_moment hg hgp hw (hG t ht).2.2.2.1 (hM t)
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul_left hA _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have hpt (y : Phase d) := point_moment (K := near K χ r) (hsol.nonneg t ht) z y
    (p := 1) le_rfl (by norm_num)
  simp only [ENNReal.rpow_one] at hpt
  refine le_trans (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ (by finiteness), mul_assoc (2 : ℝ), two_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_right (kernel_center hg (hsol.nonneg t ht) hkm z.1 (hL r hR t ht z.1)) _

#print axioms near_pair_moment
end KineticRiesz.Pro.MainC
