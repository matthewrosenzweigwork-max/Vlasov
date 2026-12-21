module

public import KineticRiesz.Pro.ThMainEnergy
public import KineticRiesz.Impl.LaneE.CriterionHellinger
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace KineticRiesz.Pro.ThMain
open KineticRiesz KineticRiesz.LaneF MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open KineticRiesz.Impl.LaneF InformationTheory

variable {d N k : ℕ} {s T : ℝ}

theorem integral_submass {X : Type*} [MeasurableSpace X] (P : ℕ → Measure X)
    (μ : Measure X) [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (P n)]
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    (hdom : ∀ n, ENNReal.ofReal (a n) • P n ≤ μ)
    (G : X → ℝ≥0∞) (hg : Measurable G) (hi : ∫⁻ x, G x ∂μ ≠ ⊤) :
    Tendsto (fun n => (∫⁻ x, G x ∂P n).toReal) atTop (𝓝 (∫⁻ x, G x ∂μ).toReal) := by
  let R (n : ℕ) := μ - ENNReal.ofReal (a n) • P n
  have hfin (n) : IsFiniteMeasure (ENNReal.ofReal (a n) • P n) := by
    constructor; simp [Measure.smul_apply]
  have he (n) : ENNReal.ofReal (a n) • P n + R n = μ := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le (hdom n)
  have hm (n) : R n univ = ENNReal.ofReal (1-a n) := by
    have : IsFiniteMeasure (ENNReal.ofReal (a n) • P n) := by
      constructor; simp [Measure.smul_apply]
    unfold R
    rw [Measure.sub_apply MeasurableSet.univ (hdom n),
      Measure.smul_apply, smul_eq_mul, measure_univ, measure_univ, mul_one,
      ENNReal.ofReal_sub _ (ha n).le, ENNReal.ofReal_one]
  have hu : Tendsto (fun n => ∫⁻ x, G x ∂R n) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨b,hb,h⟩ := restore_ui μ hg hi hε
    have hb' : Tendsto (fun n => 1 - a n) atTop (𝓝 0) := by simpa using ht.const_sub 1
    filter_upwards [hb'.eventually_lt_const hb] with n hn
    let c := ENNReal.ofReal (1 - a n)
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 (ha1 n))).ne'
    have hnorm : c • c⁻¹ • R n = R n := by
      rw [smul_smul, ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top, one_smul]

    have hsmall := h (1 - a n) (sub_pos.2 (ha1 n)) hn (c⁻¹ • R n)
      (by rw [Measure.smul_apply, smul_eq_mul, hm, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top])
      (by change c • c⁻¹ • R n ≤ μ; rw [hnorm]; exact Measure.sub_le)
    rwa [← hnorm, lintegral_smul_measure]
  have hu' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
  rw [ENNReal.toReal_zero] at hu'
  have hlim := (hu'.const_sub (∫⁻ x, G x ∂μ).toReal).div ht one_ne_zero
  rw [sub_zero, div_one] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hi' : ENNReal.ofReal (a n) * (∫⁻ x, G x ∂P n) + (∫⁻ x, G x ∂R n) =
      (∫⁻ x, G x ∂μ) := by
    conv_rhs => rw [← he n, lintegral_add_measure, lintegral_smul_measure]
    rfl
  have hfin := ENNReal.add_ne_top.1 (hi' ▸ hi : ENNReal.ofReal (a n) *
      (∫⁻ x, G x ∂P n) + (∫⁻ x, G x ∂R n) ≠ ⊤)
  dsimp
  rw [← hi', ENNReal.toReal_add hfin.1 hfin.2, add_sub_cancel_right, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ha n).le, mul_div_cancel_left₀ _ (ha n).ne']
def spatialLaw (f : Phase d → ℝ) := volume.withDensity (spatialDensityL f)

theorem spatial_prob {f : Phase d → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (spatialLaw f) := by
  constructor
  rw [spatialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    restore_lintegral_spatialDensityL hf]

theorem pair_law {f : Phase d → ℝ} (hf : IsProbDensity f) (G : Pos d × Pos d → ℝ≥0∞)
    (hg : Measurable G) :
    (∫⁻ p, G p ∂(spatialLaw f).prod (spatialLaw f)) =
      ∫⁻ p, G p * spatialDensityL f p.1 * spatialDensityL f p.2 := by
  have hm := restore_spatialDensityL_aemeasurable hf
  unfold spatialLaw
  rw [prod_withDensity₀ hm hm, lintegral_withDensity_eq_lintegral_mul₀ _
    hg.aemeasurable, ← Measure.volume_eq_prod]
  · exact lintegral_congr fun p => by simp [mul_assoc, mul_comm]
  · exact hm.comp_fst.mul hm.comp_snd

variable {f : Phase d → ℝ} {u : ℕ → Phase d → ℝ} {a : ℕ → ℝ}

theorem spatial_dom {f g : Phase d → ℝ} {c : ℝ}
    (hc : 0 < c) (h : ∀ᵐ z, c * g z ≤ f z) :
    ENNReal.ofReal c • spatialLaw g ≤ spatialLaw f := by
  rw [spatialLaw, spatialLaw, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  rw [Measure.volume_eq_prod] at h
  have h' : ∀ᵐ x : Pos d, ∀ᵐ y, c * g (x,y) ≤ f (x,y) := Measure.ae_ae_of_ae_prod h
  filter_upwards [h'] with x hx
  rw [Pi.smul_apply, smul_eq_mul, spatialDensityL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal hy


theorem pair_limit (hf : IsProbDensity f) (hu : ∀ n, IsProbDensity (u n))
    (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    (hdom : ∀ n, ∀ᵐ z, a n * u n z ≤ f z)
    (G : Pos d × Pos d → ℝ≥0∞) (hg : Measurable G)
    (hi : ∫⁻ p, G p * spatialDensityL f p.1 * spatialDensityL f p.2 ≠ ⊤) :
    Tendsto (fun n => (∫⁻ p, G p * spatialDensityL (u n) p.1 *
      spatialDensityL (u n) p.2).toReal) atTop
        (𝓝 (∫⁻ p, G p * spatialDensityL f p.1 * spatialDensityL f p.2).toReal) := by
  have hμ := spatial_prob hf
  have hν (n) := spatial_prob (hu n)
  have hdom' (n) : ENNReal.ofReal (a n ^ 2) • ((spatialLaw (u n)).prod (spatialLaw (u n))) ≤
      (spatialLaw f).prod (spatialLaw f) := by
    have hd := spatial_dom (ha n) (hdom n)
    have hh := Measure.prod_mono hd hd
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (ha n).le, ← sq] at hh
    exact hh
  rw [← pair_law hf G hg] at hi ⊢
  simp_rw [← pair_law (hu _) G hg]
  exact integral_submass _ _ (fun n => pow_pos (ha n) 2)
    (fun n => pow_lt_one₀ (ha n).le (ha1 n) (by decide))
    (by simpa using ht.pow 2) hdom' G hg hi


theorem vlasov_limit (hf : IsProbDensity f) (hu : ∀ n, IsProbDensity (u n))
    (ha : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1) (ht : Tendsto a atTop (𝓝 1))
    (hdom : ∀ n, ∀ᵐ z, a n * u n z ≤ f z) (he : VlasovEnergyFinite s f) :
    Tendsto (fun n => vlasovEnergy s (u n)) atTop (𝓝 (vlasovEnergy s f)) := by
  have hμ := restore_densMeas_isProb hf
  have hν (n) := restore_densMeas_isProb (hu n)
  have hdom' (n) : ENNReal.ofReal (a n) • densMeas (u n) ≤ densMeas f := by
    rw [densMeas, densMeas, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    filter_upwards [hdom n] with z hz
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (ha n).le]
    exact ENNReal.ofReal_le_ofReal hz
  have hk : Tendsto (fun n => (kineticPart (u n)).toReal) atTop (𝓝 (kineticPart f).toReal) := by
    simp_rw [← restore_kinetic_eq (hu _), ← restore_kinetic_eq hf]
    exact integral_submass _ _ ha ha1 ht hdom' _ (by fun_prop) (by
      rw [restore_kinetic_eq hf]; exact he.1.ne)
  have hm := (restore_measurable_rieszPotential (d := d) s).comp
    (show Measurable (fun p : Pos d × Pos d => p.1 - p.2) by fun_prop)
  have hp := pair_limit hf hu ha ha1 ht hdom _ hm.ennreal_ofReal he.2.1.ne
  have hn := pair_limit hf hu ha ha1 ht hdom _ hm.neg.ennreal_ofReal he.2.2.ne
  exact (hk.add (hp.sub hn)).div_const 2

