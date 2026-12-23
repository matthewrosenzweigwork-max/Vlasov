module

public import KineticRiesz.Pro.EstAvgArith

/-! LE-18a with a.e. domination on the support of each density. The output is explicitly
assumed a.e. strongly measurable here and proved to be so below at the applications.
This restriction is essential for the pinned definition of eLpNorm. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Est
open KineticRiesz.Impl.LaneF

open KineticRiesz.Impl.LaneZ.LemEst

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem scaled_norm_le (X : ℝ → Ω → ℝ≥0∞) (hX : Measurable (Function.uncurry X))
    {b p K B e : ℝ} (hb : 0 < b) (hp : 1 < p) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hm : ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ v ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∫⁻ ω, X u ω * X v ω ∂ν ≤
        ENNReal.ofReal (K * (B * b ^ (-(p / 2 + e))) ^ 2 * b ^ p) *
          ENNReal.ofReal (kerMin p ((v - u) / b)))
    {S : ℝ} (hS : 0 < S) {G : Ω → E} (hG : AEStronglyMeasurable G ν)
    (hpt : ∀ᵐ ω ∂ν, ‖S • G ω‖ₑ ≤ ∫⁻ u in Ioc (0 : ℝ) (Real.sqrt b), X u ω) :
    eLpNorm G 2 ν ≤ ENNReal.ofReal S⁻¹ *
      ENNReal.ofReal (B * kerFactor p K * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) := by
  have ht : AEStronglyMeasurable (fun ω => S • G ω) ν := aestronglyMeasurable_const.smul hG
  have hbound : eLpNorm (fun ω => S • G ω) 2 ν ≤
      ENNReal.ofReal (B * kerFactor p K * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) := by
    rw [← scale_time hb hp hK hB, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ht]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_trans ?_ (lintegral_sq_timeInt_le ν X hX hb _ hm)
    exact lintegral_mono_ae (hpt.mono fun _ h => pow_le_pow_left' h 2)
  have hid : eLpNorm G 2 ν =
      ENNReal.ofReal S⁻¹ * eLpNorm (fun ω => S • G ω) 2 ν := by
    have he := eLpNorm_const_smul (μ := ν) (p := 2) S⁻¹ (fun ω => S • G ω)
    rw [Real.enorm_eq_ofReal (inv_nonneg.2 hS.le)] at he
    simpa only [Pi.smul_def, inv_smul_smul₀ hS.ne'] using he
  exact hid.trans_le (mul_le_mul' le_rfl hbound)

theorem int_dom {τ : ℝ} (hτ : 0 < τ) {f : ℝ → E} {X : ℝ → ℝ≥0∞}
    (h : ∀ u ∈ Ioc 0 τ, ENNReal.ofReal ‖f u‖ ≤ X u) :
    ‖∫ u in (0 : ℝ)..τ, f u‖ₑ ≤ ∫⁻ u in Ioc (0 : ℝ) τ, X u :=
  enorm_timeInt_le (fun u (_ : Unit) => f u) (fun u _ => X u) hτ (fun u hu _ => h u hu) ()

theorem weighted_dom {τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Ioc 0 τ) (x : E) :
    ‖(1 - u / τ) • x‖ ≤ ‖x‖ := by
  have h0 := sub_nonneg.mpr ((div_le_one hτ).mpr hu.2)
  have h1 : 1 - u / τ ≤ 1 := sub_le_self _ (div_nonneg hu.1.le hτ.le)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem triplet_estimate {b p K B e D : ℝ} (hb : 0 < b) (hp : 1 < p) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hD : 2 * B * kerFactor p K ≤ D)
    (X : ℝ → Ω → ℝ≥0∞) (hX : Measurable (Function.uncurry X))
    (hm : ∀ u ∈ Ioc (0 : ℝ) (Real.sqrt b), ∀ v ∈ Ioc (0 : ℝ) (Real.sqrt b),
      ∫⁻ ω, X u ω * X v ω ∂ν ≤
        ENNReal.ofReal (K * (B * b ^ (-(p / 2 + e))) ^ 2 * b ^ p) *
          ENNReal.ofReal (kerMin p ((v - u) / b)))
    (F : ℝ → Ω → ℝ) (F' : ℝ → Ω → E) (G : Ω → E)
    (hF : AEStronglyMeasurable (fun r : Ω × ℝ => F r.2 r.1)
      (ν.prod (volume.restrict (Ioc (0 : ℝ) (Real.sqrt b)))))
    (hG : AEStronglyMeasurable G ν)
    (hEq : ∀ᵐ ω ∂ν, G ω = ∫ u in (0 : ℝ)..Real.sqrt b, (1 - u / Real.sqrt b) • F' u ω)
    (hpt : ∀ᵐ ω ∂ν, ∀ u ∈ Ioc 0 (Real.sqrt b), ENNReal.ofReal |F u ω| ≤ X u ω ∧
      ENNReal.ofReal (Real.sqrt b * ‖F' u ω‖) ≤ X u ω) :
    eLpNorm (fun ω => (Real.sqrt b)⁻¹ * ∫ u in (0 : ℝ)..Real.sqrt b, F u ω) 2 ν +
      eLpNorm G 2 ν ≤ ENNReal.ofReal (D * b ^ ((1 : ℝ) / 4 - e)) ∧
    eLpNorm (fun ω => ∫ u in (0 : ℝ)..Real.sqrt b, (1 - u / Real.sqrt b) * F u ω) 2 ν ≤
      ENNReal.ofReal (D * b ^ ((1 : ℝ) / 2 + (1 / 4 - e))) := by
  let τ := Real.sqrt b
  have hτ : 0 < τ := Real.sqrt_pos.2 hb
  have hV : AEStronglyMeasurable (fun ω => τ⁻¹ * ∫ u in (0 : ℝ)..τ, F u ω) ν :=
    aestronglyMeasurable_const.mul (aesm_timeInt_of_prod ν F hτ hF)
  have hw : AEStronglyMeasurable (fun r : Ω × ℝ => (1 - r.2 / τ))
      (ν.prod (volume.restrict (Ioc (0 : ℝ) τ))) :=
    (measurable_const.sub (measurable_snd.div_const τ)).aestronglyMeasurable
  have hU := aesm_timeInt_of_prod ν (fun u ω => (1 - u / τ) * F u ω) hτ (hw.mul hF)
  have v := scaled_norm_le X hX hb hp hK hB hm hτ hV (by
    filter_upwards [hpt] with ω ho
    rw [smul_eq_mul, mul_inv_cancel_left₀ hτ.ne']
    exact int_dom hτ (fun u hu => by rw [Real.norm_eq_abs]; exact (ho u hu).1))
  have g := scaled_norm_le X hX hb hp hK hB hm hτ hG (by
    filter_upwards [hpt,hEq] with ω ho he
    rw [he, ← intervalIntegral.integral_smul]
    apply int_dom hτ
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (weighted_dom hτ hu (F' u ω)) hτ.le)).trans (ho u hu).2)
  have u := scaled_norm_le X hX hb hp hK hB hm zero_lt_one hU (by
    filter_upwards [hpt] with ω ho
    rw [one_smul]
    apply int_dom hτ
    intro u hu
    have hw' := weighted_dom hτ hu (F u ω)
    rw [smul_eq_mul, Real.norm_eq_abs (F u ω)] at hw'
    exact (ENNReal.ofReal_le_ofReal hw').trans (ho u hu).1)
  rw [unscale_time hb] at v g
  rw [inv_one, ENNReal.ofReal_one, one_mul] at u
  have hA : 0 ≤ B * kerFactor p K := mul_nonneg hB (kerFactor_nonneg p K)
  constructor
  · refine (add_le_add v g).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← two_mul, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (by positivity))
  · exact u.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show B * kerFactor p K ≤ D by linarith) (by positivity)))

end KineticRiesz.Pro.Est

