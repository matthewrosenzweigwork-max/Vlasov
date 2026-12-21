module
public import KineticRiesz.Ext.KRField.Moments
public import KineticRiesz.Frozen.LaneE.CenterSecond
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct

/-! Mixed-measure version of MainC.first_weighted_aux, used for the second projection
in the tagged score-free estimate. -/

variable {d : ℕ} {μ : Measure (Phase d)} [IsProbabilityMeasure μ] {p : ℝ}

private theorem volume_weighted (hp : 1 < p)
    {W : Phase d → ℝ≥0∞} (hW : Measurable W)
    {V : Phase d → Phase d → ℝ≥0∞} (hV : Measurable (Function.uncurry V))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤)
    (h1 : ∫⁻ x, W x ≤ A) (h2 : ∀ x, ∫⁻ z, V x z ^ p ∂μ ≤ B) :
    ∫⁻ z, (∫⁻ x, W x * V x z)^p ∂μ ≤ A^p * B := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  let G := fun z => ∫⁻ x, W x * (V x z)^p
  have hG : ∫⁻ z, G z ∂μ ≤ A * B := by
    unfold G
    rw [lintegral_lintegral_swap]
    · refine le_trans ?_ (mul_le_mul_left h1 B)
      rw [← lintegral_mul_const _ hW]
      refine lintegral_mono fun x => ?_
      have hmv : Measurable (V x) := hV.comp measurable_prodMk_left
      rw [lintegral_const_mul _ (hmv.pow_const p)]
      exact mul_le_mul_right (h2 x) _
    · exact ((hW.comp measurable_snd).mul ((hV.comp measurable_swap).pow_const _)).aemeasurable
  have hex : 0 < p-1 := by linarith
  have he : A^(p-1)*A = A^p := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      (ENNReal.rpow_add_of_nonneg (x:=A) _ _ hex.le zero_le_one).symm
  refine le_trans ?_ ((mul_le_mul_right hG (A^(p-1))).trans_eq ?_)
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun z => ?_
    have hmv : Measurable (fun x => V x z) := hV.comp measurable_prodMk_right
    have hu : Measurable (fun _ : Phase d => (1:ℝ≥0∞)) := measurable_const
    have hx := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.withDensity W) hpq
      hmv.aemeasurable hu.aemeasurable
    erw [lintegral_withDensity_eq_lintegral_mul _ hW (hmv.mul hu),
      lintegral_withDensity_eq_lintegral_mul _ hW (hmv.pow_const p),
      lintegral_withDensity_eq_lintegral_mul _ hW (hu.pow_const p.conjExponent)] at hx
    simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow] at hx
    have he' : (1 / p.conjExponent) * p = p-1 := by
      rw [one_div]; calc
        _ = (1 - p⁻¹)*p := by rw [show p.conjExponent⁻¹ = 1 - p⁻¹ by linarith [hpq.inv_add_inv_eq_one]]
        _ = p-1 := by field_simp
    refine (ENNReal.rpow_le_rpow (hx.trans (mul_le_mul_right
      (ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1/p.conjExponent)) _)) hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      he',one_div_mul_cancel hp0.ne', ENNReal.rpow_one,mul_comm]
  · rw [← mul_assoc,he]

theorem mean_l2 (b : Phase d → Phase d → Pos d) (g : Phase d → Phase d → ℝ)
    (hb : Measurable (Function.uncurry b)) (hg : Measurable (Function.uncurry g))
    {C m : ℝ} (hC : 0 ≤ C) (_hm : 0 ≤ m)
    (hg' : ∀ z, Integrable (g z) ∧ (∫ y, ‖g z y‖) ≤ C)
    (hb' : ∀ y, eLpNorm (fun x => b x y) 2 μ ≤ ENNReal.ofReal m) :
    eLpNorm (fun p : Phase d × Phase d => -(∫ y, g p.2 y • b p.1 y)) 2 (μ.prod μ) ≤
      ENNReal.ofReal (C*m) := by
  have hbm (y : Phase d) : Measurable (fun x => b x y) := hb.comp measurable_prodMk_right
  have hb2 (y : Phase d) : ∫⁻ x, ‖b x y‖ₑ^(2:ℝ) ∂μ ≤ ENNReal.ofReal m ^ (2:ℝ) := by
    have h := hb' y
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hbm y).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at h
    simpa only [ENNReal.rpow_inv_rpow (show (2:ℝ) ≠ 0 by norm_num)] using
      ENNReal.rpow_le_rpow h (show (0:ℝ) ≤ 2 by norm_num)
  have hg2 (z : Phase d) : ∫⁻ y, ‖g z y‖ₑ ≤ ENNReal.ofReal C := by
    simpa only [ofReal_integral_eq_lintegral_ofReal (hg' z).1.norm
      (Eventually.of_forall fun _ => norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal (hg' z).2
  have hi : Measurable (fun p : (Phase d × Phase d) × Phase d => g p.1.2 p.2 • b p.1.1 p.2) :=
    (hg.comp (measurable_fst.snd.prodMk measurable_snd)).smul
      (hb.comp (measurable_fst.fst.prodMk measurable_snd))
  have hM : Measurable (fun p : Phase d × Phase d => -(∫ y, g p.2 y • b p.1 y)) :=
    hi.stronglyMeasurable.integral_prod_right'.measurable.neg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hM.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ENNReal.ofReal_mul hC,
    lintegral_prod_symm _ (hM.enorm.pow_const (2:ℝ)).aemeasurable]
  have he : (∫⁻ _ : Phase d, (ENNReal.ofReal C)^(2:ℝ) * (ENNReal.ofReal m)^(2:ℝ) ∂μ) ^
      (2:ℝ)⁻¹ = ENNReal.ofReal C * ENNReal.ofReal m := by
    rw [lintegral_const, measure_univ, mul_one, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.rpow_rpow_inv (by norm_num)]
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by norm_num)) he.le
  refine le_trans ?_ (volume_weighted (V := fun y x => ‖b x y‖ₑ)
    (by norm_num) (show Measurable (g z) from hg.comp measurable_prodMk_left).enorm
    (hb.comp measurable_swap).enorm ENNReal.ofReal_ne_top (hg2 z) hb2)
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [enorm_neg]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
  exact (enorm_smul _ _).le

#print axioms mean_l2
end KineticRiesz.Pro.Tagged
