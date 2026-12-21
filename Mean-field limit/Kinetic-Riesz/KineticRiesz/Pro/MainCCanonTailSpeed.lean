module
public import KineticRiesz.Pro.MainCScoreCut

/-! The velocity integral in the middle-range clipping tail (lines 2980–3006). -/
set_option autoImplicit false
@[expose] public section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC
open KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemPairAux
open KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ} {χ : Pos d → ℝ}

theorem small_speed_int (hd : 3 ≤ d) (hχ : IsRadialCutoff χ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ > (0:ℝ), ∀ v : Pos d,
      ∫⁻ u, ‖v-u‖ₑ ^ (-1:ℝ) * (ENNReal.ofReal (χ (δ⁻¹ • (v-u))))^2 ≤
        ENNReal.ofReal (A * δ^(d-1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  haveI : Nontrivial (Pos d) := by
    have : 0 < Module.finrank ℝ (Pos d) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  let F : Pos d → ℝ≥0∞ := (ball (0:Pos d) 1).indicator (fun w => ENNReal.ofReal (‖w‖^(-(1:ℝ))))
  have hF : Measurable F := (measurable_norm.pow_const _).ennreal_ofReal.indicator measurableSet_ball
  have hf : (∫⁻ w, F w) ≠ ⊤ := by
    unfold F
    rw [lintegral_indicator measurableSet_ball]
    exact (lintegral_ball_rpow_lt_top hd1 (by linarith)).ne
  refine ⟨3^(d-1) * (∫⁻ w, F w).toReal,by positivity,?_⟩
  intro δ hδ v
  let a := (3*δ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let G := fun w : Pos d => ‖w‖ₑ ^ (-1:ℝ) * (ENNReal.ofReal (χ (δ⁻¹ • w)))^2
  have hm : Measurable G := (measurable_id.enorm.pow_const _).mul
    ((hχ.1.continuous.measurable.comp (measurable_const_smul _)).ennreal_ofReal.pow_const _)
  change (∫⁻ u, G (v-u)) ≤ _
  rw [lintegral_sub_left_eq_self' hm v]
  have hmap := Measure.map_addHaar_smul (volume : Measure (Pos d)) ha.ne'
  rw [show Module.finrank ℝ (Pos d) = d by simp] at hmap
  calc
    _ ≤ ∫⁻ w : Pos d, ENNReal.ofReal a * F (a • w) := by
      refine lintegral_mono_ae ?_
      filter_upwards [show ∀ᵐ w : Pos d, w ≠ 0 by simp [ae_iff]] with w hw
      by_cases h : ‖w‖ < 3*δ
      · have hmem : a • w ∈ ball (0:Pos d) 1 := by
          rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
          exact (inv_mul_lt_iff₀ (show 0 < 3*δ by positivity)).mpr (by simpa)
        have hle : ENNReal.ofReal (χ (δ⁻¹ • w)) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (radialCutoff_mem_Icc hχ _).2
        unfold G F
        refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hle)).trans_eq ?_
        rw [indicator_of_mem hmem, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hw), ← ENNReal.ofReal_mul ha.le,
          norm_smul,Real.norm_eq_abs,abs_of_pos ha,Real.rpow_neg_one,Real.rpow_neg_one,
          mul_inv,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
      · have he := hχ.2.2.2.2 (δ⁻¹ • w) (by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),← div_eq_inv_mul,
            lt_div_iff₀ hδ]
          linarith)
        simp [G,he]
    _ = ENNReal.ofReal a * (ENNReal.ofReal |(a ^ d)⁻¹| * ∫⁻ w, F w) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hF (measurable_const_smul a),
        hmap,lintegral_smul_measure,smul_eq_mul]
    _ = _ := by
      rw [abs_of_pos (by positivity), ← ENNReal.ofReal_toReal hf,
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul ha.le]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      have hd'' : d = d-1+1 := by omega
      rw [show (a^d)⁻¹ = (3*δ)^d by unfold a; rw [inv_pow,inv_inv],
        show (3*δ)^d = (3*δ)^(d-1)*(3*δ) by conv_lhs => rw [hd'',pow_succ]]
      unfold a
      rw [mul_pow]
      field_simp
      <;> ring

#print axioms small_speed_int
end KineticRiesz.Pro.MainC
