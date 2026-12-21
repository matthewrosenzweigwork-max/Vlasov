module
public import KineticRiesz.Ext.SMean.Telescope
public import KineticRiesz.Impl.LaneC.ShiftsPointwise
public import KineticRiesz.Impl.LaneC.LemFieldderEuclid
public import KineticRiesz.Impl.LaneC.LemFieldderCentered
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal
namespace KineticRiesz.Pro.Tagged
open KineticRiesz.Fluct KineticRiesz.Pro.SF
open KineticRiesz.Impl.LaneC.PairFlow

variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {ρ : Phase d → ℝ}
  {Kl : ℕ → Pos d → Pos d}
open KineticRiesz.Impl.LaneC.ShiftsAux KineticRiesz.Impl.LaneC.LemFieldderAux
variable {s CK α : ℝ} {w f₀ : Phase d → ℝ} {T : ℝ≥0} {f : ℝ → Phase d → ℝ}
  {Φ : ℝ → Phase d → Phase d}

theorem short_bound (hd : 2 ≤ d) (hs : 0 ≤ s) (hKb : KernelBounds s CK K)
    (hw : IsAdmissibleWeight w) (hsol : IsWeightedCharSol K w f₀ T f Φ)
    (hχ : IsRadialCutoff χ) (hα : 1+s ≤ α) (hαx : α < ((d:ℝ)+1)/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) T, ∀ x : Pos d,
      ∫⁻ z, ‖short K χ n (x-z.1)‖ₑ ∂densMeas (f t) ≤
        ENNReal.ofReal (C * ((1/2:ℝ)^n)^((d:ℝ)-α)) := by
  have hdd : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M,hM,hw'⟩ := lintegral_pos_shearWeight_le hd hw
  obtain ⟨C,hC,hf⟩ := f_le_shear hw hsol
  obtain ⟨A,hA,ha⟩ := kernel_deriv_le_alpha hd hs hKb hα (by norm_num : (0:ℝ)<2) 0 (by decide)
  obtain ⟨B,hB,hb⟩ := ball_rpow_bound (d := d) (α := α) (by linarith) (by linarith)
  refine ⟨C * A * M.toReal * B,by positivity,fun n t ht x => ?_⟩
  let r : ℝ := (1/2:ℝ)^n
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let F := (closedBall x (2*r)).indicator (fun y => ENNReal.ofReal (‖y - x‖ ^ (-α)))
  have hm : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const x).norm.pow_const _)).indicator
      measurableSet_closedBall
  have hF : ∫⁻ y, F y ≤ ENNReal.ofReal (B*r^((d:ℝ)-α)) := by
    unfold F
    rw [lintegral_indicator measurableSet_closedBall]
    simpa only [sub_self,norm_zero,add_zero,sub_eq_add_neg,Real.rpow_add hr,Real.rpow_natCast,
      mul_assoc] using hb x x r hr
  have hk (y : Pos d) (hy : y ≠ x) :
      ‖short K χ n (x-y)‖ₑ ≤ ENNReal.ofReal A * F y := by
    have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    by_cases hy' : y ∈ closedBall x (2*r)
    · unfold F
      rw [indicator_of_mem hy',← ENNReal.ofReal_mul hA,← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hu : ‖x-y‖ ≤ 2 := by
        rw [← dist_eq_norm,dist_comm]
        exact (mem_closedBall.mp hy').trans (by linarith)
      rw [short,norm_smul,Real.norm_eq_abs,norm_sub_rev y x]
      have hc := radialCutoff_mem_Icc (to_sec2 hχ) ((2:ℝ)^n • (x-y))
      rw [abs_of_nonneg hc.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans ?_
      simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero]
        using ha _ hn hu (x-y) (by linarith)
    · rw [mem_closedBall,not_le,dist_eq_norm,norm_sub_rev y x] at hy'
      have hu : 2 < ‖(2:ℝ)^n • (x-y)‖ := by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm,← div_lt_iff₀ (by positivity)]
        simpa only [r,one_div,inv_pow,div_eq_mul_inv,one_mul] using hy'
      rw [short,hχ.2.2.2 _ hu,zero_smul,enorm_zero]
      exact bot_le
  rw [densMeas,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (hsol.regular t ht).1.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine le_trans (b := ENNReal.ofReal C * ENNReal.ofReal A *
      ∫⁻ z : Phase d, F z.1 * ENNReal.ofReal (shearWeight w t z)) ?_ ?_
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_fst_ne (show 1 ≤ d by omega) x] with z hz
    exact (mul_le_mul' (hf t ht z) (hk z.1 hz)).trans_eq (by ac_rfl)
  · refine (mul_le_mul_right ((hw' t F hm).trans (mul_le_mul_right hF _)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*A*M.toReal*B),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*A*M.toReal),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*A),
      ENNReal.ofReal_mul hC,ENNReal.ofReal_toReal hM,ENNReal.ofReal_mul hB]
    simp only [r,mul_assoc]
#print axioms short_bound
end KineticRiesz.Pro.Tagged
