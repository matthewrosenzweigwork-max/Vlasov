module
public import KineticRiesz.Ext.FTime.Variation

/-! Interpolate the scalar estimates before integrating in frequency. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.Fluct
open KineticRiesz.Fluct

variable {k : ℕ} {ν T s t : ℝ} {Y D : ℝ → ℂ}

theorem scalar_interp (hk : 3 ≤ k) (hν : 1 ≤ ν) {a W : ℝ} (ha : 0 ≤ a) (hW : 1 ≤ W)
    (u v : ℂ) (hu : ‖u‖^k ≤ ν * W) (hv : ‖v‖^k ≤ ν * W)
    (huv : ‖u-v‖ ≤ a^((2:ℝ)/7) * (ν * W)) :
    ‖u-v‖^2 ≤ 4 * a^((2/7)/(k:ℝ)) * ν^(3/(k:ℝ)) * W := by
  have hk' : 0 < k := by omega
  have hν' : 0 < ν := one_pos.trans_le hν
  have hW' : 0 < W := one_pos.trans_le hW
  have h1 : ‖u-v‖^k ≤ 2^k * (ν*W) := by
    rcases le_total ‖u‖ ‖v‖ with h|h
    · refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le u v).trans (by linarith : ‖u‖+‖v‖ ≤ 2*‖v‖)) k) ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le u v).trans (by linarith : ‖u‖+‖v‖ ≤ 2*‖u‖)) k) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have h2 : ‖u-v‖^(2*k-1) ≤ 4^k * (ν*W)^2 := by
    by_cases he : ‖u-v‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg _) he).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hν hW)))
    refine le_trans (pow_le_pow_right₀ (le_of_not_ge he)
      (by omega : 2*k-1 ≤ k*2)) ?_
    rw [pow_mul,show (4:ℝ) = 2^2 by norm_num, ← pow_mul (2:ℝ), mul_comm 2 k,pow_mul (2:ℝ),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk'.ne').mp
  rw [← pow_mul,show 2*k = (2*k-1)+1 by omega,pow_succ]
  refine le_trans (mul_le_mul h2 huv (by positivity) (by positivity)) ?_
  rw [mul_pow,mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast ha,
    div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    ← Real.rpow_mul_natCast hν'.le,div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_ofNat]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hk) (by positivity))
  ring

theorem scalar_modulus (hk : 3 ≤ k) (hν : 1 ≤ ν) (hT : 0 < T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt Y (D r) r)
    (hy : Measurable Y) (hm : Measurable D)
    (hi : IntegrableOn (fun r => scalarCost k ν (Y r) (D r)) (Icc 0 T)) :
    ‖Y t - Y s‖^2 ≤ 4 * |t-s|^((2/7)/(k:ℝ)) * ν^(3/(k:ℝ)) *
      ((1/T + (k:ℝ)+1) * ∫ r in Icc 0 T, scalarCost k ν (Y r) (D r)) := by
  let C := fun r => scalarCost k ν (Y r) (D r)
  have hW : T ≤ ∫ r in Icc 0 T, C r := by
    have h : (∫ _r in Icc 0 T, (1:ℝ)) ≤ ∫ r in Icc 0 T, C r := integral_mono
      (integrableOn_const (by simp)) hi (fun r =>
        (le_add_of_nonneg_right (by positivity)).trans
          (scalar_one k (one_pos.trans_le hν) (Y r) (D r)))
    simpa [setIntegral_const,Real.volume_real_Icc_of_le hT.le] using h
  have h1 : 1 ≤ (1/T + (k:ℝ)+1) * (∫ r in Icc 0 T, C r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity))
    rw [add_mul,add_mul,div_mul_cancel₀ _ hT.ne']
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  refine scalar_interp hk hν (abs_nonneg _) h1 (Y t) (Y s)
    (scalar_uniform hν hT ht hc hd hy hm hi)
    (scalar_uniform hν hT hs hc hd hy hm hi) ?_
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact scalar_increment hν hT hs ht h hc hd hm hi
  · simp [h]
  rw [norm_sub_rev,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  exact scalar_increment hν hT ht hs h hc hd hm hi

#print axioms scalar_modulus
end KineticRiesz.Pro.Fluct
