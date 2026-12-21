module

public import KineticRiesz.Pro.MainCSameSplit
public import KineticRiesz.Impl.LaneC.LemPairAux

set_option autoImplicit false
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace KineticRiesz.Pro.MainC


open Metric KineticRiesz.LaneC.Sec2 KineticRiesz.Impl.LaneC.LemFieldderAux
variable {d : ℕ} {K : Pos d → Pos d} {χ : Pos d → ℝ} {s R α : ℝ}

open KineticRiesz.Impl.LaneC.PairFlow KineticRiesz.Impl.LaneC.LemPairAux

def pairForceSize (K : Pos d → Pos d) (χ : Pos d → ℝ) (R : ℝ) (y x : Pos d) : ℝ≥0∞ :=
  ‖K (x-y) - KR K χ R (x-y)‖ₑ + ‖K (y-x) - KR K χ R (y-x)‖ₑ

theorem diff_kr_norm (hχ : IsRadialCutoff χ) (v : Pos d) :
    ‖K v - KR K χ R v‖ ≤ ‖K v‖ := by
  rw [KR]
  split
  · rw [sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (radialCutoff_mem_Icc hχ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_mem_Icc hχ _).2
  · rw [sub_zero]

theorem support_diff_kr (hd : d = 2) (hχ : IsRadialCutoff χ) (hR : 0 < R)
    (y x : Pos d) (hx : 2 * R < ‖x-y‖) : pairForceSize K χ R y x = 0 := by
  have hz (v : Pos d) (hv : 2 * R < ‖v‖) : KR K χ R v = K v := by
    have h : 2 < ‖R⁻¹ • v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hR,lt_inv_mul_iff₀ hR,mul_comm]
      exact hv
    rw [KR,if_pos hd,hχ.2.2.2.2 _ h,sub_zero,one_smul]
  simp [pairForceSize,hz _ hx,hz (y-x) (by rwa [norm_sub_rev])]

theorem kernel_envelope (hd : 2 ≤ d) (hs : 0 ≤ s)
    {CK : ℝ} (hK : KernelBounds s CK K) (hα : 1+s ≤ α) (v : Pos d) :
    ‖K v‖ ≤ (|CK|+‖K 0‖)*(1+‖v‖^(-α)) := by
  by_cases hv : v = 0
  · subst v
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_mul_of_one_le_right
      (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hv' := norm_pos_iff.mpr hv
  by_cases h : ‖v‖ ≤ 1
  · have hb := (hK 0 (by omega)).1 v hv' h
    rw [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] at hb
    exact hb.trans (mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((Real.rpow_le_rpow_of_exponent_ge hv' h (neg_le_neg hα)).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity) (by positivity))
  have hb := (hK 0 (by omega)).2 v (le_of_not_ge h)
  rw [norm_iteratedFDeriv_zero] at hb
  exact (hb.trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem force_decay (hd : 2 ≤ d) (hs : 0 ≤ s)
    {CK : ℝ} (hK : KernelBounds s CK K) (hm : Measurable K) (hχ : IsRadialCutoff χ)
    (hα : 1+s ≤ α) (hαd : α < d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (R : ℝ) (y : Pos d), PairDecay (pairForceSize K χ R y) y C α := by
  let B := |CK|+‖K 0‖
  have hb : 0 ≤ B := by unfold B; positivity
  obtain ⟨C,hC,h⟩ := decay_of_envelope (by omega : 1 ≤ d) (by linarith : 0 ≤ α) hαd
    (ENNReal.ofReal_ne_top (r := 2*B))
  refine ⟨C,hC,fun R y => h y _ ?_ ?_⟩
  · have hm' : Measurable (KR K χ R) := by
      unfold KR
      by_cases hd2 : d = 2
      · simp only [hd2,if_true]
        have hc := hχ.1.continuous.measurable
        fun_prop
      · simp only [hd2,if_false]
        exact measurable_const
    exact ((hm.sub hm').comp (measurable_id.sub_const _)).enorm.add
      ((hm.sub hm').comp (measurable_const.sub measurable_id)).enorm
  · intro x
    have h₁ := (diff_kr_norm (K := K) (R := R) hχ (x-y)).trans (kernel_envelope hd hs hK hα _)
    have h₂ := (diff_kr_norm (K := K) (R := R) hχ (y-x)).trans (kernel_envelope hd hs hK hα _)
    rw [norm_sub_rev y x] at h₂
    rw [pairForceSize, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      show 1 + ENNReal.ofReal (‖x-y‖ ^ (-α)) = ENNReal.ofReal (1+‖x-y‖ ^ (-α)) by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold B
    linarith

#print axioms force_decay

end KineticRiesz.Pro.MainC
